import Mathlib

/-!
Fiber-reuse arithmetic for 3DGUT (`fiber_reuse`).

Paper connection (only the fiber/multiplicity framing is taken from the paper;
the blending algebra below is renderer engineering, not a paper theorem):

* Paper `2612.32432v1`, Definition 1 and Theorem 2
  (`Paper.pi0_component_eq_fibre`, `Paper.pi0_eq_orbitCount`): the connected
  components of the pullback answer topology are the fibers `f⁻¹(f(e))`.
* Paper `2612.32432v1`, Theorem 5 (`Paper.error_bound_pi0`): collapsing `n`
  entities to `m` answers loses multiplicity (`err ≥ n - |π₀|`).

Here a particle's answer is its rendered response; the lemmas below record the
multiplicity algebra FiberVault must preserve when `k` identical particles are
represented by one fiber entry. They are over `ℝ` (exact real arithmetic); float32
rounding and the CUDA implementation are checked by GPU tests, not this file.
-/

namespace FiberReuse

/-- The answer-map fiber equivalence relation: two entities are in the same
fiber exactly when they share the same answer. -/
def SameFiber {E A : Type*} (f : E → A) (x y : E) : Prop := f x = f y

/-- Fiber membership is an equivalence relation (reflexive/symmetric/transitive). -/
theorem sameFiber_equivalence {E A : Type*} (f : E → A) :
    Equivalence (SameFiber f) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- If both elements map to the same `a`, they are in the same fiber. -/
theorem sameFiber_of_apply_eq {E A : Type*} (f : E → A) (x y : E) (a : A)
    (hx : f x = a) (hy : f y = a) : SameFiber f x y := by
  simp [SameFiber, hx, hy]

/-- Single-hit front-to-back blend state: transmittance `T` and accumulated
feature/radiance `F`, with hit opacity `alpha` and feature `c`. -/
@[ext]
structure Hit where
  transmittance : ℝ
  feature : ℝ

/-- One front-to-back hit with opacity `alpha` and feature `c`. -/
def blendHit (alpha c : ℝ) (s : Hit) : Hit :=
  { transmittance := s.transmittance * (1 - alpha)
    feature := s.feature + s.transmittance * alpha * c }

/-- Apply `k` identical front-to-back hits sequentially. -/
def repeatBlend (alpha c : ℝ) : ℕ → Hit → Hit
  | 0, s => s
  | k + 1, s => repeatBlend alpha c k (blendHit alpha c s)

/-- Stop processing copies as soon as transmittance falls below `tau`
(analogue of the renderer's `MinTransmittanceThreshold` early stop). -/
noncomputable def blendUntil (alpha c tau : ℝ) : ℕ → Hit → Hit
  | 0, s => s
  | k + 1, s =>
      let s' := blendHit alpha c s
      if s'.transmittance < tau then s' else blendUntil alpha c tau k s'

/-- Effective opacity of `k` identical copies in one fiber entry. -/
def effectiveAlpha (alpha : ℝ) (k : ℕ) : ℝ := 1 - (1 - alpha) ^ k

/-- Transmittance after `k` sequential identical copies. -/
theorem repeatBlend_transmittance (alpha c T F : ℝ) (k : ℕ) :
    (repeatBlend alpha c k ⟨T, F⟩).transmittance = T * (1 - alpha) ^ k := by
  induction k generalizing T F with
  | zero => simp [repeatBlend]
  | succ k ih =>
      simp only [repeatBlend, blendHit]
      rw [ih]
      rw [pow_succ]
      ring

/-- Feature accumulation after `k` sequential identical copies. -/
theorem repeatBlend_feature (alpha c T F : ℝ) (k : ℕ) :
    (repeatBlend alpha c k ⟨T, F⟩).feature = F + T * (1 - (1 - alpha) ^ k) * c := by
  induction k generalizing T F with
  | zero => simp [repeatBlend]
  | succ k ih =>
      simp only [repeatBlend, blendHit]
      rw [ih]
      rw [pow_succ]
      ring

/-- Multiplicity preservation: `k` identical sequential hits equal one hit with
effective opacity `1 - (1 - alpha)^k`, for both transmittance and feature. -/
theorem repeatBlend_eq_single_effectiveAlpha (alpha c T F : ℝ) (k : ℕ) :
    repeatBlend alpha c k ⟨T, F⟩ = blendHit (effectiveAlpha alpha k) c ⟨T, F⟩ := by
  have ht : (blendHit (effectiveAlpha alpha k) c ⟨T, F⟩).transmittance
      = T * (1 - alpha) ^ k := by
    simp [blendHit, effectiveAlpha]
  apply Hit.ext
  · calc
      (repeatBlend alpha c k ⟨T, F⟩).transmittance = T * (1 - alpha) ^ k := by
        rw [repeatBlend_transmittance]
      _ = (blendHit (effectiveAlpha alpha k) c ⟨T, F⟩).transmittance := by rw [ht]
  · calc
      (repeatBlend alpha c k ⟨T, F⟩).feature = F + T * (1 - (1 - alpha) ^ k) * c := by
        rw [repeatBlend_feature]
      _ = (blendHit (effectiveAlpha alpha k) c ⟨T, F⟩).feature := by
        simp [blendHit, effectiveAlpha]

/-- Early termination processes a prefix of the sequential copies: the
threshold-stopping loop equals `repeatBlend p` for some `p ≤ k`. -/
theorem blendUntil_eq_repeatBlend (alpha c tau : ℝ) :
    ∀ (k : ℕ) (s : Hit), ∃ p ≤ k, blendUntil alpha c tau k s = repeatBlend alpha c p s := by
  intro k
  induction k with
  | zero =>
      intro s
      exact ⟨0, le_refl 0, rfl⟩
  | succ k ih =>
      intro s
      let s' := blendHit alpha c s
      by_cases h : s'.transmittance < tau
      · refine ⟨1, by omega, ?_⟩
        simp [blendUntil, s', h, repeatBlend]
      · obtain ⟨p, hp, hEq⟩ := ih s'
        refine ⟨p + 1, by omega, ?_⟩
        calc
          blendUntil alpha c tau (k + 1) s = blendUntil alpha c tau k s' := by
            simp [blendUntil, s', h]
          _ = repeatBlend alpha c p s' := hEq
          _ = repeatBlend alpha c (p + 1) s := by
            change repeatBlend alpha c p s' = repeatBlend alpha c p (blendHit alpha c s)
            rfl

/-- Order matters when equal-depth copies are separated by a distinct particle:
merging non-contiguous copies changes the result. Concrete counterexample
(alpha_A = 1/2, color A = 1; alpha_B = 1/2, color B = 0): sequential A,B,A
accumulates 5/8, whereas merged A,A then B accumulates 3/4. -/
theorem interleaved_merge_changes_output :
    (blendHit (1 / 2) 1 (blendHit (1 / 2) 0 (blendHit (1 / 2) 1 ⟨1, 0⟩))).feature
      ≠ (blendHit (1 / 2) 0 (repeatBlend (1 / 2) 1 2 ⟨1, 0⟩)).feature := by
  norm_num [blendHit, repeatBlend]

end FiberReuse

#print axioms FiberReuse.sameFiber_equivalence
#print axioms FiberReuse.sameFiber_of_apply_eq
#print axioms FiberReuse.repeatBlend_transmittance
#print axioms FiberReuse.repeatBlend_feature
#print axioms FiberReuse.repeatBlend_eq_single_effectiveAlpha
#print axioms FiberReuse.blendUntil_eq_repeatBlend
#print axioms FiberReuse.interleaved_merge_changes_output
