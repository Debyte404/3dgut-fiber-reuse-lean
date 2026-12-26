# 3DGUT FiberVault — Lean proofs

Companion Lean 4 proofs for FiberVault, the exact forward fiber-reuse change for 3DGUT inference in 3dgrut. The rendered blending algebra is formalized over `ℝ`; float32/CUDA behavior is covered by the repository's GPU tests, not by this project.

## Files

- `FiberReuse.lean`: fiber equivalence and multiplicity blend lemmas.
- `FiberReuseCheck.lean`: same definitions plus `#print axioms` checks.
- `lakefile.toml` / `lean-toolchain`: Lean 4 + Mathlib `v4.37.0-rc2` project files.

## Paper relation

The fiber/multiplicity framing is inspired by Teerth Sharma, *"π₀ Does Not Lie: Caustic and Kernel-Checked Hallucination Certificates from the Topology of Answer Collapse"* (arXiv:2612.32432v1), specifically Definition 1 / Theorem 2 (answer-map fibers) and Theorem 5 (collapse loses multiplicity). No topology, error-bound, or other theorem from that paper is transferred here; the renderer blending algebra and proofs are self-contained.

## Verify

```sh
lake exe cache get
lake env lean -DwarningAsError=true FiberReuse.lean
lake env lean FiberReuseCheck.lean
```

## Results

- `sameFiber_equivalence`, `sameFiber_of_apply_eq`: answer-fiber equivalence relation; axioms none / `propext`.
- `repeatBlend_transmittance`, `repeatBlend_feature`: k sequential copies give transmittance `T(1-alpha)^k` and feature `F + T(1-(1-alpha)^k)c`.
- `repeatBlend_eq_single_effectiveAlpha`: k copies equal one blend with effective alpha `1-(1-alpha)^k`.
- `blendUntil_eq_repeatBlend`: threshold early stop equals a sequential prefix of copies.
- `interleaved_merge_changes_output`: counterexample showing non-contiguous equal-depth copies around another particle cannot be merged.

Axioms for the remaining theorems are at most `propext`, `Classical.choice`, `Quot.sound`. No `sorry`/`admit`. Scope: exact real arithmetic only.

## License

Apache-2.0 (see `LICENSE`).
