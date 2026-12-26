import FiberReuse
import Lean

/-! Axiom audit for the published `FiberReuse` library.

This check imports `FiberReuse` and asserts the exact transitive axioms of
each theorem. Any proof edit that introduces an extra axiom (including
`sorryAx`) fails the build. The allowed axioms are the standard Lean/Mathlib
ones (`propext`, `Classical.choice`, `Quot.sound`). -/

open Lean Elab Command

/-- Published declarations and their expected exact axiom sets. -/
def expectedFiberReuseAxioms : List (Name × List Name) :=
  [ (``FiberReuse.sameFiber_equivalence, []),
    (``FiberReuse.sameFiber_of_apply_eq, [``propext]),
    (``FiberReuse.repeatBlend_transmittance, [``propext, ``Classical.choice, ``Quot.sound]),
    (``FiberReuse.repeatBlend_feature, [``propext, ``Classical.choice, ``Quot.sound]),
    (``FiberReuse.repeatBlend_eq_single_effectiveAlpha,
      [``propext, ``Classical.choice, ``Quot.sound]),
    (``FiberReuse.blendUntil_eq_repeatBlend,
      [``propext, ``Classical.choice, ``Quot.sound]),
    (``FiberReuse.interleaved_merge_changes_output,
      [``propext, ``Classical.choice, ``Quot.sound]) ]

elab "#check_fiber_reuse_axioms" : command => do
  let env ← getEnv
  for (decl, expected) in expectedFiberReuseAxioms do
    if env.find? decl |>.isNone then
      throwError "FiberReuse declaration is missing: {decl}"
    let actual ← Lean.collectAxioms decl
    let actualList := actual.toList.eraseDups
    if actualList.length != expected.length || !expected.all (actualList.contains ·) then
      throwError "unexpected axioms for {decl}: got {actualList}, expected {expected}"
  logInfo m!"FiberReuse axiom audit passed for {expectedFiberReuseAxioms.length} declarations"

#check_fiber_reuse_axioms
