/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.CircuitExport.Reversible

@[expose] public section

/-! Source-level specification of the unregistered two-width composition workload. -/

namespace Qatlib.Concepts.CircuitExport

open Matrix Qatlib.Foundations.PureStateMath
open scoped Classical

private theorem no_locals {n : Nat} (x : Reg n) : zeroLocals 0 x = x := by
  funext i
  exact Fin.addCases_left ..

/-- The internal call applies a CNOT with the specified relative phase. -/
theorem phased_cx_matrix (inputs : Bindings []) :
    phasedCx.matrix inputs = (phaseValue (3/8)) • basisAction (cxBits (0 : Fin 2) 1) := by
  have gphase : (Matrix.diagonal (fun _ : Reg 2 => phaseValue (3/8))) =
      phaseValue (3/8) • (1 : Operator 2) := by
    ext r c
    by_cases same : r = c <;> simp [Matrix.smul_apply, same]
  ext r c
  change Reg 2 at r c
  change ((Circuit.seq (cx (0 : Fin 2) 1) (.gphase (3/8))).matrix inputs)
    (zeroLocals 0 r) (zeroLocals 0 c) = _
  rw [no_locals, no_locals, Circuit.matrix, Circuit.matrix, cx_matrix inputs 0 1 (by decide),
    gphase, Matrix.smul_mul, one_mul]

/-- For arbitrary legal widths and counts, the reversed call uses its reversed ordered port view
and applies the complete inverse power, including the complex phase, under the final guard. -/
theorem composition_matrix (n m count : Nat) (hn : 0 < n) (hm : 0 < m) (inputs : Bindings []) :
    let forward := crossingView n m hn hm
    let backward : View (n + m + 1) 2 :=
      ⟨fun i => forward i.rev, fun {_ _} eq => by simpa using congrArg Fin.rev (forward.injective eq)⟩
    let U := phaseValue (3/8) • basisAction (cxBits (0 : Fin 2) 1)
    let op := controlled (View.single (Fin.last (n + m))) 1 (((backward.place U)^count)ᴴ) *
      forward.place U
    ∀ r c : Reg (n+m+1), (composition n m count hn hm).matrix inputs r c = op r c := by
  let f := crossingView n m hn hm
  let rview : View (n+m+1) 2 :=
    ⟨fun i => f i.rev, fun {_ _} eq => by simpa using congrArg Fin.rev (f.injective eq)⟩
  dsimp only
  intro r c
  change (controlled (View.single (Fin.last (n+m))) 1 (((rview.place (phasedCx.matrix inputs))^count)ᴴ) *
    f.place (phasedCx.matrix inputs)) (zeroLocals 0 r) (zeroLocals 0 c) = _
  rw [no_locals, no_locals, phased_cx_matrix]

end Qatlib.Concepts.CircuitExport
