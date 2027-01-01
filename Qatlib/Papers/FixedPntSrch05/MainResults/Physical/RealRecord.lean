/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.RealGates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The completely deferred implementation also uses real arithmetic

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}

namespace RealCircuit

open Deferred

/-- A wire permutation does not introduce phases. -/
theorem reindexed (e : I ≃ J) {U : Matrix I I ℂ} (h : realGate U) :
    realGate (BitCarriers.reindexMatrix e U) :=
  fun i j => h (e.symm i) (e.symm j)

variable [DecidableEq I] [Fintype I]

/-- Both masks, the ordinary XOR, and the relabelling use real entries. -/
theorem real_probe (i : Fin q) (M : I → Bool) : realGate (compiledProbe i M) :=
  reindexed _ (masked_xor _ _)

/-- A complete chronological list of real conditional steps maps a real
initial operator to one with real entries. -/
theorem list_real (l : List (Fin q)) (M : I → Bool) {φ : QState (Bool × I)}
    (h : realState φ) {U : Matrix (Flags q × (Bool × I)) (Flags q × (Bool × I)) ℂ}
    (hu : realGate U) :
    realGate (l.foldl (fun A j => reflectIf (flags q) j φ * (compiledProbe j M * A)) U) := by
  induction l generalizing U with
  | nil => exact hu
  | cons k l ih =>
    rw [List.foldl_cons]
    apply ih
    apply product _ (product (real_probe _ _) hu)
    apply block
    intro c
    split
    · exact reflection h
    · exact idle

/-- Real input gates suffice for every q in the deferred implementation,
including the compilation to the ordinary membership oracle. -/
theorem real_complete {U : Matrix I I ℂ} (h : realGate U) (q : ℕ)
    (M : I → Bool) (r : ℝ) (i : I) : realGate (complete q M r U i) :=
  product (list_real (schedule q q) M (joint_real r (apply_real h (basis i))) idle)
    (tensor idle (tensor (tilted r) h))

end RealCircuit

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
