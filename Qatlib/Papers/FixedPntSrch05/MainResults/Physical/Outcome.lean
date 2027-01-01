/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.BranchMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A Boolean membership oracle with an explicit outcome wire

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
variable {I : Type} [Fintype I] {M : I → Bool} {ψ : QState I}
variable {ε r f : ℝ} {q n j : ℕ}


namespace Directed

/-- The binary query uses the current outcome bit as an XOR target. -/
def toggle (M : I → Bool) (x : I × Bool) : I × Bool :=
  (x.1, if M x.1 then !x.2 else x.2)

omit [Fintype I] in
/-- Querying twice uncomputes the answer on arbitrary inputs. -/
theorem involution (M : I → Bool) : Function.Involutive (toggle M) := by
  rintro ⟨i,b⟩
  cases h : M i <;> simp [toggle,h]

/-- Attach a fresh zero outcome bit to a possibly unnormalized branch. -/
def blank (v : QState I) : QState (I × Bool) :=
  fun x => if x.2 then 0 else v x.1

/-- An unused flag does not change the mass. -/
theorem blank_total (v : QState I) : total (blank v) = total v := by
  simp [total,blank,Fintype.sum_prod_type]

variable [DecidableEq I]

/-- The actual reversible membership query, with one outcome qubit. -/
def testGate (M : I → Bool) := permMatrix (toggle M)

/-- Unitarity holds for every marked set, even the empty set. -/
theorem test_unitary (M : I → Bool) : testGate M ∈ Matrix.unitaryGroup (I × Bool) ℂ :=
  permMatrix_unitary (involution M)

omit [Fintype I] in
/-- Specializing to one coordinate recovers the original paper interface. -/
theorem single (i : I) :
    testGate (fun j => decide (j = i)) = directedFlagOracle i := by
  have h : toggle (fun j => decide (j = i)) = directedFlagToggle i := by
    funext x
    simp [toggle,directedFlagToggle]
  rw [testGate,h,directedFlagOracle]

/-- Reading a specified flag yields the phase-preserving restricted state. -/
theorem measured (M : I → Bool) (v : QState I) (b : Bool) (i : I) :
    (testGate M *ᵥ blank v) (i,b) = keep M b v i := by
  change ApplyGate (permMatrix (toggle M)) _ _ = _
  rw [applyGate_permMatrix (involution M)]
  cases b <;> cases h : M i <;> simp [blank,keep,toggle,h]

/-- The measured Born weight agrees with the corresponding input event. -/
theorem observed (M : I → Bool) (v : QState I) (b : Bool) :
    ∑ i, BornProb (testGate M *ᵥ blank v) (i,b) = mass M b v := by
  simp only [BornProb,measured,mass,total]

end Directed

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
