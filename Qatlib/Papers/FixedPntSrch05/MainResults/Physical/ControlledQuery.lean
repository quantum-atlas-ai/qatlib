/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.ConditionalGate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Implementing the controlled test with one ordinary XOR call

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
variable {I : Type} [Fintype I] [DecidableEq I] {M : I → Bool} {ψ : QState I}
variable {ε r f : ℝ} {q n j : ℕ}


namespace Directed

/-- Action of the binary oracle without assuming a blank input. -/
theorem xor_action (M : I → Bool) (v : QState (I × Bool)) (i : I) (b : Bool) :
    (testGate M *ᵥ v) (i,b) = v (i, if M i then !b else b) :=
  applyGate_permMatrix (involution M) v (i,b)

/-- The conditional Hadamards undo each other on every branch. -/
theorem unmask (C : I → Bool) (v : QState (I × Bool)) :
    maskGate C *ᵥ (maskGate C *ᵥ v) = v := by
  funext x
  rcases x with ⟨i,b⟩
  simp only [maskGate,slice]
  rw [Matrix.mulVec_mulVec]
  cases C i <;> simp [hadamard_mul_self]

/-- A disabled control sees the uniform flag, which is invariant under XOR.
An enabled control sees an ordinary membership query on zero. -/
theorem masked (C M : I → Bool) (v : QState I) :
    testGate M *ᵥ (maskGate C *ᵥ blank v) =
      maskGate C *ᵥ (testGate (fun i => C i && M i) *ᵥ blank v) := by
  funext x
  rcases x with ⟨i,b⟩
  rw [xor_action]
  simp only [maskGate,slice,measured]
  cases hc : C i <;> cases hm : M i <;> cases b <;>
    simp [Matrix.mulVec_apply_eq_sum,blank,keep,hc,hm,hadamard_apply_false]

/-- Exact controlled-oracle semantics on the reachable states. There is
no claim of operator equality on a dirty answer wire. -/
theorem one_query (C M : I → Bool) (v : QState I) :
    oneCall C M *ᵥ blank v = testGate (fun i => C i && M i) *ᵥ blank v := by
  rw [oneCall,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,masked,unmask]

/-- At every iteration of the two-ancilla loop the source oracle may be
implemented by one ordinary query, including the very last call. -/
theorem query_at_depth (M : I → Bool) {U : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (i : I) (q : ℕ) :
    oneCall Prod.fst (readData M) *ᵥ ready M r U i q =
      testGate (select M) *ᵥ ready M r U i q := by
  rw [ready_eq M hu hr,one_query]
  rfl

end Directed

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
