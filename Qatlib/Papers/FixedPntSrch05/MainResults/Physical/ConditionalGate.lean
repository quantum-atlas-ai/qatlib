/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.CircuitLoop
public import Qatlib.Foundations.Information.States.PureStateMath.PolymorphicPartialTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coherent controls on finite products and a single binary query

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

open PolymorphicPartialTrace
variable {C : Type} [Fintype C] [DecidableEq C]

/-- On a fixed control slice, coherent selection is ordinary matrix multiplication. -/
theorem slice (A : C → Matrix I I ℂ) (v : QState (C × I)) (c : C) (i : I) :
    (controlledBlock A *ᵥ v) (c,i) = (A c *ᵥ (fun j => v (c,j))) i := by
  rw [mulVec_apply_eq_sum, Fintype.sum_prod_type,Finset.sum_eq_single c]
  · simp only [controlledBlock,ite_true,mulVec_apply_eq_sum]
  · intro b _ hb
    simp [controlledBlock,hb.symm]
  · simp

/-- Every conditional gate is unitary on the entire space, including unused controls. -/
theorem controlled [DecidableEq I] {A : C → Matrix I I ℂ}
    (h : ∀ c, A c ∈ unitaryGroup I ℂ) :
    controlledBlock A ∈ unitaryGroup (C × I) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose]
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single a]
  · by_cases e : a = b
    · subst b
      have ha := Matrix.mem_unitaryGroup_iff'.mp (h a)
      rw [Matrix.star_eq_conjTranspose] at ha
      simpa [controlledBlock,Matrix.mul_apply,one_apply] using
        congrArg (fun m => m i j) ha
    · simp [controlledBlock,e,one_apply]
  · intro d _ hd
    simp [controlledBlock,hd]
  · simp

variable [DecidableEq I]

/-- Change the answer basis only when the query is disabled. -/
def maskGate (C : I → Bool) :=
  controlledBlock fun x => if C x then 1 else Hadamard

/-- The change of answer basis is a genuine unitary. -/
theorem mask_unitary (C : I → Bool) :
    maskGate C ∈ unitaryGroup (I × Bool) ℂ := by
  unfold maskGate
  apply controlled
  intro x
  split
  · exact one_mem _
  · exact hadamard_unitary

/-- One ordinary XOR query surrounded by two conditional single-qubit Hadamards. -/
def oneCall (C M : I → Bool) := maskGate C * testGate M * maskGate C

/-- The compiled membership test is unitary on arbitrary inputs. -/
theorem one_unitary (C M : I → Bool) :
    oneCall C M ∈ unitaryGroup (I × Bool) ℂ :=
  (unitaryGroup _ _).mul_mem
    ((unitaryGroup _ _).mul_mem (mask_unitary C) (test_unitary M)) (mask_unitary C)

end Directed

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
