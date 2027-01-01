/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Diagonal, edge and endpoint coefficients

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Coherent Tunneling
open scoped Classical
variable {n m k j w a b : ℕ} {s t x y z r E C ε : ℝ}
variable {v u : Fin (n+1) → ℝ}

namespace Profiles



/-- No self-couplings arise from spin flips. -/
theorem diagonal_entry (n : ℕ) (t : ℝ) (i : Fin (n+1)) :
    chain n t i i = cost n i.val := by
  simp [chain,problem,spinSx]

/-- The upper entry is the negative of the strength times the edge weight. -/
theorem hopping_entry (t : ℝ) (i : Fin n) :
    chain n t i.castSucc i.succ = -t*edge n i.val := by
  have h : i.castSucc ≠ i.succ := by intro h;have := congrArg Fin.val h;simp at this
  rw [chain,problem,spin_split,Matrix.add_apply,diagonal_apply_ne _ h,
    Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply]
  simp only [upper,Matrix.of_apply,Fin.val_succ,Fin.val_castSucc,ite_true,
    ite_eq_right (show i.val+1+1 ≠ i.val by omega),smul_eq_mul]
  ring

/-- Every normalized ground energy is at most zero, by testing the left endpoint. -/
theorem energy_nonpos (hv : Ground (chain n t) v) : mean v (chain n t) ≤ 0 := by
  have h := ground_lower (hermitian n t) hv (Pi.single (0:Fin (n+1)) (1:ℝ))
  simpa [mean,mulVec,dotProduct,Pi.single_apply,diagonal_entry,cost_zero] using h

/-- The endpoint row contains precisely the square root of n. -/
theorem endpoint_spin (hn : 0 < n) (v : Fin (n+1) → ℝ) :
    2*(spinSx n *ᵥ v) 0 = √(n:ℝ)*v ⟨1,by omega⟩ := by
  have hz : ((upper n)ᵀ *ᵥ v) 0 = 0 := by simp [mulVec,dotProduct,upper]
  rw [spin_split,add_mulVec,Pi.add_apply,hz,upper_apply,dite_eq_left (show (0:Fin (n+1)).val < n from hn)]
  simp only [edge,Fin.val_zero,Nat.cast_zero,zero_add,sub_zero,one_mul,add_zero]
  ring

/-- Coordinate equation with a positive factor on the high sites. -/
theorem coordinate (he : chain n t *ᵥ v = E • v) (i : Fin (n+1)) :
    (cost n i.val-E)*v i = t*(2*(spinSx n *ᵥ v) i) := by
  have h := congrFun he i
  simp only [chain,problem,add_mulVec,smul_mulVec,mulVec_diagonal,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
  linarith

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
