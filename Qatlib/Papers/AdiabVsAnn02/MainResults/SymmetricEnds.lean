/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricDecay
public import Qatlib.Papers.AdiabVsAnn02.MainResults.OrderedRigidity
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricSuccess
public import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ground distributions at the two ends of the symmetric path

Reflection symmetry of the initial driver suffices for the initial
side of the cut. The final diagonal cost has a solution at zero
weight. These endpoint comparisons work for both parities of n.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Finset Matrix Coherent
variable {n q : ℕ}

/-- Probability on the left of the cut minus probability on the right. -/
def imbalance (v : Fin (n+1) → ℝ) :=
  ∑ i, if i.val ≤ cut n then (v i)^2 else -((v i)^2)

private theorem reflect_upper (i j : Fin (n+1)) :
    upper n i.rev j.rev = upper n j i := by
  have hi := Fin.rev_add_cast i
  have hj := Fin.rev_add_cast j
  have hr : i.rev.val+1 = j.rev.val ↔ j.val+1 = i.val := by omega
  simp only [upper,of_apply,hr]
  split
  · rename_i h
    have hi' : (i.rev.val:ℝ)+1 = n-(j.val:ℝ) := by
      have he : i.rev.val+1+j.val = n := by omega
      have hc := congrArg (fun z : ℕ => (z:ℝ)) he
      push_cast at hc
      linarith
    have hj' : (n:ℝ)-i.rev.val = j.val+1 := by linarith
    rw [edge,edge,hi',hj',mul_comm ((n:ℝ)-j.val)]
  · rfl

private theorem reflect_driver (q : ℕ) (i j : Fin (n+1)) :
    symH q n 0 i.rev j.rev = symH q n 0 i j := by
  simp only [symH,sub_zero,one_smul,zero_smul,spinH0,unitDriver,
    spin_split,Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,transpose_apply,reflect_upper]
  rw [add_comm (upper n j i)]
  simp [one_apply,Fin.rev_injective.eq_iff]

private theorem reflected_sum (f : Fin (n+1) → ℝ) :
    ∑ i : Fin (n+1), f i.rev = ∑ i, f i := Equiv.sum_comp Fin.revPerm f

private theorem reflect_energy (q : ℕ) (v : Fin (n+1) → ℝ) :
    mean (fun i => v i.rev) (symH q n 0) = mean v (symH q n 0) := by
  unfold mean mulVec dotProduct
  rw [← reflected_sum (fun i => v i * ∑ j, symH q n 0 i j * v j)]
  apply sum_congr rfl
  intro i _
  rw [← reflected_sum (fun j => symH q n 0 i.rev j * v j)]
  simp only [reflect_driver]

private theorem reflect_imbalance (hn : 10000 ≤ n) (v : Fin (n+1) → ℝ) :
    imbalance (fun i => v i.rev) ≤ -imbalance v := by
  rw [imbalance,imbalance,← sum_neg_distrib,← reflected_sum
    (fun i : Fin (n+1) => -(if i.val ≤ cut n then (v i)^2 else -((v i)^2)))]
  apply sum_le_sum
  intro i _
  have hi := Fin.rev_add_cast i
  have hc := (cut_inside hn).2.2
  split <;> split
  · omega
  · rw [neg_neg]
  · exact le_rfl
  · linarith [sq_nonneg (v i.rev)]

/-- At s = 0 there is a normalized ground state with at least half
of its probability strictly to the right of the cut. -/
theorem initial (q : ℕ) (hn : 10000 ≤ n) :
    ∃ v, Ground (symH q n 0) v ∧ imbalance v ≤ 0 := by
  obtain ⟨v,hv,_⟩ := separated (symH_isHermitian q n 0) (by rw [Fintype.card_fin]; omega)
  by_cases h : imbalance v ≤ 0
  · exact ⟨v,hv,h⟩
  refine ⟨fun i => v i.rev,⟨?_,?_⟩,(reflect_imbalance hn v).trans (neg_nonpos.mpr (le_of_not_ge h))⟩
  · exact (reflected_sum (fun i => (v i)^2)).trans hv.1
  · intro x hx
    rw [reflect_energy]
    exact hv.2 x hx

/-- At s = 1 the basis vector at weight zero is a normalized minimum
and has all its probability to the left of the cut. -/
theorem terminal (hq : 3 ≤ q) (hn : 10000 ≤ n) :
    ∃ v, Ground (symH q n 1) v ∧ imbalance v = 1 := by
  let v : Fin (n+1) → ℝ := Pi.single 0 1
  have he : symH q n 1 = symHP q n := by simp [symH]
  have hp (i : Fin (n+1)) : 0 ≤ cost13 q n i.val := by
    rcases Nat.eq_zero_or_pos i.val with h|h
    · rw [h,cost13_zero]
    · exact (Annealing.cost_positive (by omega) hq h (by omega)).le
  have hz : mean v (symHP q n) = 0 := by
    rw [symHP,mean_diag]
    simp [v,Pi.single_apply,cost13_zero]
  rw [he]
  refine ⟨v,⟨by simp [v,Pi.single_apply],?_⟩,?_⟩
  · intro x _
    rw [hz,symHP,mean_diag]
    exact sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (hp i))
  · rw [imbalance,sum_eq_single_of_mem 0 (mem_univ _)]
    · simp [v]
    · intro j _ hj
      simp [v,hj]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
