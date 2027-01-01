/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.NineDegree
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounding nonconstant line eigenvalues by variation in one letter

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

namespace Decoration

variable {δ₀ D : ℝ} {i j : V}
variable {q l : ℕ} {γ : ℝ}
open Function

variable {g : Base q → ℂ} {u v : Base q} {l : Fin 9}

/-- After any common update, agreement outside l is preserved. -/
theorem same_update (h : sameOff l u v) (i : Fin 9) (b : Fin q) :
    sameOff l (update u i b) (update v i b) := by
  intro j hj
  by_cases he : j = i
  · rw [he,update_self,update_self]
  rw [update_of_ne he,update_of_ne he,h j hj]

/-- Updating the one possibly differing letter identifies the two words. -/
theorem merge (h : sameOff l u v) (b : Fin q) : update u l b = update v l b := by
  funext j
  by_cases he : j = l
  · rw [he,update_self,update_self]
  rw [update_of_ne he,update_of_ne he,h j he]

/-- Difference of the line sums, with the common l-th line removed. -/
theorem line_difference (h : sameOff l u v)
    (hm : ∀ i j, sameOff l i j → ‖g i-g j‖ ≤ d) :
    ‖(∑ i : Fin 9, ∑ b : Fin q, g (update u i b)) -
      (∑ i : Fin 9, ∑ b : Fin q, g (update v i b))‖ ≤ 8*q*d := by
  let f := fun (i : Fin 9) (b : Fin q) => g (update u i b)-g (update v i b)
  have he : ∑ b, f l b = 0 := Finset.sum_eq_zero fun b _ => by
    unfold f
    rw [merge h b,sub_self]
  have hu (i : Fin 9) : ‖∑ b, f i b‖ ≤ (q:ℝ)*d := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ =>
      hm _ _ (same_update h i b)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [← Finset.sum_sub_distrib]
  change ‖∑ i, ∑ b, f i b‖ ≤ _
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ l),he,add_zero]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hu i).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  norm_num
  ring

/-- An eigenvalue with absolute value greater than 56q for the scaled
line sum forces invariance under every one-coordinate change. -/
theorem equal_at (he : ∀ w, ((a+61:ℝ):ℂ)*g w =
    7*∑ i : Fin 9, ∑ b : Fin q, g (update w i b)) (ha : 56*q < |a+61|)
    (h : sameOff l u v) : g u = g v := by
  let S := Finset.univ.filter (fun p : Base q × Base q => sameOff l p.1 p.2)
  have hs : (u,v) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  let f := fun p : Base q × Base q => ‖g p.1-g p.2‖
  obtain ⟨⟨x,y⟩,hp,hm⟩ := Finset.exists_max_image S f ⟨_,hs⟩
  have ht : sameOff l x y := (Finset.mem_filter.mp hp).2
  have hd (w z) (hz : sameOff l w z) : ‖g w-g z‖ ≤ ‖g x-g y‖ :=
    hm (w,z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
  have hf : |a+61| * ‖g x-g y‖ ≤ 56*q*‖g x-g y‖ := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,mul_sub,he,he,← mul_sub,norm_mul,
      Complex.norm_ofNat]
    linarith [line_difference ht hd]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    ((hd _ _ h).trans (le_of_not_gt fun h' => (mul_lt_mul_of_pos_right ha h').not_ge hf)))

end Decoration

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
