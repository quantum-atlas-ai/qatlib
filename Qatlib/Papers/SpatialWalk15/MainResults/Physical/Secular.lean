/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.PairedTransfer
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The rank-one secular equation without simplicity assumptions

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

variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)}
variable {E : ι → ℝ}

/-- The weighted rational function in equation 17. The use of
modulus squares avoids a phase convention for the free basis. -/
def secular (e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) (E : ι → ℝ)
    (w : EuclideanSpace ℂ V) (d : ℝ) := ∑ i, ‖⟪e i,w⟫_ℂ‖^2/(d-E i)

/-- Reading the perturbed eigenvalue equation one coordinate at a time
requires no division by an energy difference. -/
theorem secular_row (hh : H.IsHermitian) (he : ∀ i, op H (e i) = (E i:ℂ) • e i)
    (hx : op (H+target w) x = (d:ℂ) • x) (i : ι) :
    ((d-E i:ℝ):ℂ)*⟪e i,x⟫_ℂ = ⟪w,x⟫_ℂ * ⟪e i,w⟫_ℂ := by
  rw [map_add,_root_.add_apply,apply_target] at hx
  have hr := congrArg (fun y => ⟪e i,y⟫_ℂ) hx
  simp only [inner_add_right,inner_smul_right] at hr
  rw [← test_hermitian hh,he i,inner_smul_left,Complex.conj_ofReal] at hr
  rw [Complex.ofReal_sub,sub_mul,← hr,add_sub_cancel_left]

omit [DecidableEq V] in
/-- The coefficient identity after multiplying by the conjugate.
When the weight vanishes, this equality needs no denominator at all. -/
theorem secular_term (h : ((d-a:ℝ):ℂ)*⟪s,x⟫_ℂ = ⟪w,x⟫_ℂ * ⟪s,w⟫_ℂ)
    (hu : d = a → ⟪s,w⟫_ℂ = 0) :
    ⟪w,s⟫_ℂ * ⟪s,x⟫_ℂ = ⟪w,x⟫_ℂ * ((‖⟪s,w⟫_ℂ‖^2/(d-a):ℝ):ℂ) := by
  by_cases he : d = a
  · rw [← inner_conj_symm w s,hu he,map_zero,zero_mul,norm_zero,zero_pow (by decide : 2 ≠ 0),
      zero_div,Complex.ofReal_zero,mul_zero]
  have hn : ((d-a:ℝ):ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr he
  rw [← inner_conj_symm w s,Complex.ofReal_div,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj,← mul_div_assoc,eq_div_iff hn]
  calc
    _ = (starRingEnd ℂ) ⟪s,w⟫_ℂ * (((d-a:ℝ):ℂ)*⟪s,x⟫_ℂ) := by ring
    _ = _ := by rw [h]; ring

/-- For an eigenstate visible to the marked vector, the secular
condition is necessary, including energies with only zero weights. -/
theorem equation_17 (hh : H.IsHermitian) (he : ∀ i, op H (e i) = (E i:ℂ) • e i)
    (hx : op (H+target w) x = (d:ℂ) • x) (hv : ⟪w,x⟫_ℂ ≠ 0) :
    secular e E w d = 1 := by
  have ht : ⟪w,x⟫_ℂ = ⟪w,x⟫_ℂ * (secular e E w d:ℂ) := by
    rw [secular,Complex.ofReal_sum,Finset.mul_sum]
    refine (e.sum_inner_mul_inner w x).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    have hr := secular_row hh he hx i
    apply secular_term hr
    intro hi
    rw [hi,sub_self,Complex.ofReal_zero,zero_mul] at hr
    exact (mul_eq_zero.mp hr.symm).resolve_left hv
  have hs := mul_left_cancel₀ hv (show ⟪w,x⟫_ℂ * (secular e E w d:ℂ) = ⟪w,x⟫_ℂ * 1 by
    rw [mul_one,← ht])
  exact_mod_cast hs

/-- The complementary case in which cancelling the overlap would
lose an eigenstate. -/
theorem unchanged (he : op H x = (a:ℂ) • x) (hz : ⟪w,x⟫_ℂ = 0) :
    op (H+target w) x = (a:ℂ) • x := by
  rw [map_add,_root_.add_apply,apply_target,hz,zero_smul,add_zero,he]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
