/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Secular
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovering visible eigenvectors and identifying inactive levels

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

/-- Reduced resolvent applied to w. At an inactive energy the missing
coordinate is set to zero. -/
def projectedResolvent (e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) (E : ι → ℝ)
    (w : EuclideanSpace ℂ V) (d : ℝ) :=
  ∑ i, (⟪e i,w⟫_ℂ / ((d-E i:ℝ):ℂ)) • e i

omit [DecidableEq V] in
/-- Its marked overlap is the secular sum. -/
theorem resolvent_read (e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) (E : ι → ℝ)
    (w : EuclideanSpace ℂ V) (d : ℝ) :
    ⟪w,projectedResolvent e E w d⟫_ℂ = (secular e E w d:ℂ) := by
  rw [projectedResolvent,inner_sum,secular,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right,← inner_conj_symm w (e i),Complex.ofReal_div,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,div_mul_eq_mul_div]

/-- The resolvent identity holds when the weight at the tested
energy vanishes. -/
theorem resolvent_image (he : ∀ i, op H (e i) = (E i:ℂ) • e i)
    (hu : ∀ i, d = E i → ⟪e i,w⟫_ℂ = 0) :
    (d:ℂ) • projectedResolvent e E w d - op H (projectedResolvent e E w d) = w := by
  rw [projectedResolvent,Finset.smul_sum,map_sum,← Finset.sum_sub_distrib]
  refine Eq.trans ?_ (e.sum_repr w)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,he,smul_smul,smul_smul,← sub_smul,mul_comm _ (E i:ℂ),
    ← sub_mul,← Complex.ofReal_sub,OrthonormalBasis.repr_apply_apply]
  by_cases hi : d = E i
  · rw [hu i hi,zero_div,mul_zero]
  rw [mul_div_cancel₀ _ (by exact_mod_cast sub_ne_zero.mpr hi : ((d-E i:ℝ):ℂ) ≠ 0)]

/-- Exact characterization for eigenstates with nonzero marked
overlap, covering both inactive and repeated levels. -/
theorem visible_iff (hh : H.IsHermitian) (he : ∀ i, op H (e i) = (E i:ℂ) • e i)
    (w : EuclideanSpace ℂ V) (d : ℝ) :
    (∃ x, op (H+target w) x = (d:ℂ) • x ∧ ⟪w,x⟫_ℂ ≠ 0) ↔
      (∀ i, d = E i → ⟪e i,w⟫_ℂ = 0) ∧ secular e E w d = 1 := by
  constructor
  · rintro ⟨x,hx,hv⟩
    refine ⟨?_,equation_17 hh he hx hv⟩
    intro i hi
    have hr := secular_row hh he hx i
    rw [hi,sub_self,Complex.ofReal_zero,zero_mul] at hr
    exact (mul_eq_zero.mp hr.symm).resolve_left hv
  rintro ⟨hu,hf⟩
  have hr := resolvent_read e E w d
  rw [hf,Complex.ofReal_one] at hr
  have hv := resolvent_image he hu
  refine ⟨projectedResolvent e E w d,?_,by rw [hr]; exact one_ne_zero⟩
  rw [map_add,_root_.add_apply,apply_target,hr,one_smul,add_comm]
  exact (sub_eq_iff_eq_add.mp hv).symm

omit [DecidableEq V] in
/-- The sum excluding the first direction is exactly one minus the
squared overlap. This is the term before equation 19 is simplified. -/
theorem omitted_weight [DecidableEq ι] (e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V))
    (i : ι) (hw : ‖w‖ = 1) :
    ∑ j ∈ Finset.univ.erase i, ‖⟪e j,w⟫_ℂ‖^2 = 1-‖⟪e i,w⟫_ℂ‖^2 := by
  rw [eq_sub_iff_add_eq,Finset.sum_erase_add _ _ (Finset.mem_univ _),
    e.sum_sq_norm_inner_right,hw,one_pow]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
