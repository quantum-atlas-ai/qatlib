/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SmallBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Distance of a trial vector from a resolved eigenline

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

/-- Locate a genuine basis eigenvalue without assuming the trial
vector is normalized. -/
theorem find_level [Nonempty V] (hh : H.IsHermitian) (hx : 1/2 ≤ ‖x‖)
    (he : ‖op (shifted H a) x‖ ≤ η) : ∃ i, |hh.eigenvalues i-a| ≤ 2*η := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun i => |hh.eigenvalues i-a|) Finset.univ_nonempty
  have hu := distance_lower (a := a) hh (abs_nonneg _) (fun j => hi j (Finset.mem_univ j)) x
  exact ⟨i,by linarith [mul_le_mul_of_nonneg_left hx (abs_nonneg (hh.eigenvalues i-a))]⟩

/-- Excluding one distinguished mode where the residual might vanish,
the norm of the remaining component is still controlled by the gap. -/
theorem resolved_distance (hh : H.IsHermitian) (i : V) (hb : 0 ≤ b)
    (hd : ∀ j, j ≠ i → b ≤ |hh.eigenvalues j-a|) (x : EuclideanSpace ℂ V) :
    b*‖x - ⟪hh.eigenvectorBasis i,x⟫_ℂ • hh.eigenvectorBasis i‖ ≤
      ‖op (shifted H a) x‖ := by
  let e := hh.eigenvectorBasis
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,← e.sum_sq_norm_inner_right (x - ⟪e i,x⟫_ℂ • e i),
    ← e.sum_sq_norm_inner_right (op (shifted H a) x),Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [inner_sub_right,inner_smul_right]
  by_cases he : j = i
  · subst j
    rw [unit_inner (e.orthonormal.norm_eq_one i),mul_one,sub_self,norm_zero,
      zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact sq_nonneg _
  rw [e.orthonormal.inner_eq_zero he,mul_zero,sub_zero,coefficient hh,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ hb (abs_nonneg _)).mpr (hd j he)) (sq_nonneg _)

omit [DecidableEq V] in
/-- Replace any multiple of a unit vector by a unit phase with at most
twice the error when the target vector is normalized. -/
theorem normalize_phase {q : ℂ} (hs : ‖s‖ = 1) (hv : ‖v‖ = 1)
    (he : ‖s-q • v‖ ≤ b) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ ‖s-r • v‖ ≤ 2*b := by
  by_cases hq : q = 0
  · rw [hq,zero_smul,sub_zero,hs] at he
    refine ⟨1,norm_one,?_⟩
    rw [one_smul]
    exact (norm_sub_le _ _).trans (by linarith)
  let r := q/(‖q‖:ℂ)
  have hn := norm_pos_iff.mpr hq
  have hr : ‖r‖ = 1 := by
    unfold r
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,
      div_self hn.ne']
  have hm : q = (‖q‖:ℂ)*r := (mul_div_cancel₀ _ (by exact_mod_cast hn.ne')).symm
  have hu := (abs_norm_sub_norm_le _ _).trans he
  rw [hs,norm_smul,hv,mul_one,abs_sub_comm] at hu
  refine ⟨r,hr,(norm_sub_le_norm_sub_add_norm_sub _ (q • v) _).trans ?_⟩
  have hf : ‖q • v - r • v‖ ≤ b := by
    have hp : q • v - r • v = ((‖q‖-1:ℝ):ℂ) • (r • v) := by
      rw [Complex.ofReal_sub,Complex.ofReal_one,← mul_smul,sub_mul,one_mul,← hm,
        sub_smul]
    rwa [hp,scale_norm,norm_smul,hr,hv,mul_one,mul_one]
  linarith

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
