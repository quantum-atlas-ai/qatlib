/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.QuadraticNorm
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.StateTaylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong convergence on the dense finite number core at small times
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


/-- The finite-dimensional matrix exponential of one physical pulse. -/
def Axis.block (a : Axis) (t : ℝ) (D : ℕ) : Op D := NormedSpace.exp (t • a.op D)

/-- Every finite pulse is exactly unitary for all real times. -/
theorem Axis.block_unitary (a : Axis) (t : ℝ) (D : ℕ) :
    a.block t D ∈ Matrix.unitaryGroup (Fin D) ℂ :=
  general_trotter_exp_unitary _ _ (a.skew D)

/-- The common degree less than n polynomial is evaluated at the
smallest dimension that safely contains all powers through n. -/
def Axis.poly (a : Axis) (m n : ℕ) (t : ℝ) (v : State) :=
  ∑ j ∈ Finset.range n, (weight t j : ℂ) • lift ((a.op (m+2*n))^j) v

/-- A real Taylor coefficient acting in the finite space extends
to the same scalar on the common complex Hilbert space. -/
theorem pad_real (D : ℕ) (c : ℝ) (x : Space (Fin D)) :
    pad D (c • x) = (c:ℂ) • pad D x := by
  rw [← Complex.coe_smul c x,map_smul]

/-- Powers with two sufficiently large cutoffs agree as states. -/
theorem Axis.power_eq (a : Axis) {m D E : ℕ} {v : State} (hv : Low m v)
    (j : ℕ) (hd : m+2*j ≤ D) (he : m+2*j ≤ E) :
    lift ((a.op D)^j) v = lift ((a.op E)^j) v :=
  by
    obtain ⟨w,_,hw⟩ := Local.pow a.locality j hv
    have hz := (hw D hd).trans (hw E he).symm
    exact hz

/-- At any larger cutoff, the finite pulse polynomial on a low state
is exactly the same element of the infinite Hilbert space. -/
theorem Axis.poly_eq (a : Axis) {m D : ℕ} {v : State} (hv : Low m v)
    (n : ℕ) (hd : m+2*n ≤ D) (t : ℝ) :
    a.poly m n t v = pad D
      (∑ j ∈ Finset.range n, weight t j • onState (cut D v) ((a.op D)^j)) := by
  rw [poly,map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have he := a.power_eq (D := m+2*n) (E := D) hv j (by omega) (by omega)
  rw [he,pad_real,lift_eq]

/-- A bound independent of the potentially much larger final cutoff D. -/
theorem Axis.poly_error (a : Axis) {m D : ℕ} {v : State} (hv : Low m v)
    (n : ℕ) (hd : m+2*n ≤ D) (t : ℝ) :
    dist (lift (a.block t D) v) (a.poly m n t v) ≤
      weight (((m+2*n:ℕ):ℝ)*|t|) n * ‖v‖ := by
  rw [dist_eq_norm,lift_eq,a.poly_eq hv n hd t,← map_sub,norm_pad]
  refine (state_taylor _ _ n (a.skew D) t).trans ?_
  have he := Local.power_bound a.locality a.norm_le hv n hd
  refine (mul_le_mul_of_nonneg_right he (weight_nn (abs_nonneg _) n)).trans_eq ?_
  rw [weight,weight,mul_pow]
  ring

/-- When the argument of the factorial coefficient grows at most
as n/6, the coefficient is at most 2^(-n). -/
theorem geometric_weight {n : ℕ} {x : ℝ} (hn : 0 < n)
    (hx : 0 ≤ x) (he : 6*x ≤ n) : weight x n ≤ (1/2 : ℝ)^n := by
  calc
    _ = weight 1 n * x^n := by rw [weight,weight,one_pow]; ring
    _ ≤ (3/(n:ℝ))^n * x^n := mul_le_mul_of_nonneg_right (weight_one_le hn) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      field_simp
      linarith

/-- The fixed core is a convergence domain of the Galerkin pulses
for every small time, uniformly over all larger cutoffs. -/
theorem Axis.cauchy_low (a : Axis) {m : ℕ} {v : State} (hv : Low m v)
    {t : ℝ} (ht : |t| ≤ 1/18) : CauchySeq fun D => lift (a.block t D) v := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num)).mul_const ‖v‖
  rw [zero_mul] at hl
  obtain ⟨n,h1,h2,h3⟩ := ((eventually_ge_atTop m).and
    ((eventually_gt_atTop 0).and (hl.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))))).exists
  have hg : weight (((m+2*n:ℕ):ℝ)*|t|) n ≤ (1/2 : ℝ)^n := by
    refine geometric_weight h2 (by positivity) ?_
    have hmn : (m:ℝ) ≤ n := by exact_mod_cast h1
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (m:ℝ)+2*n)]
  have hb (D : ℕ) (hd : m+2*n ≤ D) :
      dist (lift (a.block t D) v) (a.poly m n t v) < ε/2 :=
    (a.poly_error hv n hd t).trans_lt ((mul_le_mul_of_nonneg_right hg (norm_nonneg v)).trans_lt h3)
  refine ⟨m+2*n,fun D hd E he => ?_⟩
  exact (dist_triangle_right _ _ (a.poly m n t v)).trans_lt (by linarith [hb D hd,hb E he])

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
