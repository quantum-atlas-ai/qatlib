/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LocAdiabSrch01.MainResults.SearchTrajectory
import Qatlib.Papers.LocAdiabSrch01.MainResults.Optimality.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Marked action and the separation of all ordered pairs

For Eqs. (27)–(37) of [RolandCerf2002] the signed projector in the
Hamiltonian is `-s |m⟩⟨m|`. In bounding the pairwise derivative, each
mark acts on the state for the *other* mark. Thus the sum in Eq. (35)
is taken with a fixed state. The estimate uses the experiment interval
only and retains the integral of the actual coefficient.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LocAdiabSrch01.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open GapSchedule
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Foundations.PureStateMath.Reflection
open Set MeasureTheory

variable {σ : ℝ → ℝ} {T t : ℝ}
variable {ψ : Fin N → ℝ → QState (Fin N)}

/-- The total separation functional in Eq. (31), in computational coordinates. -/
def separation (v : Fin N → QState (Fin N)) : ℝ :=
  ∑ m, ∑ n, (1 - ‖QInner (v m) (v n)‖^2)

private def rate (m n : Fin N) (s : ℝ) (u v : QState (Fin N)) : ℝ :=
  2 * (((s:ℂ) * (v n * (starRingEnd ℂ) (u n) - v m * (starRingEnd ℂ) (u m))) *
    (starRingEnd ℂ) (QInner u v)).im

private theorem pair_rate (m n : Fin N) (ht : t ∈ Ioo 0 T)
    (hψ : ∀ z, Evolves (fun r => hamiltonian z (σ r)) (ψ z) T) :
    HasDerivAt (fun r => 1 - ‖QInner (ψ m r) (ψ n r)‖^2)
      (rate m n (σ t) (ψ m t) (ψ n t)) t := by
  have h := (((hψ m).overlap (hψ n) ht (hermitian m (σ t))).norm_sq).const_sub 1
  have he (s : ℝ) (u v : QState (Fin N)) :
      QInner u ((hamiltonian m s - hamiltonian n s) *ᵥ v) =
      (s:ℂ) * (v n * (starRingEnd ℂ) (u n) - v m * (starRingEnd ℂ) (u m)) := by
    have hk (j : Fin N) : QInner u (Ket j) = (starRingEnd ℂ) (u j) := by
      simp [QInner, inner_apply, Qatlib.Foundations.PureStateMath.Ket]
    rw [sub_mulVec, action, action, sub_sub_sub_cancel_left,
      AdiabLimit07.MainResults.inner_sub_right, AdiabLimit07.MainResults.inner_smul_right,
      AdiabLimit07.MainResults.inner_smul_right, hk, hk]
    ring
  rw [he] at h
  convert! h using 1
  rw [Complex.inner, mul_assoc Complex.I, Complex.I_mul_re, rate]
  ring

private theorem unit_overlap {u v : QState (Fin N)} (hu : Normalized u)
    (hv : Normalized v) : ‖QInner u v‖ ≤ 1 := by
  have h := inner_norm_le u v
  rwa [show nrmSq u = 1 from hu, show nrmSq v = 1 from hv, Real.sqrt_one, one_mul] at h

private theorem unit_coordinate {u : QState (Fin N)} (hu : Normalized u) (m : Fin N) :
    ‖u m‖ ≤ 1 := by
  simpa [QInner, inner_apply, Qatlib.Foundations.PureStateMath.Ket] using unit_overlap (normalized_ket m) hu

private theorem pair_rate_le (m n : Fin N) {s : ℝ} (hs : 0 ≤ s)
    {u v : QState (Fin N)} (hu : Normalized u) (hv : Normalized v) :
    rate m n s u v ≤ 2 * s * (‖u n‖ + ‖v m‖) := by
  rw [rate, mul_assoc 2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Complex.im_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]
  refine (mul_le_of_le_one_right (norm_nonneg _) (unit_overlap hu hv)).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hs
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (unit_coordinate hv n))
    (mul_le_of_le_one_right (norm_nonneg _) (unit_coordinate hu m))

private theorem rate_sum_le {s : ℝ} (hs : 0 ≤ s)
    {v : Fin N → QState (Fin N)} (hv : ∀ m, Normalized (v m)) :
    (∑ m, ∑ n, rate m n s (v m) (v n)) ≤ 4 * N * Real.sqrt N * s := by
  have hl (m : Fin N) : ∑ n, ‖v m n‖ ≤ Real.sqrt N := by
    simpa using Optimality.sum_le_sqrt_mul_of_sum_sq (fun n => ‖v m n‖)
      (fun _ => norm_nonneg _) zero_le_one (by rw [one_pow]; exact hv m)
  have hsum : (∑ m, ∑ n, ‖v m n‖) ≤ N * Real.sqrt N :=
    (Finset.sum_le_sum (fun m _ => hl m)).trans_eq (by simp)
  refine (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ =>
    pair_rate_le m n hs (hv m) (hv n)).trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun m n => ‖v n m‖)]
  exact (mul_le_mul_of_nonneg_left (add_le_add hsum hsum) (by positivity : 0 ≤ 2*s)).trans_eq
    (by ring)

private theorem overlap_continuous (hψ : ∀ z, Evolves (fun r => hamiltonian z (σ r)) (ψ z) T)
    (m n : Fin N) : ContinuousOn (fun r => QInner (ψ m r) (ψ n r)) (Icc 0 T) := by
  simp only [QInner, inner_apply]
  refine continuousOn_finsetSum _ fun j _ => ?_
  have h₀ := continuousOn_pi.mp (hψ m).continuous j
  have h₁ := continuousOn_pi.mp (hψ n).continuous j
  fun_prop

private theorem separation_derivative (hT : 0 ≤ T)
    (hψ : ∀ m, Evolves (fun r => hamiltonian m (σ r)) (ψ m) T)
    (hinit : ∀ m, ψ m 0 = Uniform (Fin N)) :
    let F (u : ℝ) := separation (fun m => ψ m u)
    let D (u : ℝ) := ∑ m, ∑ n, rate m n (σ u) (ψ m u) (ψ n u)
    F 0 = 0 ∧ ContinuousOn F (Icc 0 T) ∧
      (∀ u ∈ Ioo 0 T, HasDerivAt F (D u) u) ∧
      (∀ u ∈ Icc 0 T, 0 ≤ σ u → D u ≤ 4 * N * Real.sqrt N * σ u) := by
  intro F D
  have hnorm (m : Fin N) {u : ℝ} (hu : u ∈ Icc 0 T) : Normalized (ψ m u) := by
    apply (hψ m).normalized (fun r _ => hermitian m (σ r)) _ hu
    rw [hinit]
    exact normalized_uniform (by simp; exact Nat.zero_lt_of_lt m.isLt)
  have hz : F 0 = 0 := by
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => ?_
    change 1 - ‖QInner (ψ m 0) (ψ n 0)‖^2 = 0
    rw [hinit n, ← hinit m,
      show QInner (ψ m 0) (ψ m 0) = 1 from inner_self_eq_one (hnorm m (left_mem_Icc.mpr hT))]
    simp
  have hfc : ContinuousOn F (Icc 0 T) := by
    refine continuousOn_finsetSum _ fun m _ => continuousOn_finsetSum _ fun n _ => ?_
    exact continuousOn_const.sub ((overlap_continuous hψ m n).norm.pow 2)
  have hd (u) (hu : u ∈ Ioo 0 T) : HasDerivAt F (D u) u := by
    exact HasDerivAt.fun_sum (u := Finset.univ) fun m _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun n _ => pair_rate m n hu hψ
  exact ⟨hz, hfc, hd, fun u hu hs =>
    rate_sum_le (v := fun m => ψ m u) hs (fun m => hnorm m hu)⟩

/-- Eq. (37) for all physical interval solutions with the source's
common initial state. Neither derivatives nor rate bounds outside
the interval are required. -/
theorem separation_action (hT : 0 ≤ T) (hc : ContinuousOn σ (Icc 0 T))
    (hσ : ∀ u ∈ Icc 0 T, 0 ≤ σ u)
    (hψ : ∀ m, Evolves (fun r => hamiltonian m (σ r)) (ψ m) T)
    (hinit : ∀ m, ψ m 0 = Uniform (Fin N)) :
    separation (fun m => ψ m T) ≤ 4 * N * Real.sqrt N * ∫ u in (0:ℝ)..T, σ u := by
  let D (u : ℝ) := ∑ m, ∑ n, rate m n (σ u) (ψ m u) (ψ n u)
  obtain ⟨hz, hfc, hd, hb⟩ := separation_derivative hT hψ hinit
  change separation (fun m => ψ m 0) = 0 at hz
  have hdc : ContinuousOn D (Icc 0 T) := by
    refine continuousOn_finsetSum _ fun m _ => continuousOn_finsetSum _ fun n _ => ?_
    have h₀ := (hψ m).continuous
    have h₁ := (hψ n).continuous
    have h₂ := overlap_continuous hψ m n
    unfold rate
    fun_prop
  have hi : IntervalIntegrable D volume 0 T := hdc.intervalIntegrable_of_Icc hT
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hfc hd hi
  rw [hz, sub_zero] at hftc
  rw [← hftc, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hT hi
    ((hc.const_mul _).intervalIntegrable_of_Icc hT) fun u hu =>
      hb u hu (hσ u hu)

/-- Time-only form of the separation estimate. The coefficient need
only lie in `[0,1]` during the experiment. An existing trajectory
suffices, without a continuity hypothesis on the clock. -/
theorem separation_time (hT : 0 ≤ T) (hσ : ∀ u ∈ Ioo 0 T, σ u ∈ Icc (0:ℝ) 1)
    (hψ : ∀ m, Evolves (fun r => hamiltonian m (σ r)) (ψ m) T)
    (hinit : ∀ m, ψ m 0 = Uniform (Fin N)) :
    separation (fun m => ψ m T) ≤ 4 * N * Real.sqrt N * T := by
  let F (u : ℝ) := separation (fun m => ψ m u)
  obtain ⟨hz, hfc, hd, hb⟩ := separation_derivative hT hψ hinit
  change separation (fun m => ψ m 0) = 0 at hz
  have h (u : ℝ) (hu : u ∈ interior (Icc 0 T)) :
      DifferentiableAt ℝ F u ∧ deriv F u ≤ 4 * N * Real.sqrt N := by
    rw [interior_Icc] at hu
    have h' := (hb u (Ioo_subset_Icc_self hu) (hσ u hu).1).trans
      (mul_le_of_le_one_right (by positivity) (hσ u hu).2)
    exact ⟨(hd u hu).differentiableAt, (hd u hu).deriv.le.trans h'⟩
  have he := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 T) hfc
    (fun u hu => (h u hu).1.differentiableWithinAt) (fun u hu => (h u hu).2)
    0 (left_mem_Icc.mpr hT) T (right_mem_Icc.mpr hT) hT
  rwa [hz, sub_zero, sub_zero] at he

end Qatlib.Papers.LocAdiabSrch01.MainResults.Search
