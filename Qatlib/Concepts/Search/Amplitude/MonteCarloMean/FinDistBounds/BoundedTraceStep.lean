/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.TraceExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Trace exponential of a bounded matrix increment

A centered Hermitian increment in a fixed operator-norm ball satisfies a
Gaussian moment bound for every real exponential parameter. The trace
estimate is conditional on an arbitrary current value. It thus applies
again at every history of a finite process.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

namespace Qatlib.Concepts.MonteCarloMean.FinDistBounds

open Matrix
open Qatlib.Concepts.MatrixWeights.WeightsCore
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

private theorem exp_chord {x R : ℝ} (hR : 0 < R) (hx : |x| ≤ R) (θ : ℝ) :
    Real.exp (θ*x) ≤ Real.cosh (θ*R) + Real.sinh (θ*R)/R * x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  let a := (R+x)/(2*R)
  let b := (R-x)/(2*R)
  have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have hab : a+b = 1 := by
    dsimp [a,b]
    field_simp
    ring
  have eq : a * (θ*R) + b * (-(θ*R)) = θ*x := by
    dsimp [a,b]
    field_simp
    ring
  have h := convexOn_exp.2 (Set.mem_univ (θ*R)) (Set.mem_univ (-(θ*R))) ha hb hab
  simp only [smul_eq_mul,eq] at h
  apply h.trans_eq
  rw [Real.cosh_eq,Real.sinh_eq]
  dsimp [a,b]
  field_simp
  ring

private theorem exp_chord_matrix {d : ℕ} (hd : 0 < d) (Y : Operator d)
    (hY : Y.IsHermitian) {R : ℝ} (hR : 0 < R) (hb : ‖Y‖ ≤ R) (θ : ℝ) :
    NormedSpace.exp (θ • Y) ≤ Real.cosh (θ*R) • (1 : Operator d) +
      (Real.sinh (θ*R)/R) • Y := by
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let H : HermitianMat (Fin d) ℂ := ⟨Y,hY⟩
  have hcf : H.cfc (fun y => Real.exp (θ*y)) ≤
      H.cfc (fun y => Real.cosh (θ*R) + Real.sinh (θ*R)/R * y) := by
    rw [← sub_nonneg,← HermitianMat.cfc_sub_apply,HermitianMat.cfc_nonneg_iff]
    intro i
    have he : |H.H.eigenvalues i| ≤ ‖Y‖ := by
      simpa only [Real.norm_eq_abs] using!
        spectrum.norm_le_norm_of_mem (hY.eigenvalues_mem_spectrum_real i)
    exact sub_nonneg.mpr (exp_chord hR (he.trans hb) θ)
  rw [HermitianMat.cfc_comp_apply (g := Real.exp), HermitianMat.cfc_const_mul_id,
    HermitianMat.cfc_add_apply,HermitianMat.cfc_const,HermitianMat.cfc_const_mul_id] at hcf
  have hm := mmw_hermitian_exp_mat (θ • H)
  apply Matrix.le_iff.mpr
  have hh := HermitianMat.le_iff.mp hcf
  rw [HermitianMat.exp] at hm
  simpa only [HermitianMat.mat_sub,HermitianMat.mat_smul,HermitianMat.mat_one,
    HermitianMat.mat_add,hm] using! hh

/-- Under any finite law, a centered Hermitian increment bounded by a positive
radius has a Gaussian matrix moment bound with that radius. -/
theorem bounded_matrix_mgf_le {d : ℕ} (hd : 0 < d) {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (X : Ω → Operator d) (hX : ∀ o, (X o).IsHermitian)
    {R : ℝ} (hR : 0 < R) (hb : ∀ o, ‖X o‖ ≤ R) (hm : ∑ o, p.prob o • X o = 0) (θ : ℝ) :
    oneDrawMatrixMgf p X θ ≤ Real.exp ((θ*R)^2/2) • (1 : Operator d) := by
  have pull (c : ℝ) : ∑ o, p.prob o • (c • X o) = c • ∑ o, p.prob o • X o := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun o _ => by rw [smul_comm]
  calc
    _ ≤ ∑ o, p.prob o • (Real.cosh (θ*R) • (1 : Operator d) +
        (Real.sinh (θ*R)/R) • X o) := Finset.sum_le_sum fun o _ =>
      smul_le_smul_of_nonneg_left (exp_chord_matrix hd _ (hX o) hR (hb o) θ) (p.nonneg o)
    _ = Real.cosh (θ*R) • (1 : Operator d) := by
      simp only [smul_add,Finset.sum_add_distrib,pull,hm,smul_zero,add_zero]
      rw [← Finset.sum_smul,p.sum_one,one_smul]
    _ ≤ _ := smul_le_smul_of_nonneg_right (Real.cosh_le_exp_half_sq _) zero_le_one

/-- One step of a finite trace exponential bound, also valid when the law
and the family of increments have been selected using the past. -/
theorem bounded_trace_step {d : ℕ} (hd : 0 < d) {Ω : Type} [Fintype Ω]
    (p : FinDist Ω) (X : Ω → Operator d) (hX : ∀ o, (X o).IsHermitian)
    {R : ℝ} (hR : 0 < R) (hb : ∀ o, ‖X o‖ ≤ R) (hm : ∑ o, p.prob o • X o = 0)
    (θ : ℝ) (A : Operator d) (hA : A.IsHermitian) :
    (∑ o, p.prob o * traceExp (A + θ • X o)) ≤
      Real.exp ((θ*R)^2/2) * traceExp A :=
  one_draw_trace_step hd p X hX θ _ (bounded_matrix_mgf_le hd p X hX hR hb hm θ) A hA

end Qatlib.Concepts.MonteCarloMean.FinDistBounds
