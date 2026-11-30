/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Local modes for a finite-pole memory kernel

[LiWang2023], [arXiv:2111.03240v2](https://arxiv.org/pdf/2111.03240v2).
Equation (5) specifies the bath correlation, and Equation (110) gives the scalar
convolution identity behind the auxiliary dynamics. The repeated-step bound
uses explicit local error and stability hypotheses.
-/

@[expose] public section

namespace Qatlib.Papers.NonMarkov23

open scoped BigOperators Interval
open MeasureTheory

/-- One mode of the bath correlation in equation (5). -/
structure BathPole (M : ℕ) where
  /-- Real weight before squaring. -/
  weight : ℝ
  /-- Coordinates of the coupling vector. -/
  coupling : Fin M → ℂ
  /-- The complex pole. -/
  location : ℂ

/-- The input correlation entry as the sum of weighted rank-one exponential terms. -/
noncomputable def bathCorrelation {K M : ℕ} (poles : Fin K → BathPole M)
    (t : ℝ) (α β : Fin M) : ℂ :=
  ∑ k, ((poles k).weight : ℂ) ^ 2 * (poles k).coupling α *
    star ((poles k).coupling β) * Complex.exp (-Complex.I * star (poles k).location * t)

/-- Each pole uses M coupling entries, one pole entry, and one weight entry. -/
theorem card_pole_parameters (K M : ℕ) : Fintype.card (Fin K × (Fin M ⊕ Bool)) = K * (M + 2) := by
  simp

/-- The integrating-factor form of a scalar exponential memory mode. -/
noncomputable def memoryMode (a : ℂ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-a * t) * ∫ u in 0..t, Complex.exp (a * u) * g u

/-- The integrating-factor form equals the convolution from equation (110). -/
theorem memoryMode_eq_convolution (a : ℂ) (g : ℝ → ℂ) (t : ℝ) :
    memoryMode a g t = ∫ u in 0..t, Complex.exp (-a * ((t : ℂ) - u)) * g u := by
  rw [memoryMode, ← intervalIntegral.integral_const_mul]
  congr 1
  ext u
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- The memory mode starts at zero. -/
theorem memoryMode_zero (a : ℂ) (g : ℝ → ℂ) : memoryMode a g 0 = 0 := by
  simp [memoryMode]

/-- The memory mode obeys the local inhomogeneous equation in (110). -/
theorem hasDerivAt_memoryMode (a : ℂ) {g : ℝ → ℂ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (memoryMode a g) (-a * memoryMode a g t + g t) t := by
  have hf : Continuous (fun u : ℝ => Complex.exp (a * (u : ℂ)) * g u) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hg
  have hi := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := t)
    (hf.intervalIntegrable 0 t) hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hlin : HasDerivAt (fun z : ℂ => -a * z) (-a) (t : ℂ) := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (t : ℂ)).const_mul (-a))
  have he : HasDerivAt (fun u : ℝ => Complex.exp (-a * (u : ℂ)))
      (Complex.exp (-a * (t : ℂ)) * (-a)) t :=
    ((Complex.hasDerivAt_exp (-a * (t : ℂ))).comp (t : ℂ) hlin).comp_ofReal
  have hcancel : Complex.exp (-a * (t : ℂ)) * Complex.exp (a * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add, show -a * (t : ℂ) + a * (t : ℂ) = 0 by ring, Complex.exp_zero]
  convert he.fun_mul hi using 1
  · rfl
  · unfold memoryMode
    rw [← mul_assoc (Complex.exp (-a * (t : ℂ))) (Complex.exp (a * (t : ℂ))), hcancel, one_mul]
    ring

/-- For nonexpansive approximate steps, uniform one-step errors accumulate additively. -/
theorem iterate_error_le {X : Type*} [PseudoMetricSpace X] (approx exactStep : X → X)
    (η : ℝ) (hstable : ∀ x y, dist (approx x) (approx y) ≤ dist x y)
    (hlocal : ∀ x, dist (approx x) (exactStep x) ≤ η) (x : X) (r : ℕ) :
    dist (approx^[r] x) (exactStep^[r] x) ≤ (r : ℝ) * η := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.cast_succ]
    calc
      _ ≤ dist (approx (approx^[r] x)) (approx (exactStep^[r] x)) +
          dist (approx (exactStep^[r] x)) (exactStep (exactStep^[r] x)) :=
        dist_triangle _ _ _
      _ ≤ (r : ℝ) * η + η :=
        add_le_add ((hstable _ _).trans ih) (hlocal _)
      _ = _ := by ring

/-- A local bound of 5 times (δ Λ) squared gives the stated inverse-step-count bound
under the nonexpansive-step hypothesis and uniform step size t/r. -/
theorem uniform_step_error_le {X : Type*} [PseudoMetricSpace X] (approx exactStep : X → X)
    (t Λ : ℝ) (r : ℕ) (hr : 0 < r)
    (hstable : ∀ x y, dist (approx x) (approx y) ≤ dist x y)
    (hlocal : ∀ x, dist (approx x) (exactStep x) ≤ 5 * (t / (r : ℝ) * Λ) ^ 2) (x : X) :
    dist (approx^[r] x) (exactStep^[r] x) ≤ 5 * (t * Λ) ^ 2 / (r : ℝ) := by
  have hne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  calc
    _ ≤ (r : ℝ) * (5 * (t / (r : ℝ) * Λ) ^ 2) :=
      iterate_error_le approx exactStep _ hstable hlocal x r
    _ = _ := by field_simp

end Qatlib.Papers.NonMarkov23
