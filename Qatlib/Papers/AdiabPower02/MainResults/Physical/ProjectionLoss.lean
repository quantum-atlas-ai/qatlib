/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.FrameNorms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The projection correction for a single marked corner

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.UnstrRandom10.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.AdiabaticFail05.MainResults
open Set Filter
variable {n : ℕ} {s t d a b ε M : ℝ} {f : Reg n → ℝ}
open Crossing
variable {V : Type} [Fintype V] [DecidableEq V] {A B : Matrix V V ℝ}


namespace Erasure

/-- Squared coupling plus the squared diagonal shift equals the unprojected mass. -/
theorem projection (f : Reg n → ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    variance f s + (corner f s - n * lam0 s)^2 = s^2 * mass f s :=
  (pythagoras (field f s) (trial_unit n hs) (n * lam0 s)).trans (mass_eq f hs)

/-- At the marked corner the diagonal shift contains the full probability, not
just the amplitude. -/
theorem marked_shift (n : ℕ) (hs : s ∈ Icc (0:ℝ) 1) :
    corner (perturbedPot (n := n)) s - n * lam0 s =
      -(s * (n+1:ℝ) * (amp1 s ^ n)^2) := by
  have he : trialVector n s (allOnes n) = amp1 s ^ n := by
    apply Complex.ofReal_injective
    rw [coordinate, (Hamming.corner n hs).1, Complex.ofReal_pow]
  have h : corner (perturbedPot (n := n)) s - n * lam0 s =
      trialVector n s ⬝ᵥ (field perturbedPot s *ᵥ trialVector n s -
        (n * lam0 s) • trialVector n s) := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,trial_unit n hs,mul_one]
    rfl
  rw [h,dotProduct,Finset.sum_eq_single (allOnes n)]
  · rw [residual _ hs, difference,ite_eq_left rfl,he]
    ring
  · intro i _ hi
    rw [residual _ hs]
    simp [difference, hi]
  · simp

/-- The missing factor in the squared error is exactly one minus the overlap mass. -/
theorem marked_variance (n : ℕ) (hs : s ∈ Icc (0:ℝ) 1) :
    variance (perturbedPot (n := n)) s =
      (s * (n+1:ℝ) * amp1 s ^ n)^2 * (1 - (amp1 s ^ n)^2) := by
  have e := projection (perturbedPot (n := n)) hs
  rw [marked_shift n hs,← Real.sq_sqrt (mass_nonneg _ _),corner_mass n hs] at e
  linarith only [e]

open scoped Matrix.Norms.L2Operator in
/-- Exact norm of the difference of the two physical matrices in the tensor frame. -/
theorem marked_norm (n : ℕ) (hs : s ∈ Icc (0:ℝ) 1) :
    let f := perturbedPot (n := n)
    ‖matrixA f s - matrixB f s‖ =
      s * (n+1:ℝ) * amp1 s ^ n * Real.sqrt (1 - (amp1 s ^ n)^2) := by
  have ha := amp1_nonneg hs.2
  have hp := hs.1
  dsimp only
  rw [← Real.sqrt_sq (norm_nonneg _),operator _ hs,marked_variance _ hs,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

open scoped Matrix.Norms.Frobenius in
/-- Every interior parameter strictly refutes the displayed second equality
for the Frobenius norm, with its factor two retained after squaring. -/
theorem printed_strict (n : ℕ) (hs : s ∈ Ioo (0:ℝ) 1) :
    let f := perturbedPot (n := n)
    ‖matrixA f s - matrixB f s‖ ^ 2 < 2 * (s * (n+1:ℝ) * amp1 s ^ n)^2 := by
  have hc := Ioo_subset_Icc_self hs
  have ha : 0 < amp1 s :=
    div_pos (sub_pos.mpr hs.2) (Real.sqrt_pos.mpr (v0NormSq_pos s))
  have hp := hs.1
  dsimp only
  rw [frobenius _ hc, marked_variance _ hc]
  exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right (by positivity)
    (sub_lt_self _ (by positivity))) (by norm_num)

end Erasure

end Qatlib.Papers.AdiabPower02.MainResults.Physical
