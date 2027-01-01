/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BinomialMoments
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The spin-coherent vectors in the symmetric sector

We retain the signs of the half-angle amplitudes in the symmetric
basis of weights from zero to n. The squared components are exactly
the binomial masses of the previous calculation.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Coherent

open Finset Matrix Real
variable {ι : Type} [Fintype ι]

/-- Real quadratic form of a physical reduced Hamiltonian. -/
def mean (u : ι → ℝ) (A : Matrix ι ι ℝ) := ∑ i, u i * (A *ᵥ u) i

/-- Linearity in the Hamiltonian. -/
theorem mean_add (u : ι → ℝ) (A B : Matrix ι ι ℝ) :
    mean u (A+B) = mean u A + mean u B := by
  simp [mean,add_mulVec,mul_add,sum_add_distrib]

/-- Scaling the Hamiltonian multiplies the quadratic form. -/
theorem mean_smul (u : ι → ℝ) (A : Matrix ι ι ℝ) (c : ℝ) :
    mean u (c • A) = c * mean u A := by
  rw [mean,mean,smul_mulVec,mul_sum]
  exact sum_congr rfl fun i _ => by simp [mul_left_comm]

/-- A diagonal measurement uses the squared amplitudes. -/
theorem mean_diag [DecidableEq ι] (u f : ι → ℝ) :
    mean u (diagonal f) = ∑ i, (u i)^2 * f i := by
  unfold mean
  exact sum_congr rfl fun i _ => by simp [mulVec,dotProduct,diagonal_apply]; ring

/-- Polarization parameter for a single site. -/
def prob (θ : ℝ) := sin (θ/2)^2

/-- Polarization as used in Eq. (23). -/
theorem prob_cos (θ : ℝ) : prob θ = 1/2 * (1-cos θ) := by
  have ht := cos_two_mul' (θ/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at ht
  unfold prob
  linarith [sin_sq_add_cos_sq (θ/2)]

/-- The complementary probability in half-angle form. -/
theorem comp_prob (θ : ℝ) : 1-prob θ = cos (θ/2)^2 := by
  unfold prob
  linarith [sin_sq_add_cos_sq (θ/2)]

/-- Symmetric amplitude at a given Hamming layer. -/
def amplitude (n : ℕ) (θ : ℝ) (w : ℕ) :=
  √(Nat.choose n w : ℝ) * sin (θ/2)^w * cos (θ/2)^(n-w)

/-- The real coherent state in the reduced weight basis. -/
def state (n : ℕ) (θ : ℝ) : Fin (n+1) → ℝ := fun i => amplitude n θ i.val

/-- Squaring the coherent amplitude gives the exact binomial mass. -/
theorem amplitude_sq (n : ℕ) (θ : ℝ) (w : ℕ) :
    amplitude n θ w ^ 2 = mass n (prob θ) w := by
  rw [amplitude,mul_pow,mul_pow,sq_sqrt (by positivity),mass,comp_prob,prob]
  ring

/-- The state has unit norm for every real angle. -/
theorem normalized (n : ℕ) (θ : ℝ) : ∑ i, state n θ i ^ 2 = 1 := by
  simp only [state,amplitude_sq]
  rw [Fin.sum_univ_eq_sum_range (mass n (prob θ)),total]

/-- Expectation of a diagonal site-weight function. -/
theorem layer_average (n : ℕ) (θ : ℝ) (f : ℕ → ℝ) :
    mean (state n θ) (diagonal (fun i => f i.val)) =
      ∑ w ∈ range (n+1), mass n (prob θ) w * f w := by
  rw [mean_diag]
  simp only [state,amplitude_sq]
  exact Fin.sum_univ_eq_sum_range (fun w => mass n (prob θ) w * f w) (n+1)

/-- The exact weight mean on the given physical state. -/
theorem weight_mean (n : ℕ) (θ : ℝ) :
    ∑ i, (state n θ i)^2 * i.val = (n:ℝ) * prob θ := by
  simp only [state,amplitude_sq]
  exact (Fin.sum_univ_eq_sum_range (fun w => mass n (prob θ) w * w) (n+1)).trans (first _ _)

/-- The expectation of Eq. (16), including every lower-order term. -/
theorem problem_mean (n q : ℕ) (θ : ℝ) :
    mean (state n θ) (symHP q n) =
      (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)/8 * gSym q (prob θ) :=
  (layer_average n θ (cost13 q n)).trans (cost_average _ _ _)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Coherent
