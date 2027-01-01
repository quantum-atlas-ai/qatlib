/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CenterError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Error scales for communication on the graph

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
variable {n k r m : ℕ} {f g : ℕ → unitInterval} {p : unitInterval} {a b c d x t ε : ℝ}

/-- Baseline controlling the diagonal and off-diagonal errors together. -/
def sizeError (n : ℕ) (p : unitInterval) := spread n p + ρ n

/-- A common operator error sufficient for both communication schemes. -/
def allowance (n : ℕ) (p : unitInterval) := 10*sizeError n p

/-- The diagonal correction 1/n is bounded by the single-site amplitude. -/
theorem radius_le (hn : 0 < n) (p : unitInterval) : radius n p ≤ sizeError n p := by
  rw [radius,sizeError,← rho_sq]
  rw [sq]
  exact add_le_add_right (mul_le_of_le_one_right (rho_pos hn).le (rho_le hn)) _

/-- The site amplitude is included in the common upper bound. -/
theorem rho_le_size (n : ℕ) (p : unitInterval) : ρ n ≤ sizeError n p :=
  le_add_of_nonneg_left (spread_nonneg n p)

/-- Positivity for nonempty graphs. -/
theorem size_pos (hn : 0 < n) (p : unitInterval) : 0 < sizeError n p :=
  (rho_pos hn).trans_le (rho_le_size n p)

/-- The error scale goes to zero even at the lower edge of the range. -/
theorem HighDegree.size_limit (h : HighDegree f) :
    Tendsto (fun n => sizeError n (f n)) atTop (𝓝 0) := by
  unfold sizeError
  simpa using h.vanish.add rho_limit

/-- Exact conversion of the integrated quadratic error. -/
theorem integrated_eq (hn : 0 < n) (p : unitInterval) :
    Real.sqrt n * allowance n p ^ 2 =
      100*(Real.sqrt n*spread n p^2+2*spread n p+ρ n) := by
  have he : Real.sqrt n * ρ n = 1 := mul_inv_cancel₀ (by positivity)
  unfold allowance sizeError
  linarith [congrArg (fun x => spread n p*x) he,congrArg (fun x => ρ n*x) he]

/-- Error on a window of size T√n, including the preparation cost. -/
def communicationError (n : ℕ) (p : unitInterval) (T : ℝ) :=
  10*allowance n p + 30*T*(Real.sqrt n*allowance n p^2)

/-- Each fixed square-root time window admits a vanishing common bound. -/
theorem DenseRange.communication (h : DenseRange f) (T : ℝ) :
    Tendsto (fun n => communicationError n (f n) T) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => Real.sqrt n*allowance n (f n)^2) atTop (𝓝 0) := by
    have ht := ((h.second.add (h.high.vanish.const_mul 2)).add rho_limit).const_mul 100
    simp only [mul_zero,add_zero] at ht
    exact ht.congr' ((eventually_gt_atTop 0).mono fun n hn => (integrated_eq hn (f n)).symm)
  unfold communicationError allowance
  simpa only [allowance,mul_zero,add_zero] using
    ((h.high.size_limit.const_mul 10).const_mul 10).add (he.const_mul (30*T))

/-- The uniform window bound controls both probabilities and vector errors. -/
theorem communication_window (hn : 0 < n) (p : unitInterval) (ht : 0 ≤ t)
    (hu : t ≤ a*Real.sqrt n) :
    10*allowance n p + 30*t*allowance n p^2 ≤ communicationError n p a ∧
    4*allowance n p + 15*t*allowance n p^2 ≤ communicationError n p a := by
  have he := mul_le_mul_of_nonneg_right hu (sq_nonneg (allowance n p))
  have hh : 0 < allowance n p := by have := size_pos hn p; unfold allowance; positivity
  unfold communicationError
  constructor <;> linarith [mul_nonneg ht (sq_nonneg (allowance n p))]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
