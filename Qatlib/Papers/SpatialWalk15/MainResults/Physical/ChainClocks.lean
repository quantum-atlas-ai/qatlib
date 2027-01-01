/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.IdealChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two printed clocks and a midpoint test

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

/-- The first peak time of the sender–receiver chain. -/
def transferTime (n : ℕ) := Real.pi*Real.sqrt ((n:ℝ)/2)

/-- The active coupling of the Bell chain in equation (7). -/
def bellRate (n : ℕ) := Real.sqrt 2*ρ n

/-- The exact phase crossing for the coupling 1/√n. -/
theorem transfer_clock (hn : 0 < n) : Real.sqrt 2*ρ n*transferTime n = Real.pi := by
  rw [transferTime,Real.sqrt_div (by positivity),ρ]
  field_simp

/-- The Bell transfer has its first peak at π√n/2. -/
theorem bell_clock (hn : 0 < n) : Real.sqrt 2*bellRate n*searchTime n = Real.pi := by
  rw [bellRate,← mul_assoc,← sq,Real.sq_sqrt (by norm_num),mul_assoc,
    searchTime,rho_clock hn]
  ring

/-- Coupling of the second ideal chain in radical form. -/
theorem bell_rate (n : ℕ) : bellRate n = Real.sqrt (2/(n:ℝ)) := by
  rw [Real.sqrt_div (by norm_num),bellRate,ρ,div_eq_mul_inv]

/-- Convert the half-angle in the exact amplitude to the original clock. -/
theorem chain_angle (n : ℕ) (t : ℝ) :
    Real.sqrt 2*ρ n*t/2 = t/Real.sqrt (2*(n:ℝ)) := by
  rw [Real.sqrt_mul (by positivity),ρ,div_eq_mul_inv t,mul_inv]
  have he := Real.sqrt_div_self (x := 2)
  rw [← he]
  ring

/-- The exact probability for matrix (6), at all nonnegative times. -/
theorem equation_six (n : ℕ) (ht : 0 ≤ t) :
    ‖⟪ket 2,walk (chain (ρ n)) t (ket 0)⟫_ℂ‖^2 =
      Real.sin (t/Real.sqrt (2*n))^4 := by
  rw [chain_probability _ ht,chain_angle]

/-- The probability is one quarter while the printed square is one
half at half the first peak, for every positive order. -/
theorem midpoint (hn : 0 < n) :
    ‖⟪ket 2,walk (chain (ρ n)) (transferTime n/2) (ket 0)⟫_ℂ‖^2 = 1/4 ∧
    Real.sin (transferTime n/2/Real.sqrt (2*n))^2 = 1/2 := by
  have ht : 0 ≤ transferTime n/2 := by unfold transferTime; positivity
  have he : transferTime n/2/Real.sqrt (2*n) = Real.pi/4 := by
    rw [← chain_angle]
    linarith [transfer_clock hn]
  rw [equation_six _ ht,he,Real.sin_pi_div_four]
  have hs : (Real.sqrt 2/2)^2 = 1/2 := by
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  exact ⟨by rw [show 4 = 2*2 by decide,pow_mul,hs]; norm_num,hs⟩

/-- Exact endpoint transfer in equation (6), with its common phase. -/
theorem six_transfer (hn : 0 < n) :
    walk (chain (ρ n)) (transferTime n) (ket 0) = -phase (-1) (transferTime n) • ket 2 :=
  chain_peak (by unfold transferTime; positivity) (transfer_clock hn)

/-- Exact endpoint transfer in equation (7), with its common phase. -/
theorem seven_transfer (hn : 0 < n) :
    walk (chain (bellRate n)) (searchTime n) (ket 0) = -phase (-1) (searchTime n) • ket 2 :=
  chain_peak (by unfold searchTime; positivity) (bell_clock hn)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
