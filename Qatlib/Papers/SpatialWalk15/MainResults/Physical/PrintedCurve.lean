/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ResonanceWindow
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two independent checks of the printed probability formula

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

/-- Right-hand side of equation 57 for an explicit size parameter N. -/
def printedCurve (n N : ℕ) (δ t : ℝ) :=
  contrast N δ * Real.sin (frequency n δ * t/2)^2

/-- The resonant half-gap is exactly the single-vertex amplitude. -/
theorem resonant_frequency (hn : 0 < n) : frequency n 0 = ρ n := by
  apply (sq_eq_sq₀ (frequency_pos hn _).le (rho_pos hn).le).mp
  rw [frequency_sq]
  ring

/-- At resonance the two displayed predictions differ by a constant
for all n and any interpretation of N. -/
theorem equation_57 (hn : 0 < n) (N : ℕ) :
    ‖⟪ket 0,walk (reduced n 0) (searchTime n) (ket 1)⟫_ℂ‖^2 = 1 ∧
    printedCurve n N 0 (searchTime n) = 1/2 := by
  have he : ρ n * searchTime n = Real.pi/2 := rho_clock hn
  rw [reduced_probability hn,printedCurve,resonant_frequency hn,he,Real.sin_pi_div_two,
    show Real.pi/2/2 = Real.pi/4 by ring,Real.sin_pi_div_four]
  have hs : (Real.sqrt 2/2)^2 = 1/2 := by
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hs]
  norm_num [contrast]

/-- The input at one resonant bandwidth has peak weight four fifths. -/
theorem bandwidth_peak (hn : 0 < n) :
    ‖⟪ket 0,walk (reduced n (ρ n)) (reducedTime n (ρ n)) (ket 1)⟫_ℂ‖^2 = 4/5 := by
  rw [reduced_peak hn,contrast,rho_square hn]
  norm_num

/-- If N is the number of possible edges, the prefactor at the same
detuning is 8/(n+7). -/
theorem edge_contrast (hn : 0 < n) :
    contrast (n.choose 2) (ρ n) = 8/((n:ℝ)+7) := by
  have he : 1+((n.choose 2):ℝ)*ρ n^2/4 = ((n:ℝ)+7)/8 := by
    rw [Nat.cast_choose_two,rho_sq]
    field_simp
    ring
  rw [contrast,he,one_div,inv_div]

/-- Even with an arbitrary time prescription this interpretation of
the prefactor predicts vanishing success at one bandwidth. -/
theorem edge_count_limit (times : ℕ → ℝ) :
    Tendsto (fun n => printedCurve n (n.choose 2) (ρ n) (times n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+7) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ (ht.const_div_atTop 8)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [printedCurve,edge_contrast hn]
    positivity
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [printedCurve,edge_contrast hn]
  apply mul_le_of_le_one_right (by positivity)
  exact Real.sin_sq_le_one _

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
