/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.TargetReadout
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.ScalarPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An explicit uniform tracking estimate and terminal success for the graph path

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


namespace Runtime

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
open scoped Matrix.Norms.L2Operator
variable {T ε g M : ℝ}

variable [Nontrivial V]

/-- Uniform projection error in the complex state driven by the actual graph Hamiltonian. -/
theorem tracking (hg : 0 < g) (h : ∀ s ∈ Icc (0:ℝ) 1, g ≤ pathGap G W s)
    (hT : 0 < T) (ht : Data.cost g ‖velocity G W‖ ≤ ε*T)
    (hs : s ∈ Icc (0:ℝ) 1) :
    let u := evolution G W id T s
    ‖(linear G W hg h).P s u-u‖ ≤ ε := by
  let D := linear G W hg h
  have he : D.H = operator G W ∘ id := funext (linear_eq hg h)
  have hb := D.duration hs hT ht (starts hg h) (uniform_norm V)
  rw [he] at hb
  exact hb

/-- The conditional probability guarantee depends on an explicit gap and derivative
budget only. Adding the constant cost back does not change the readout. -/
theorem linear_success (hg : 0 < g) (h : ∀ s ∈ Icc (0:ℝ) 1, g ≤ pathGap G W s)
    (hd : 0 < d) (hx : AtLeast W x d) (hT : 0 < T)
    (ht : Data.cost g ‖velocity G (relative W x)‖ ≤ ε*T) :
    1-ε^2 ≤ success G W id T x := by
  have h' (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : g ≤ pathGap G (relative W x) s :=
    (h s hs).trans_eq (translated_gap G W x s).symm
  rw [success_eq G W x continuous_id,success]
  exact probability (unit G _ continuous_id T 1) (ends hg hd hx h' _)
    (tracking hg h' hT ht (right_mem_Icc.mpr zero_le_one))

/-- The numerator used in the cited linear adiabatic estimate, with the constants
of the available uniform affine theorem. -/
theorem cubic_cost (hg : 0 < g) (hg' : g ≤ 1) (ha : 0 ≤ a) (hm : 1 ≤ M)
    (ham : a ≤ M) :
    Data.cost g a ≤ 52*(g⁻¹)^3*M^2 := by
  have hi : 1 ≤ g⁻¹ := one_le_inv₀ hg |>.mpr hg'
  have hh : (g⁻¹)^2*a ≤ (g⁻¹)^3*M^2 := by
    have hj : a ≤ M^2 := ham.trans (by nlinarith)
    have hk : (g⁻¹)^2 ≤ (g⁻¹)^3 := by
      rw [pow_succ _ 2]
      exact le_mul_of_one_le_right (sq_nonneg _) hi
    exact mul_le_mul hk hj ha (by positivity)
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha ham 2)
    (by positivity : 0 ≤ (g⁻¹)^3)
  unfold Data.cost
  linarith

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
