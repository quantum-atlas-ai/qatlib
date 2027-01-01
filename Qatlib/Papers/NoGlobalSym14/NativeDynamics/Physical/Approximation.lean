/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Graph
public import Qatlib.Papers.NoGlobalSym14.ScalarModels.Perturbation
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Exchange
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-frequency evolution for any time in the search interval

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t E : ℝ}

open ScalarModels

/-- Coefficient of the prepared state after removing the common energy. -/
def stay (δ t : ℝ) := (phase (-δ) t + phase δ t) / 2

/-- Coefficient of its exchange partner in the same phase convention. -/
def move (δ t : ℝ) := (phase (-δ) t - phase δ t) / 2

/-- The coefficient of the initial direction has norm at most one. -/
theorem stay_bound (δ t : ℝ) : ‖stay δ t‖ ≤ 1 := by
  rw [stay,norm_div,Complex.norm_ofNat]
  have h := norm_add_le (phase (-δ) t) (phase δ t)
  rw [phase_norm,phase_norm] at h
  linarith

/-- The actual coefficient is exactly the ideal two-level amplitude
in the convention used for the Laplacian walk. -/
theorem move_eq (δ t : ℝ) : move δ t = twoLevelAmplitude 1 δ (-δ) t := by
  rw [move,phase,phase,twoLevelAmplitude]
  push_cast
  rw [show -Complex.I*(t:ℂ)* -δ = -(-(δ:ℂ)*t)*Complex.I by ring,
    show -Complex.I*(t:ℂ)*δ = -((δ:ℂ)*t)*Complex.I by ring]
  ring

/-- Oscillation law with the true order n. -/
theorem move_weight (n : ℕ) (t : ℝ) :
    ‖move (ρ n) t‖^2 = Real.sin (t / Real.sqrt n)^2 := by
  rw [move_eq,twoLevelAmplitude_normSq,one_pow,one_mul]
  congr 2
  unfold ρ
  ring

/-- An evolution whose generator exchanges two vectors up to the two
displayed residuals tracks their two-frequency approximation. Neither
normalization of the second vector nor exact invariance is required. -/
theorem oscillation {H : Matrix V V ℂ} {u v : EuclideanSpace ℂ V}
    {δ a b : ℝ} (hh : H.IsHermitian) (ht : 0 ≤ t)
    (h₀ : ‖op H u + (δ:ℂ) • v‖ ≤ a)
    (h₁ : ‖op H v + (δ:ℂ) • u‖ ≤ b) :
    ‖walk H t u - (stay δ t • u + move δ t • v)‖ ≤ t*(a+b) := by
  have hplus : ‖op H (u+v) - ((-δ:ℝ):ℂ) • (u+v)‖ ≤ a+b := by
    have he : op H (u+v) - ((-δ:ℝ):ℂ) • (u+v) =
        op H u + (δ:ℂ) • v + (op H v + (δ:ℂ) • u) := by
      rw [map_add,Complex.ofReal_neg]
      module
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add h₀ h₁)
  have hminus : ‖op H (u-v) - (δ:ℂ) • (u-v)‖ ≤ a+b := by
    have he : op H (u-v) - (δ:ℂ) • (u-v) =
        op H u + (δ:ℂ) • v - (op H v + (δ:ℂ) • u) := by
      rw [map_sub]
      module
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add h₀ h₁)
  have h := (norm_add_le _ _).trans (add_le_add
    (approximate hh ht hplus) (approximate hh ht hminus))
  have he : walk H t (u+v) - phase (-δ) t • (u+v) +
      (walk H t (u-v) - phase δ t • (u-v)) =
      (2:ℂ) • (walk H t u - (stay δ t • u + move δ t • v)) := by
    rw [map_add,map_sub,stay,move]
    module
  rw [he,norm_smul,Complex.norm_ofNat] at h
  linarith only [h]

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
