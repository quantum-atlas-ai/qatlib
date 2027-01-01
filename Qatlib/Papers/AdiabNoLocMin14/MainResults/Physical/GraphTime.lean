/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.LinearData
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.UniformKet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact continuous-time dynamics on the complex vertex Hilbert space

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

/-- Composition of (5) with the prescribed scalar schedule. -/
def evolution (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ)
    (F : ℝ → ℝ) (T : ℝ) :=
  Evolution.state (operator G W ∘ F) T (uniform V)

/-- The elapsed-time wave function, without a change of energy units. -/
def physical (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ)
    (F : ℝ → ℝ) (T t : ℝ) :=
  evolution G W F T (t/T)

/-- Born probability of measuring the designated vertex at the specified final time. -/
def success (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ)
    (F : ℝ → ℝ) (T : ℝ) (x : V) :=
  ‖evolution G W F T 1 x‖^2

variable {F : ℝ → ℝ}

/-- The initial condition, valid at every duration. -/
theorem initial (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ)
    (h : Continuous F) (T : ℝ) : evolution G W F T 0 = uniform V :=
  Evolution.state_initial ((regular G W).comp h) _ _

/-- Schrödinger's equation with respect to normalized time. -/
theorem derivative (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ)
    (h : Continuous F) (T s : ℝ) :
    HasDerivAt (evolution G W F T)
      ((-Complex.I * (T:ℂ)) • operator G W (F s) (evolution G W F T s)) s :=
  Evolution.state_derivative ((regular G W).comp h) _ _ _

/-- Normalization at every intermediate time. -/
theorem unit [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ)
    (h : Continuous F) (T s : ℝ) : ‖evolution G W F T s‖ = 1 :=
  (Evolution.state_norm ((regular G W).comp h) (fun t => self G W (F t)) _ _ _).trans
    (uniform_norm V)

/-- The physical initial-value problem and the final readout both use the unshifted
Hamiltonian. This applies to the linear and the smooth schedules. -/
theorem execution [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ)
    (h : Continuous F) (hT : 0 < T) :
    physical G W F T 0 = uniform V ∧
    (∀ t, HasDerivAt (physical G W F T)
      ((-Complex.I) • operator G W (F (t/T)) (physical G W F T t)) t) ∧
    (∀ t, ‖physical G W F T t‖ = 1) ∧
    (∀ i, success G W F T i = ‖physical G W F T T i‖^2) := by
  refine ⟨?_,fun t => ?_,fun t => unit G W h _ _,fun i => ?_⟩
  · rw [physical,zero_div,initial G W h]
  · have hd := (derivative G W h T (t/T)).scomp t ((hasDerivAt_id' t).div_const T)
    have hh : ((1/T:ℝ):ℂ)*(-Complex.I*(T:ℂ)) = -Complex.I := by
      push_cast
      have hn : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
      field_simp
    rw [← Complex.coe_smul,smul_smul,hh] at hd
    exact hd
  · rw [success,physical,div_self hT.ne']

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
