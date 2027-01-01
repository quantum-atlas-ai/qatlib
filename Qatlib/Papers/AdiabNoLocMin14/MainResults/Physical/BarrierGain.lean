/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.FirstStage
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.LateStage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Propagation of a high potential expectation to the end of the evolution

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

namespace Escape

open Qatlib.Papers.SwitchAdiab12.MainResults.Interpolation
open scoped InnerProductSpace
variable {A B : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}
variable {v z : EuclideanSpace ℂ V} {q : ℝ → EuclideanSpace ℂ V} {F : ℝ → ℝ}

/-- The switching coordinate is strictly positive after any positive initial fraction. -/
theorem profile_pos (ht : t ∈ Ioc (0:ℝ) 1) : 0 < profile t := by
  obtain ⟨_,_,h0,_,hm⟩ := profile_properties
  exact h0.symm.trans_lt (hm (left_mem_Icc.mpr zero_le_one) ⟨ht.1.le,ht.2⟩ ht.1)

/-- On the remaining interval the modified energy is nondecreasing. -/
theorem barrier_gain [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → ℝ) (T : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
    barrier G W T t ≤ barrier G W T 1 := by
  apply compare ht.2
  intro r hr
  have hp := (profile_pos ht).trans_le (monotone_profile hr.1)
  exact barrier_derivative G W T hp

/-- Past t the expected problem energy can fall by at most 4d divided by the
switch value at t. This estimate does not grow with the final potential. -/
theorem late_loss [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : V → ℝ) (T : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
    mass G W W T t - 4*G.maxDegree/profile t ≤ mass G W W T 1 := by
  have hh := (monotone_profile ht.2).trans_eq profile_properties.2.2.2.1
  exact (start_barrier G W T (profile_pos ht) hh).trans
    ((barrier_gain G W T ht).trans_eq (end_barrier G W T))

end Escape

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
