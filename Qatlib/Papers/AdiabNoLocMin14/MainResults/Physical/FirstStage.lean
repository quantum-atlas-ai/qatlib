/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.DiagonalWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# What can reach the low-cost set before the schedule first rises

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

/-- A scalar monotonicity test from directly supplied derivatives. -/
theorem compare {f : ℝ → ℝ} (hs : s ≤ t)
    (h : ∀ r ∈ Icc s t, ∃ a, HasDerivAt f a r ∧ 0 ≤ a) : f s ≤ f t := by
  have hc : ContinuousOn f (Icc s t) := by
    intro r hr
    obtain ⟨_,hd,_⟩ := h r hr
    exact hd.continuousAt.continuousWithinAt
  have ht : DifferentiableOn ℝ f (interior (Icc s t)) := by
    intro r hr
    obtain ⟨_,hd,_⟩ := h r (interior_subset hr)
    exact hd.differentiableAt.differentiableWithinAt
  have hu : ∀ r ∈ interior (Icc s t), 0 ≤ deriv f r := by
    intro r hr
    obtain ⟨_,hd,ha⟩ := h r (interior_subset hr)
    rwa [hd.deriv]
  exact monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc ht hu
    (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs

/-- A uniform speed bound only costs the length of the initial time segment. -/
theorem short_time {f : ℝ → ℝ} (ht : 0 ≤ t)
    (h : ∀ r ∈ Icc (0:ℝ) t, ∃ a, HasDerivAt f a r ∧ a ≤ b) :
    f t ≤ f 0+b*t := by
  have hm (r : ℝ) (hr : r ∈ Icc (0:ℝ) t) :
      ∃ a, HasDerivAt (fun u => b*u-f u) a r ∧ 0 ≤ a := by
    obtain ⟨a,hd,ha⟩ := h r hr
    refine ⟨b*1-a,((hasDerivAt_id' r).const_mul b).sub hd,?_⟩
    linarith
  have he := compare ht hm
  linarith

/-- The time-dependent expectation of a diagonal mask. -/
def mass (G : SimpleGraph V) [DecidableRel G.Adj] (W f : V → ℝ)
    (T t : ℝ) := value (lift (diagonal f)) (evolution G W profile T t)

/-- Before a fraction t of the run, any set gains probability at most 4dTt.
The maximum potential does not enter this estimate. -/
theorem initial_gain [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : V → ℝ)
    (hf : ∀ i, f i ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hT : 0 ≤ T) :
    mass G W f T t ≤ mass G W f T 0+4*G.maxDegree*T*t := by
  apply short_time ht.1
  intro r hr
  have hc := profile_properties.1.continuous
  have hd := observe (lift_self (diagonal_real f)) (derivative G W hc T r)
  obtain ⟨_,_,h0,h1,_⟩ := profile_properties
  have hr' : profile r ∈ Icc (0:ℝ) 1 :=
    ⟨h0.symm.le.trans (monotone_profile hr.1),(monotone_profile (hr.2.trans ht.2)).trans h1.le⟩
  exact ⟨_,hd,speed G W hf hr' (unit G W hc T r) hT⟩

/-- The cost paid by the initial uniform distribution for any mask. -/
theorem initial_value (G : SimpleGraph V) [DecidableRel G.Adj] (W f : V → ℝ) (T : ℝ) :
    mass G W f T 0 = (∑ i, f i)/(Fintype.card V:ℝ) := by
  rw [mass,initial G W profile_properties.1.continuous,weighted]
  simp only [uniform_mass,mul_one_div,Finset.sum_div]

end Escape

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
