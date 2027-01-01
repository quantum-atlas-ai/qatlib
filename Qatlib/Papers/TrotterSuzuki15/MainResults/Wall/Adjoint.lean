/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.TransportGraph
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Rows
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Skew-adjointness of the actual generators and the closed sum
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
variable {w u : Test δ} {a b : ℝ}
variable {U V : ℝ → Gate Ambient}
variable {z x₁ x₂ y₁ y₂ v₁ v₂ : Ambient} {A : Operator (Test δ)}

/-- Integrate matrix coefficients and pass to all ambient test
vectors by density. This proves the reverse graph inclusion. -/
theorem adjoint_velocity (hd : 0 < δ) (h : Realizes A U)
    (hz : ∀ x y, Velocity U x y → inner ℂ y z + inner ℂ x v₁ = 0) :
    Velocity U z v₁ := by
  have hc := h.1 v₁
  have hi (t : ℝ) : U t z - z = ∫ s in (0:ℝ)..t, U s v₁ := by
    let y := ∫ s in (0:ℝ)..t, U s v₁
    have he (w : Test δ) :
        inner ℂ (includeTest δ w) (U t z - z) = inner ℂ (includeTest δ w) y := by
      let L := innerSL ℂ (includeTest δ w)
      have h₁ : Continuous (fun s => inner ℂ (includeTest δ w) (U s v₁)) :=
        continuous_const.inner hc
      have hv : Velocity U (includeTest δ w) (includeTest δ (A w)) := h.2.2.2 w
      have hx := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => inner ℂ (includeTest δ w) (U s z))
        (fun s _ => adjoint_motion h hz hv s) (h₁.intervalIntegrable 0 t)
      rw [h.2.1] at hx
      rw [inner_sub_right,← hx]
      exact L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)
    have ha (x : Ambient) : inner ℂ x (U t z - z) = inner ℂ x y :=
      (ambient_dense hd).induction_on
        (p := fun u => inner ℂ u (U t z - z) = inner ℂ u y) x
        (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) he
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_right,ha,sub_self]
  have he : HasDerivAt (fun t => ∫ s in (0:ℝ)..t, U s v₁) (U 0 v₁) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [h.2.1] at he
  simpa only [← hi,sub_add_cancel] using! he.add_const z

/-- Skew-adjointness on the actual full generator domain for
any of the presented physical unitary groups. -/
theorem adjoint (hd : 0 < δ) (h : Realizes A U) : SkewAdjointGraph U := by
  constructor
  · refine (show Dense (Set.range (includeTest δ)) from ambient_dense hd).mono ?_
    rintro _ ⟨u,rfl⟩
    exact ⟨_,h.2.2.2 u⟩
  intro x y
  refine ⟨fun hv a b ha => ?_,fun he => adjoint_velocity hd h he⟩
  unfold Velocity at hv ha
  have he := ha.inner ℂ hv
  simp only [h.2.1,LinearIsometryEquiv.inner_map_map] at he
  rw [add_comm]
  exact he.unique (hasDerivAt_const 0 _)

/-- The stated pulses have honest skew-adjoint generators.
The sum generator is skew-adjoint as well, and is the closure
of the sum on the full intersection of their domains. -/
theorem ambient_model (hd : 0 < δ) :
    (∀ i, SkewAdjointGraph (groups hd i)) ∧ SkewAdjointGraph target ∧
    closure (testGraph δ) = targetGraph ∧ closure (sumGraph hd) = targetGraph :=
  ⟨fun i => adjoint hd (basis_realized hd i),adjoint hd (target_realizes δ),closure_sum hd⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
