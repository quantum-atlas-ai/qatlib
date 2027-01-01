/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.WeakGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The full physical intersection domain really generates the sum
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

/-- Integrating the scalar derivative gives the full vector
identity by density of the common test packets. -/
theorem integrated (hd : 0 < δ) (h : WeakSum δ z v₁) (t : ℝ) :
    target t z - z = ∫ s in (0:ℝ)..t, target s v₁ := by
  let y := ∫ s in (0:ℝ)..t, target s v₁
  have hc := (target_realizes δ).1 v₁
  have he (w : Test δ) :
      inner ℂ (includeTest δ w) (target t z - z) = inner ℂ (includeTest δ w) y := by
    let L := innerSL ℂ (includeTest δ w)
    have h₁ : Continuous (fun s => inner ℂ (includeTest δ w) (target s v₁)) :=
      continuous_const.inner hc
    have hx := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => inner ℂ (includeTest δ w) (target s z))
      (fun s _ => weak_motion h w s) (h₁.intervalIntegrable 0 t)
    rw [(target_realizes δ).2.1] at hx
    rw [inner_sub_right,← hx]
    exact L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)
  have ha (x : Ambient) : inner ℂ x (target t z - z) = inner ℂ x y :=
    (ambient_dense hd).induction_on
      (p := fun u => inner ℂ u (target t z - z) = inner ℂ u y) x
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) he
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right,ha,sub_self]

/-- The weak relation is sufficient for a genuine strong
generator derivative on the ambient Hilbert space. -/
theorem WeakSum.strong (h : WeakSum δ z v₁) (hd : 0 < δ) : Velocity target z v₁ := by
  have hc := (target_realizes δ).1 v₁
  have he : HasDerivAt (fun t => ∫ s in (0:ℝ)..t, target s v₁) (target 0 v₁) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [(target_realizes δ).2.1] at he
  simpa only [← integrated hd h,sub_add_cancel] using! he.add_const z

/-- On the intersection of the actual full generator domains
the sum really is the generator of the target. -/
theorem sum_derivative (hd : 0 < δ) (h₁ : Velocity right z v₁)
    (h₂ : Velocity (left hd) z v₂) : Velocity target z (v₁+v₂) :=
  (intersection_weak hd h₁ h₂).strong hd

/-- Equality between the weak and strong sum graphs. -/
theorem graph_iff (hd : 0 < δ) : Velocity target z v₁ ↔ WeakSum δ z v₁ := by
  have h := target_realizes δ
  rw [sum] at h
  exact ⟨fun hv w => weak_pair h hv w,fun hw => hw.strong hd⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
