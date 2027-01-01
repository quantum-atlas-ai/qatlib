/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Certainty.Second
public import Qatlib.Papers.AmpEstBrass00.MainResults.Phases.Ancilla

@[expose] public section

/-!
# Both certainty methods have the same preparation cost and the same success guarantee
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Certainty

open Real (pi sin cos)
open Qatlib.Papers.AmpEstBrass00.MainResults.Phases

variable {θ α φ ϕ : ℝ}

open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open AmplitudeAmplificationCore
open zoo_amplitude_amplification_known_a_exact

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {S : Set ℤ}

/-- Both constructions are available on the same input. The first takes the joint
good-and-ancilla event, while the second uses no new ancillary branch. Both use
exactly `2⌈π/(4θ)−1/2⌉+1` calls to the preparation and its inverse together. -/
theorem both_methods (hz : (0 : ℤ) ∈ S) (basis : HilbertBasis S ℂ H)
    (A : H ≃ₗᵢ[ℂ] H) (χ : ℤ → Bool) (hp : 0 < θ) (hu : θ < pi/2)
    (ha : sin θ ^ 2 = ‖goodProjection basis χ (A (basis ⟨0, hz⟩))‖ ^ 2) :
    let e := basis ⟨0, hz⟩
    let P := goodProjection basis χ
    let m := ⌈ideal θ⌉₊
    let δ := pi / (4*(m:ℝ)+2)
    let r := sin δ ^ 2 / sin θ ^ 2
    let v := ExactAmplification.run A e P r (program m)
    0 ≤ r ∧ r ≤ 1 ∧ ‖P ((Real.sqrt r : ℂ) • A e)‖ ^ 2 = sin δ ^ 2 ∧
      v.1 = 0 ∧ P v.2 = v.2 ∧ ‖P v.2‖ ^ 2 = 1 ∧
      ∃ w, ‖P (run A e P w e)‖ ^ 2 = 1 ∧
        ExactAmplification.calls (program m) = calls w ∧ calls w = 2*m+1 ∧
        1 ≤ (calls w : ℝ) * sin θ ∧ (calls w : ℝ) * sin θ ≤ 4 := by
  intro e P m δ r v
  obtain ⟨hl, hh, _, hc, hr, h₁, h₂, h₃⟩ := ancillary_coin hz basis A χ θ hp hu ha
  obtain ⟨w, _, hw, _, he⟩ := second hz basis A χ hp hu ha
  refine ⟨hl, hh, hr, h₁, h₂, h₃, w, he, hc.trans hw.symm, hw, ?_⟩
  rw [hw, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  exact cost_order hp hu

end Qatlib.Papers.QCounting98.MainResults.Certainty
