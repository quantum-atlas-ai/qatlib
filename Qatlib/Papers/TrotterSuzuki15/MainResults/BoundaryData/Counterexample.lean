/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.FailedDemand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A fixed odd target defeats every constant in a direct rounded schedule
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Obstruction
open Population
variable {α β D E η δ : ℝ} {r : ℕ}


/-- The direct power-law reading of (17) fails on an odd
realization at any chosen order. The target, level, time and
positive separation are fixed before the multiplier. A fresh
choice of repetitions for each instance is a different claim. -/
theorem rounded_failure (hq : 2 < q) (ho : Odd q) (k : ℕ) :
    ∃ U, Solves (generators q).sum U ∧
      ∃ (m : ℕ) (t η : ℝ), 0 < t ∧ 0 < η ∧
        ∀ (C : ℝ), 0 < C → ∀ ρ : ℝ → ℝ, MonotoneOn ρ (Ioi 0) →
          (∀ x : ℝ, 0 < x → 0 < ρ x) → ∀ (E : ℝ), 0 < E → ∀ N : ℕ,
          ∃ (n : ℕ) (ε : ℝ), N ≤ n ∧ 0 < ε ∧ ε ≤ E ∧ ε < η ∧
            let z := inclusion 1 (mode m)
            LowOrbit U z n t (ρ ε) ∧
            η < ‖U t z - product (word q k (printed q k n C t ε) t) z‖ := by
  obtain ⟨U,hu,m,t,η,ht,hη,hf⟩ := recurring hq ho k
  refine ⟨U,hu,m,t,η,ht,hη,fun C hC ρ hρ hp E hE N => ?_⟩
  have hD : 0 < C*5^(3*(k+1))*t^(1+Order.rate k) := by positivity
  obtain ⟨n,ε,hn,he,hb,hl,hx⟩ := hf.fit hu (exponent_pos k hq.le) (Order.rate_pos k)
    hD (lt_min hE (half_pos hη)) N hρ hp
  refine ⟨n,ε,hn,he,hb.trans (min_le_left _ _),
    (hb.trans (min_le_right _ _)).trans_lt (half_lt_self hη),hl,?_⟩
  rw [printed_count]
  exact hx

/-- Dropping the mesh condition from the physical subdivision
rule cannot be justified even by a very small uniform
trajectory cutoff. The skew realization stays fixed as all
precision and cutoff parameters vary. -/
theorem Recurrent.scheme (h : Recurrent q k U m t η) (hu : Solves (generators q).sum U)
    (hq : 2 ≤ q) (ht : 0 < t) (hη : 0 < η) (hC : 0 < C)
    {ρ : ℝ → ℝ} (hρ : MonotoneOn ρ (Ioi 0)) (hp : ∀ x : ℝ, 0 < x → 0 < ρ x)
    (hE : 0 < E) (N : ℕ) :
    ∃ (n : ℕ) (ε : ℝ), N ≤ n ∧ 1 ≤ n ∧ 0 < ε ∧ ε ≤ E ∧ ε < η ∧
      let z := inclusion 1 (mode m)
      LowOrbit U z n t (ρ ε) ∧
      η < ‖U t z - product (Anharmonic.scheme q k n C t ε) z‖ := by
  have hD : 0 < orderRoot k (2*(C+1))*t^(1+Order.rate k) := by unfold orderRoot;positivity
  obtain ⟨n,ε,hn,he,hb,hl,hx⟩ := h.fit hu (exponent_pos k hq) (Order.rate_pos k)
    hD (lt_min hE (half_pos hη)) (max N 1) hρ hp
  have hn₁ := (le_max_right _ _).trans hn
  refine ⟨n,ε,(le_max_left _ _).trans hn,hn₁,he,hb.trans (min_le_left _ _),
    (hb.trans (min_le_right _ _)).trans_lt (half_lt_self hη),hl,?_⟩
  rw [scheme_count hq hn₁ hC ht he]
  exact hx

end Obstruction

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
