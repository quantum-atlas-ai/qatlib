/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.OddPowers
public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.TargetSeparation
public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.CutoffLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Distinct odd-power targets obstruct convergence under repeated subdivision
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


/-- Failure of the fixed-order physical recursive list along
arbitrarily large segment counts, on one number input. -/
def Recurrent (q k : ℕ) (U : ℝ → Gate (Hilbert 1)) (m : ℕ) (t η : ℝ) :=
  let z := inclusion 1 (mode m)
  ∃ᶠ r : ℕ in atTop, η < ‖U t z - product (word q k r t) z‖

/-- For any odd power above two, one fixed pair of realizations
has incompatible outputs at a positive time on the same number
state. Their full trajectories admit a common cutoff at every
prescribed positive tolerance. -/
theorem incompatible (hq : 2 < q) (ho : Odd q) :
    ∃ U V, Solves (generators q).sum U ∧ Solves (generators q).sum V ∧
      ∃ (m : ℕ) (t η : ℝ), 0 < t ∧ 0 < η ∧
        let z := inclusion 1 (mode m)
        (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, LowOrbit U z n t δ ∧ LowOrbit V z n t δ) ∧
        ∀ w : Hilbert 1, η < ‖U t z - w‖ ∨ η < ‖V t z - w‖ := by
  obtain ⟨U,V,hu,hv,he⟩ := Escape.odd_targets hq ho
  exact ⟨U,V,hu,hv,Support.no_common_output hu hv he⟩

/-- At every order there is a fixed admissible target with a
nonvanishing error on arbitrarily fine subdivisions. The two
possible targets, input, time and separation are chosen before
the order. -/
theorem recurring_pair (hq : 2 < q) (ho : Odd q) :
    ∃ U V, Solves (generators q).sum U ∧ Solves (generators q).sum V ∧
      ∃ (m : ℕ) (t η : ℝ), 0 < t ∧ 0 < η ∧
        ∀ k : ℕ, Recurrent q k U m t η ∨ Recurrent q k V m t η := by
  obtain ⟨U,V,hu,hv,m,t,η,ht,hη,_,h⟩ := incompatible hq ho
  refine ⟨U,V,hu,hv,m,t,η,ht,hη,fun k => ?_⟩
  unfold Recurrent
  rw [← frequently_or_distrib]
  exact (Eventually.of_forall (fun r => h (product (word q k r t) (inclusion 1 (mode m))))).frequently

/-- For any prescribed order the bad target and input can
be fixed independently of the subsequent cutoff and tolerance. -/
theorem recurring (hq : 2 < q) (ho : Odd q) (k : ℕ) :
    ∃ U, Solves (generators q).sum U ∧
      ∃ (m : ℕ) (t η : ℝ), 0 < t ∧ 0 < η ∧ Recurrent q k U m t η := by
  obtain ⟨U,V,hu,hv,m,t,η,ht,hη,h⟩ := recurring_pair hq ho
  rcases h k with hu'|hv'
  · exact ⟨U,hu,m,t,η,ht,hη,hu'⟩
  exact ⟨V,hv,m,t,η,ht,hη,hv'⟩

end Obstruction

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
