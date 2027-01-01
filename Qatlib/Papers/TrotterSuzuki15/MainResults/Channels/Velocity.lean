/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Groups
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full strong derivative graphs of simultaneous component actions
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}

/-- A strong derivative in the fixed physical space. -/
def Moves (G : ℝ → Gate Space) (z v : Space) := HasDerivAt (fun t => G t z) v 0

/-- Strong differentiation commutes with each bounded projection
onto a physical component. -/
theorem at_component (h : Moves (action U) z v) (n : ℕ) :
    Velocity (U n) (z n) (v n) :=
  ((component n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ h

/-- Conversely, a square-summable collection of the individual
derivatives is a genuine derivative in the direct sum. Integration
first gives the vector identity for the whole interval. -/
theorem integrate (h : ∀ n, Realizes (A n) (U n))
    (hv : ∀ n, Velocity (U n) (z n) (v n)) (t : ℝ) :
    action U t z - z = ∫ s in (0:ℝ)..t, action U s v := by
  have hc := full_continuous (U := U) (fun n => (h n).1) v
  apply lp.ext
  funext n
  change U n t (z n) - z n = component n (∫ s in (0:ℝ)..t, action U s v)
  rw [← (component n).intervalIntegral_comp_comm (hc.intervalIntegrable 0 t)]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => U n t (z n)) (fun s _ => velocity_at (h n) (hv n) s)
      (((h n).1 (v n)).intervalIntegrable 0 t)
  rw [(h n).2.1] at hi
  exact hi.symm

/-- Componentwise characterization of the full ambient
generator graph, including infinite channel superpositions. -/
theorem moves_iff (h : ∀ n, Realizes (A n) (U n)) :
    Moves (action U) z v ↔ ∀ n, Velocity (U n) (z n) (v n) := by
  refine ⟨at_component,fun hv => ?_⟩
  have hc := full_continuous (U := U) (fun n => (h n).1) v
  have he : HasDerivAt (fun t => ∫ s in (0:ℝ)..t, action U s v) (action U 0 v) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [action_zero (fun n => (h n).2.1)] at he
  simpa only [← integrate h hv,sub_add_cancel] using! he.add_const z

/-- A state in one channel takes its generator value in the
same channel. -/
theorem moves_one (h : Velocity (U n) a b) :
    Moves (action U) (channel n a) (channel n b) := by
  unfold Moves
  simp only [action_one]
  exact ((channel n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ h

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
