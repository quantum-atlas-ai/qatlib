/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.Variable
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Accuracy of the same pulse schedule that minimizes the integer cost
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


namespace Order
variable {c : ℕ → ℝ} {a b X Y : ℝ}


/-- The full segment count for the chosen order, including
rounding and the mandatory first segment. -/
def segments (c : ℕ → ℝ) (q m : ℕ) (t ε : ℝ) :=
  let k := chosen c q m t ε
  subdivisions q k (c k) (width m) t ε

/-- The selected schedule is still exactly the original
recursive block repeated a positive integer number of times. -/
theorem schedule_spec (c : ℕ → ℝ) (q m : ℕ) (t ε : ℝ) :
    let r := segments c q m t ε
    let k := chosen c q m t ε
    let w := schedule c q m t ε
    0 < r ∧ w = steps (pulses q) k r t ∧ w.length = r*(4*5^k) ∧
      (∀ G ∈ w, Allowed (generators q) G) ∧
      ∀ j : ℕ, w.length ≤ (scheme q j m (c j) t ε).length :=
  ⟨subdivisions_pos _ _ _ _ _ _,rfl,word_length _ _ _ _,word_allowed _ _ _ _,
    schedule_minimal _ _ _ _ _⟩

/-- A single family of constants certifies all orders on a
positive even potential. The minimizing schedule therefore
achieves the requested accuracy on the initial cutoff alone. -/
theorem accurate_even (hd : 0 < d) :
    ∃ c : ℕ → ℝ, (∀ k, 0 < c k) ∧
      ∀ (m : ℕ) (t ε : ℝ), 1 ≤ m → 0 ≤ t → 0 < ε →
        ∀ z : Hilbert 1, ‖z‖ ≤ 1 → Population.tail Population.mode (m+1) z ≤ (ε/4)^2 →
        ‖evolution d t z - product (schedule c (2*d) m t ε) z‖ ≤ ε ∧
        ∀ k : ℕ, ‖evolution d t z - product (scheme (2*d) k m (c k) t ε) z‖ ≤ ε := by
  choose c hc _ h using Population.measured_initial hd
  have he (m : ℕ) (t ε : ℝ) (hm : 1 ≤ m) (ht : 0 ≤ t) (he : 0 < ε)
      (z : Hilbert 1) (hz : ‖z‖ ≤ 1) (hp : Population.tail Population.mode (m+1) z ≤ (ε/4)^2)
      (k : ℕ) : ‖evolution d t z - product (scheme (2*d) k m (c k) t ε) z‖ ≤ ε :=
    (h k m t ε hm ht he).2.2.2.2.2 z hz hp
  exact ⟨c,hc,fun m t ε hm ht hε z hz hp =>
    ⟨he m t ε hm ht hε z hz hp _,he m t ε hm ht hε z hz hp⟩⟩

/-- For general physical realizations, only the mesh of the
winning schedule enters the sufficient probability budget. -/
theorem accurate_mesh (hq : 2 ≤ q) :
    ∃ c : ℕ → ℝ, (∀ k, 0 < c k) ∧
      ∀ (m : ℕ) (t ε : ℝ), 1 ≤ m → 0 ≤ t → 0 < ε →
        ∀ U, Solves (generators q).sum U → ∀ z : Hilbert 1, ‖z‖ ≤ 1 →
        Population.discarded U z m (segments c q m t ε) t ≤ ε/4 →
        ‖U t z - product (schedule c q m t ε) z‖ ≤ ε := by
  choose c hc _ h using Population.measured_mesh hq
  exact ⟨c,hc,fun m t ε hm ht hε =>
    (h (chosen c q m t ε) m t ε hm ht hε).2.2.2.2.2⟩

end Order

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
