/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.MeasuredLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Measured cutoff conditions and actual product-formula guarantees
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}


namespace Population
variable {u v w z : Hilbert 1}
variable {f g : Wave 1}
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0
variable {p x' : Hilbert 1}
local notation "P₁" => Coupled.Schrodinger.momentum (M := 1) 0


/-- The exact sum of discarded state norms at segment starts,
expressed entirely by physical number probabilities. -/
def discarded (U : ℝ → Gate (Hilbert 1)) (z : Hilbert 1) (m r : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range r, Real.sqrt (tail mode (m+1) (U (j*(t/r)) z))

/-- The existential segment budget has precisely this measured
meaning. In particular the contribution is a sum of square
roots of probabilities. -/
theorem budget_iff {r : ℕ} (hz : ‖z‖ ≤ 1) :
    TailBudget U z m r t ε ↔ discarded U z m r t ≤ ε := by
  constructor
  · rintro ⟨e,he,hb⟩
    refine le_trans (Finset.sum_le_sum ?_) he
    intro j hj
    obtain ⟨f,hf,_,hd⟩ := hb j (Finset.mem_range.mp hj)
    rw [dist_eq_norm] at hd
    exact (Real.sqrt_le_sqrt (tail_le_error hf _)).trans
      ((Real.sqrt_sq (norm_nonneg _)).le.trans hd)
  intro h
  refine ⟨fun j => Real.sqrt (tail mode (m+1) (U (j*(t/r)) z)),h,fun j _ => ?_⟩
  refine near_of_tail (by rw [LinearIsometryEquiv.norm_map];exact hz) (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (by unfold tail;exact tsum_nonneg fun _ => sq_nonneg _)]

/-- For any realized degree at least two, a single measured
mesh condition yields the error guarantee at the powers of
(17). The coefficient is fixed separately for each order. -/
theorem measured_mesh {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ 0 < coefficient k C ∧
      ∀ (m : ℕ) (t ε : ℝ), 1 ≤ m → 0 ≤ t → 0 < ε →
        let r := subdivisions q k C (width m) t ε
        let w := scheme q k m C t ε
        0 < r ∧ w = steps (pulses q) k r t ∧
        w.length = r*(4*5^k) ∧ (∀ G ∈ w, Allowed (generators q) G) ∧
        (w.length:ℝ) ≤ coefficient k C * eq17Bound (k+1) q m t ε + 4*5^k ∧
        ∀ U, Solves (generators q).sum U → ∀ z, ‖z‖ ≤ 1 →
          discarded U z m r t ≤ ε/4 → ‖U t z - product w z‖ ≤ ε := by
  obtain ⟨C,hC,_,hc,h⟩ := fixed_order hq k
  refine ⟨C,hC,hc,fun m t ε hm ht he => ?_⟩
  obtain ⟨hr,hw,hl,ha,_,hb,hz⟩ := h m t ε hm ht he
  exact ⟨hr,hw,hl,ha,hb,fun _ hu _ hn hδ => hz _ hu _ hn ((budget_iff hn).mpr hδ)⟩

/-- On a positive even potential a single measured probability
at time zero suffices for the same physical pulse guarantee.
No segment-dependent tolerance or graph assumption is used. -/
theorem measured_initial (hd : 0 < d) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ 0 < coefficient k C ∧
      ∀ (m : ℕ) (t ε : ℝ), 1 ≤ m → 0 ≤ t → 0 < ε →
        let r := subdivisions (2*d) k C (width m) t ε
        let w := scheme (2*d) k m C t ε
        0 < r ∧ w = steps (pulses (2*d)) k r t ∧
        w.length = r*(4*5^k) ∧ (∀ G ∈ w, Allowed (generators (2*d)) G) ∧
        (w.length:ℝ) ≤ coefficient k C * eq17Bound (k+1) (2*d) m t ε + 4*5^k ∧
        ∀ z, ‖z‖ ≤ 1 → tail mode (m+1) z ≤ (ε/4)^2 →
          ‖evolution d t z - product w z‖ ≤ ε := by
  obtain ⟨_,C,hC,hc,h⟩ := even_simulation hd k
  refine ⟨C,hC,hc,fun m t ε hm ht he => ?_⟩
  obtain ⟨hr,hw,hl,ha,hb,hz⟩ := h m t ε hm ht he
  exact ⟨hr,hw,hl,ha,hb,fun _ hn hδ => hz _ hn (near_of_tail hn (by positivity) hδ)⟩

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
