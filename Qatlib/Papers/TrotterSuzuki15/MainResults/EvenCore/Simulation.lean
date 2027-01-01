/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unconditional even-power dynamics and fixed-order simulation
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


/-- The complete fixed-order theorem for q=2d, d positive.
The target exists uniquely on the ordinary L² space. The
actual product uses only the two signed exponentials, at
the exponents of (17). An initial discarded norm at most
ε/4 suffices, with no assumption on subsequent cutoffs. -/
theorem even_simulation (hd : 0 < d) (k : ℕ) :
    (∃! U, Solves (generators (2*d)).sum U) ∧
    ∃ C : ℝ, 0 < C ∧ 0 < coefficient k C ∧
      ∀ (m : ℕ) (t ε : ℝ), 1 ≤ m → 0 ≤ t → 0 < ε →
        let r := subdivisions (2*d) k C (width m) t ε
        let w := scheme (2*d) k m C t ε
        0 < r ∧ w = steps (pulses (2*d)) k r t ∧ w.length = r*(4*5^k) ∧
        (∀ G ∈ w, Allowed (generators (2*d)) G) ∧
        (w.length:ℝ) ≤ coefficient k C * eq17Bound (k+1) (2*d) m t ε + 4*5^k ∧
        ∀ z, ‖z‖ ≤ 1 → NearLow m (ε/4) z →
          ‖evolution d t z - product w z‖ ≤ ε := by
  obtain ⟨l,C,hC,_,hc,h⟩ := EvenPower.initial_cutoff hd k
  refine ⟨unique_target d,C,hC,hc,fun m t ε hm ht he => ?_⟩
  obtain ⟨hr,hw,hl,ha,hb,hz⟩ := h m t ε hm ht he
  exact ⟨hr,hw,hl,ha,hb,hz _ (solves d) (regular d l)⟩

/-- The exact even-power evolution satisfies the fixed-order
bound with error O(ε) for a proportional initial truncation
error. The multiplier has no segment-count dependence. -/
theorem proportional_input (hd : 0 < d) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (t ε K : ℝ),
      1 ≤ m → 0 ≤ t → 0 < ε → 0 ≤ K → ∀ z, ‖z‖ ≤ 1 → NearLow m (K*ε) z →
        ‖evolution d t z - product (scheme (2*d) k m C t ε) z‖ ≤ (1+2*K)*ε := by
  obtain ⟨l,C,hC,h⟩ := finite_moments hd k
  exact ⟨C,hC,fun _ _ _ _ hm ht he hK _ hz hb =>
    h.proportional hC hm ht he (solves d) (regular d l) hz hK hb⟩

/-- A direct cost on oscillator number inputs. The parameter
j+1 is determined by the initial level alone and includes the
vacuum. No regularity assumption on the target is needed. -/
theorem number_simulation (hd : 0 < d) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (t ε : ℝ), 0 ≤ t → 0 < ε →
      let w := scheme (2*d) k (j+1) C t ε
      (∀ G ∈ w, Allowed (generators (2*d)) G) ∧
      (w.length:ℝ) ≤ coefficient k C * eq17Bound (k+1) (2*d) ((j+1:ℕ):ℝ) t ε + 4*5^k ∧
      ∀ v : Wave 1, ‖v‖ = 1 →
        twiceEnergy Coupled.Schrodinger.position momentum 0 v = ((2*(j:ℝ)+1:ℝ):ℂ) • v →
        ‖evolution d t (inclusion 1 v) - product w (inclusion 1 v)‖ ≤ ε := by
  obtain ⟨l,C,hC,h⟩ := all_levels hd k
  refine ⟨C,hC,fun j t ε ht he => ?_⟩
  obtain ⟨ha,hw,hz⟩ := h j t ε ht he
  exact ⟨ha,hw,hz _ (solves d) (regular d l)⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
