/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A proportional tail condition for even anharmonic powers
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open UniformSpace (Completion)
open Coupled.Schrodinger
variable {q k m r : ℕ} {s t ε δ : ℝ} {U : ℝ → Gate (Hilbert 1)} {z : Hilbert 1}


namespace EvenPower
variable {d l : ℕ} {C : ℝ}


/-- At any fixed proportional input tail the error of the
word is O(ε). The constant depends on the tail ratio but
does not grow with the number of subdivisions. -/
theorem Local.proportional (h : Local d k l C) (hC : 0 < C) (hm : 1 ≤ m)
    (ht : 0 ≤ t) (he : 0 < ε) (hu : Solves (generators (2*d)).sum U)
    (hg : RegularTarget d l U) (hz : ‖z‖ ≤ 1)
    {K : ℝ} (hK : 0 ≤ K) (hb : NearLow m (K*ε) z) :
    ‖U t z - product (scheme (2*d) k m C t ε) z‖ ≤ (1+2*K)*ε := by
  have hm₀ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hs := width_ge hm₀
  have ha := (width_four (zero_le_one.trans hm₀)).ge
  have hr := subdivisions_pos (2*d) k C (width m) t ε
  have hd := demand_le (2*d) k C (width m) t ε
  rcases le_total ε 2 with h'|h'
  · exact (h.initial hs ha hr (step_short hC hs ht he h' hr hd) hu hg hb).trans
      (by linarith [product_charge hC hs ht he hr hd])
  exact (large_precision hz h' _ _).trans (le_mul_of_one_le_left he.le
    (le_add_of_nonneg_right (by positivity)))

/-- Proportional cutoff error on the full exact trajectory
in particular gives the required approximation at its origin. -/
theorem Local.from_orbit (h : Local d k l C) (hC : 0 < C) (hm : 1 ≤ m)
    (ht : 0 ≤ t) (he : 0 < ε) (hu : Solves (generators (2*d)).sum U)
    (hg : RegularTarget d l U) (hz : ‖z‖ ≤ 1)
    {K : ℝ} (hK : 0 ≤ K) (hb : LowOrbit U z m t (K*ε)) :
    ‖U t z - product (scheme (2*d) k m C t ε) z‖ ≤ (1+2*K)*ε := by
  have hi := hb 0 ⟨le_rfl,ht⟩
  rw [hu.1] at hi
  exact h.proportional hC hm ht he hu hg hz hK hi

/-- For any even positive degree the powers in (17) suffice
with just an initial cutoff error ε/4 on a regular realization.
Both the finite graph order and the error constant may depend
on the potential degree and on the Suzuki order. -/
theorem initial_cutoff (hd : 0 < d) (k : ℕ) :
    ∃ (l : ℕ) (C : ℝ), 0 < C ∧ Local d k l C ∧ 0 < coefficient k C ∧
      ∀ (m : ℕ) (t ε : ℝ), 1 ≤ m → 0 ≤ t → 0 < ε →
        let r := subdivisions (2*d) k C (width m) t ε
        let w := scheme (2*d) k m C t ε
        0 < r ∧ w = steps (pulses (2*d)) k r t ∧ w.length = r*(4*5^k) ∧
        (∀ G ∈ w, Allowed (generators (2*d)) G) ∧
        (w.length:ℝ) ≤ coefficient k C * SourceTermCount.eq17Bound (k+1) (2*d) m t ε + 4*5^k ∧
        ∀ U, Solves (generators (2*d)).sum U → RegularTarget d l U →
          ∀ z, ‖z‖ ≤ 1 → NearLow m (ε/4) z → ‖U t z - product w z‖ ≤ ε := by
  obtain ⟨l,C,hC,h⟩ := finite_moments hd k
  refine ⟨l,C,hC,h,coefficient_pos k hC,fun m t ε hm ht he => ?_⟩
  exact ⟨subdivisions_pos _ _ _ _ _ _,rfl,word_length _ _ _ _,word_allowed _ _ _ _,
    (rounded_count k (by omega) hC hm ht he).2,
    fun _ hu hg _ hz hb => h.accurate hC hm ht he hu hg hz hb⟩

end EvenPower

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
