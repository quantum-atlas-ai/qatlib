/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Charge
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A fixed-order anharmonic simulation on the physical Hilbert space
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


open SourceTermCount
variable {C : ℝ}

/-- Using the fourth-root scale yields the promised state
error if the sum of all discarded norms is at most ε/4. -/
theorem Valid.at_cutoff (h : Valid q k C) (hC : 0 < C) (hm : 1 ≤ m)
    (ht : 0 ≤ t) (he : 0 < ε) (hu : Solves (generators q).sum U) (hz : ‖z‖ ≤ 1)
    (hb : TailBudget U z m (subdivisions q k C (width m) t ε) t (ε/4)) :
    ‖U t z - product (scheme q k m C t ε) z‖ ≤ ε := by
  have ha : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  exact h.accuracy hC (width_ge ha) (width_four (zero_le_one.trans ha)).ge
    ht he (subdivisions_pos _ _ _ _ _ _) (demand_le _ _ _ _ _ _) hu hz hb

/-- The complete, unprojected, fixed-order result. At every
degree q at least two there is an error constant C, possibly
depending on q and k. The printed powers in (17) govern the
very same list that satisfies the physical state bound. The
trajectory tail condition is imposed on the true block mesh. -/
theorem fixed_order (hq : 2 ≤ q) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ Valid q k C ∧ 0 < coefficient k C ∧
      ∀ (m : ℕ) (t ε : ℝ), 1 ≤ m → 0 ≤ t → 0 < ε →
        let r := subdivisions q k C (width m) t ε
        let w := scheme q k m C t ε
        let R := coefficient k C * eq17Bound (k+1) q m t ε
        0 < r ∧ w = steps (pulses q) k r t ∧
        w.length = r*(4*5^k) ∧ (∀ G ∈ w, Allowed (generators q) G) ∧
        R ≤ (w.length:ℝ) ∧ (w.length:ℝ) ≤ R + 4*5^k ∧
        ∀ U, Solves (generators q).sum U → ∀ z, ‖z‖ ≤ 1 →
          TailBudget U z m r t (ε/4) → ‖U t z - product w z‖ ≤ ε := by
  obtain ⟨C,hC,h⟩ := global_bound hq k
  refine ⟨C,hC,h,coefficient_pos k hC,fun m t ε hm ht he => ?_⟩
  obtain ⟨hl,hr⟩ := rounded_count k hq hC hm ht he
  exact ⟨subdivisions_pos _ _ _ _ _ _,rfl,word_length _ _ _ _,word_allowed _ _ _ _,hl,hr,
    fun _ hu _ hz hb => h.at_cutoff hC hm ht he hu hz hb⟩

/-- A uniform sufficient tail condition on the full exact
trajectory. Here r is the count used in the circuit, so the
per-step tail must explicitly account for subdivision. -/
theorem Valid.uniform_accuracy (h : Valid q k C) (hC : 0 < C) (hm : 1 ≤ m)
    (ht : 0 ≤ t) (he : 0 < ε) (hu : Solves (generators q).sum U) (hz : ‖z‖ ≤ 1)
    (hb : LowOrbit U z m t (ε/(4*subdivisions q k C (width m) t ε))) :
    ‖U t z - product (scheme q k m C t ε) z‖ ≤ ε :=
  h.at_cutoff hC hm ht he hu hz (quarter_tail hb ht (subdivisions_pos _ _ _ _ _ _))

/-- Literal support in the oscillator cutoff requires no
allowance for discarded vectors. -/
theorem Valid.exact_support (h : Valid q k C) (hC : 0 < C) (hm : 1 ≤ m)
    (ht : 0 ≤ t) (he : 0 < ε) (hu : Solves (generators q).sum U) (hz : ‖z‖ ≤ 1)
    (hb : LowOrbit U z m t 0) :
    ‖U t z - product (scheme q k m C t ε) z‖ ≤ ε := by
  apply h.uniform_accuracy hC hm ht he hu hz
  intro u hu'
  obtain ⟨v,hl,hn,hv⟩ := hb u hu'
  exact ⟨v,hl,hn,hv.trans (by positivity)⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
