/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Finset.Card
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockRules

@[expose] public section

/-!
# At least three individual site-phase exclusions are necessary

For the printed table in [AharonovEtAl2007Adiabatic], arXiv v2,
§4.4.1, three distinct counterexamples require exclusions carrying
three different forbidden phase labels.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- A single-site rule is a site together with one forbidden phase. -/
abbrev SitePhaseRule (n R : ℕ) := Site n R × Phase

/-- A shape passes a finite list of single-site exclusions. -/
def PassesSiteRules {n R : ℕ} (rules : Finset (SitePhaseRule n R)) (shape : Shape n R) : Prop :=
  ∀ rule ∈ rules, shape rule.1 ≠ rule.2

/-- Failure of single-site tests has a witness carrying the exact forbidden phase. -/
private theorem witness_failed_site {n R : ℕ} {rules : Finset (SitePhaseRule n R)} {shape : Shape n R}
    (h : ¬ PassesSiteRules rules shape) : ∃ rule ∈ rules, shape rule.1 = rule.2 := by
  classical
  by_contra hn
  apply h
  intro rule hr he
  exact hn ⟨rule, hr, he⟩

/-- Any exact extension of the printed table by individual site-phase exclusions has at least three rules. -/
theorem site_rule_count_ge_three {n R : ℕ} (hn : 0 < n) (rules : Finset (SitePhaseRule n R))
    (hexact : ∀ shape : Shape n R, LegalShape shape ↔ AvoidsTable shape ∧ PassesSiteRules rules shape) :
    3 ≤ rules.card := by
  obtain ⟨hu, hnu⟩ := unborn_table_counterexample (R := R) hn
  obtain ⟨hd, hnd⟩ := dead_table_counterexample (R := R) hn
  obtain ⟨hs, hns⟩ := final_second_table_counterexample (R := R) hn
  have huFails : ¬ PassesSiteRules rules (fun _ => .unborn) := fun h => hnu ((hexact _).mpr ⟨hu, h⟩)
  have hdFails : ¬ PassesSiteRules rules (fun _ => .dead) := fun h => hnd ((hexact _).mpr ⟨hd, h⟩)
  have hsFails : ¬ PassesSiteRules rules (downShape R n) := fun h => hns ((hexact _).mpr ⟨hs, h⟩)
  obtain ⟨u, huMem, huPhase⟩ := witness_failed_site huFails
  obtain ⟨d, hdMem, hdPhase⟩ := witness_failed_site hdFails
  obtain ⟨s, hsMem, hsPhase⟩ := witness_failed_site hsFails
  have hsCol : s.1.2.val = R := by
    by_contra h
    have hcol : s.1.2.val < R := by have := s.1.2.isLt; omega
    have hBad : downShape R n s.1 = .dead := by simp [downShape, hcol]
    have hGood : downShape R 0 s.1 = .dead := by simp [downShape, hcol]
    have hTerminal := ((hexact (downShape R 0)).mp LegalShape.terminal).2
    exact hTerminal s hsMem (hGood.trans (hBad.symm.trans hsPhase))
  have hsSecond : s.2 = .second := by
    have hr := s.1.1.isLt
    simpa [downShape, hsCol, hr] using hsPhase.symm
  have hud : u ≠ d := by
    intro h
    rw [h, ← hdPhase] at huPhase
    cases huPhase
  have hus : u ≠ s := by
    intro h
    rw [h, hsSecond] at huPhase
    cases huPhase
  have hds : d ≠ s := by
    intro h
    rw [h, hsSecond] at hdPhase
    cases hdPhase
  let witnesses : Finset (SitePhaseRule n R) := {u, d, s}
  have hsub : witnesses ⊆ rules := by
    intro rule hmem
    simp only [witnesses, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> assumption
  have hcard : witnesses.card = 3 := by
    simp [witnesses, Finset.card_insert_of_notMem, hud, hus, hds]
  have hle := Finset.card_le_card hsub
  rwa [hcard] at hle

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
