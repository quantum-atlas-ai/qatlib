/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Angles
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Rounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict barrier and uniqueness of the two polar wells
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

variable {θ φ α : ℝ}

/-- In the open interpolation the minimizing angles avoid both poles. -/
theorem AngleBest.inner_angle (hs : s ∈ Set.Ioo (0:ℝ) 1) (h : AngleBest q s θ) :
    θ ∈ Set.Ioo (0:ℝ) π := by
  have hb := inner hs h.scaled
  constructor
  · refine lt_of_le_of_ne h.1.1 ?_
    intro he
    have hx := hb.1
    rw [← he,weight,cos_zero,sub_self,zero_div] at hx
    exact lt_irrefl _ hx
  · refine lt_of_le_of_ne h.1.2 ?_
    intro he
    have hx := hb.2
    rw [he,weight,cos_pi] at hx
    norm_num at hx

/-- At coexistence the two well values agree exactly. -/
theorem Wells.equal (h : Wells q s θ φ) :
    effectivePotential q θ s = effectivePotential q φ s :=
  le_antisymm (h.2.2.2.1.2 _ h.2.2.2.2.1) (h.2.2.2.2.2 _ h.2.2.2.1.1)

/-- These are the only two angular minimizers at coexistence. -/
theorem Wells.only (h : Wells q s θ φ) (ha : AngleBest q s α) : α = θ ∨ α = φ := by
  obtain ⟨hs,hl,hr,hθ,hφ⟩ := h
  have h₀ := weight_strict hθ.1 hφ.1 (hl.trans hr)
  rcases lt_trichotomy α θ with h|h|h
  · exact (no_three hs ha.scaled hθ.scaled hφ.scaled (weight_strict ha.1 hθ.1 h) h₀).elim
  · exact Or.inl h
  rcases lt_trichotomy α φ with k|k|k
  · exact (no_three hs hθ.scaled ha.scaled hφ.scaled (weight_strict hθ.1 ha.1 h)
      (weight_strict ha.1 hφ.1 k)).elim
  · exact Or.inr k
  exact (no_three hs hθ.scaled hφ.scaled ha.scaled h₀ (weight_strict hφ.1 ha.1 k)).elim

/-- Every angle strictly between the wells is strictly above the barrier baseline. -/
theorem Wells.barrier (h : Wells q s θ φ) (ha : α ∈ Set.Ioo θ φ) :
    effectivePotential q θ s < effectivePotential q α s := by
  have hθ := h.2.2.2.1
  have hφ := h.2.2.2.2
  have ht : α ∈ Set.Icc (0:ℝ) π :=
    ⟨hθ.1.1.trans ha.1.le,ha.2.le.trans hφ.1.2⟩
  apply lt_of_le_of_ne (hθ.2 α ht)
  intro he
  have hb : AngleBest q s α := ⟨ht,fun β hβ => he.symm.trans_le (hθ.2 β hβ)⟩
  exact (h.only hb).elim ha.1.ne' ha.2.ne

/-- Existence and uniqueness of the angular switching parameter for every q. -/
theorem polar_transition (hq : 3 ≤ q) : ∃! s, ∃ θ φ, Wells q s θ φ := by
  obtain ⟨s,h,hu⟩ := transition hq
  refine ⟨s,h.wells,?_⟩
  rintro t ⟨θ,φ,hc⟩
  exact hu _ hc.crossing

/-- The angular switch in Figure 2 rounds to 0.4341. -/
theorem figure_two : ∃ s ∈ Set.Ioo (8681/20000:ℝ) (4341/10000),
    ∃ θ φ, Wells 3 s θ φ := by
  obtain ⟨s,h⟩ := crossing_exists (q := 3) le_rfl
  exact ⟨s,rounded h,h.wells⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
