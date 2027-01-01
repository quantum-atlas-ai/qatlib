/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Arguments7
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Logs7
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The actual action in Eq. (26) for q = 7
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real Triple

/-- Combining the directed rational bounds at the two contacts. -/
theorem estimate7 {a b : ℝ} (ha : Encloses a 0.01160430589894 0.01160430589898)
    (hb : Encloses b 0.8452007462534 0.84520074625344) :
    answer (39/19) a b ∈ Set.Ioo (0.700881579:ℝ) 0.70088158 := by
  obtain ⟨_,_,_,_,hra,hrb,_⟩ := radii7 ha hb
  obtain ⟨hx,hy⟩ := arguments7 ha hb
  have h₁ := firstLog7 hx
  have h₂ := secondLog7 hy
  unfold answer
  constructor <;> linarith only [hra.1,hra.2,hrb.1,hrb.2,h₁.1,h₁.2,h₂.1,h₂.2]

/-- Strict bounds for the integral of the physical phase at coexistence for q = 7. -/
theorem action7 {s θ φ : ℝ} (h : Wells 7 s θ φ) :
    instantonAction 7 s θ φ ∈ Set.Ioo (0.700881579:ℝ) 0.70088158 := by
  have hq : 3 ≤ 7 := by decide
  obtain ⟨d,⟨hd,he⟩,_⟩ := positive_root hq
  have hv := exact_value hq h hd he
  push_cast at hv
  rw [hv]
  have hε : epsilon 7 = (1/19) := by norm_num [epsilon]
  rw [hε] at he ⊢
  obtain ⟨ha,hb⟩ := weights7 (shift7 hd he)
  rw [exactValue,show (2:ℝ)+(1/19) = (39/19) by norm_num]
  exact estimate7 ha hb

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
