/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Arguments5
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Logs5
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The actual action in Eq. (26) for q = 5
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real Triple

/-- Combining the directed rational bounds at the two contacts. -/
theorem estimate5 {a b : ℝ} (ha : Encloses a 0.02126703824687 0.0212670382469)
    (hb : Encloses b 0.80419470264651 0.80419470264655) :
    answer (27/13) a b ∈ Set.Ioo (0.494610797:ℝ) 0.494610798 := by
  obtain ⟨_,_,_,_,hra,hrb,_⟩ := radii5 ha hb
  obtain ⟨hx,hy⟩ := arguments5 ha hb
  have h₁ := firstLog5 hx
  have h₂ := secondLog5 hy
  unfold answer
  constructor <;> linarith only [hra.1,hra.2,hrb.1,hrb.2,h₁.1,h₁.2,h₂.1,h₂.2]

/-- Strict bounds for the integral of the physical phase at coexistence for q = 5. -/
theorem action5 {s θ φ : ℝ} (h : Wells 5 s θ φ) :
    instantonAction 5 s θ φ ∈ Set.Ioo (0.494610797:ℝ) 0.494610798 := by
  have hq : 3 ≤ 5 := by decide
  obtain ⟨d,⟨hd,he⟩,_⟩ := positive_root hq
  have hv := exact_value hq h hd he
  push_cast at hv
  rw [hv]
  have hε : epsilon 5 = (1/13) := by norm_num [epsilon]
  rw [hε] at he ⊢
  obtain ⟨ha,hb⟩ := weights5 (shift5 hd he)
  rw [exactValue,show (2:ℝ)+(1/13) = (27/13) by norm_num]
  exact estimate5 ha hb

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
