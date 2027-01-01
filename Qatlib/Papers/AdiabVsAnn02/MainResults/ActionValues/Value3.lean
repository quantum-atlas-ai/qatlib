/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Arguments3
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Logs3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The actual action in Eq. (26) for q = 3
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues

open Real Triple

/-- Combining the directed rational bounds at the two contacts. -/
theorem estimate3 {a b : ℝ} (ha : Encloses a 0.05936958065637 0.05936958065642)
    (hb : Encloses b 0.70031094034062 0.70031094034068) :
    answer (15/7) a b ∈ Set.Ioo (0.20154645:ℝ) 0.201546451 := by
  obtain ⟨_,_,_,_,hra,hrb,_⟩ := radii3 ha hb
  obtain ⟨hx,hy⟩ := arguments3 ha hb
  have h₁ := firstLog3 hx
  have h₂ := secondLog3 hy
  unfold answer
  constructor <;> linarith only [hra.1,hra.2,hrb.1,hrb.2,h₁.1,h₁.2,h₂.1,h₂.2]

/-- Strict bounds for the integral of the physical phase at coexistence for q = 3. -/
theorem action3 {s θ φ : ℝ} (h : Wells 3 s θ φ) :
    instantonAction 3 s θ φ ∈ Set.Ioo (0.20154645:ℝ) 0.201546451 := by
  have hq : 3 ≤ 3 := by decide
  obtain ⟨d,⟨hd,he⟩,_⟩ := positive_root hq
  have hv := exact_value hq h hd he
  push_cast at hv
  rw [hv]
  have hε : epsilon 3 = (1/7) := by norm_num [epsilon]
  rw [hε] at he ⊢
  obtain ⟨ha,hb⟩ := weights3 (shift3 hd he)
  rw [exactValue,show (2:ℝ)+(1/7) = (15/7) by norm_num]
  exact estimate3 ha hb

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues
