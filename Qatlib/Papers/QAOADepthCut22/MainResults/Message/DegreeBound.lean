/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.DegreeProgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-degree work and table sizes

Keep D explicit. Only the powering term involves its bit length.
Fourier or asymptotic approximations are not used. The two message
arrays, the mixer table and the two trigonometric arrays have the same
address type.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


namespace Loops

private theorem expandCost (p D : ℕ) :
    degreeCost p D =
      8*p*(4^p)^2 + 8*(4^p)^2 + 10*p*4^p + 14*4^p + 1 + 4*p*digits D*4^p := by
  unfold degreeCost stepCost outputCost
  ring

theorem degreeCost_le (hp : 0 < p) (D : ℕ) :
    degreeCost p D ≤ 41*p*16^p + 4*p*digits D*4^p := by
  have h₁ : 1 ≤ 4^p := show (0:ℕ) < 4^p by positivity
  have h₂ : 4^p ≤ (4^p)^2 := by simpa using Nat.pow_le_pow_right h₁ (show 1 ≤ 2 by decide)
  have h₃ : (4^p)^2 ≤ p*(4^p)^2 := Nat.le_mul_of_pos_left _ hp
  have h₄ : p*4^p ≤ p*(4^p)^2 := Nat.mul_le_mul_left _ h₂
  have he : (16:ℕ)^p = (4^p)^2 := by
    rw [← pow_mul,mul_comm, pow_mul];rfl
  rw [expandCost,he]
  linarith only [h₁,h₂,h₃,h₄]

/-- O(p 16^p) at fixed degree. The stronger bound keeps log D
only on the single-table term. -/
theorem degree_bound (β γ : Fin p → ℝ) (D : ℕ) (hp : 0 < p) :
    (degreeProgram β γ D).1 = nuPF β γ D ∧
    (degreeProgram β γ D).2 ≤ 41*p*16^p + 4*p*digits D*4^p ∧
    (degreeProgram β γ D).2 ≤ (41+4*digits D)*p*16^p := by
  rw [degreeProgram_spec]
  have ht := degreeCost_le hp D
  refine ⟨rfl,ht,ht.trans ?_⟩
  have hl := Nat.mul_le_mul_left (4*p*digits D) (Nat.pow_le_pow_left (show 4 ≤ 16 by decide) p)
  linarith only [hl]

/-- Address spaces for the actual persistent numerical tables. -/
abbrev DegreeAddress (p : ℕ) :=
  (Bool × Bits p) ⊕ Bits p ⊕ (Bool × Bits p)

theorem degree_capacity (p : ℕ) : Fintype.card (DegreeAddress p) = 10 * 4^p := by
  simp only [DegreeAddress,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,count p]
  ring

end Loops

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
