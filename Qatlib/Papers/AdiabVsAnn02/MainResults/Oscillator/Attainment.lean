/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Trial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The first two physical vectors realize the variational tests
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}

private theorem self_dot {v : Site n → ℝ} (h : (∑ i, v i^2) = 1) : v ⬝ᵥ v = 1 := by
  simpa only [dotProduct,sq] using h

private theorem mode_value (n : ℕ) (s : ℝ) (h : Mode q a b) :
    a^2*eigen false n s+b^2*eigen true n s ≤ eigen q n s := by
  cases q with
  | false =>
    have hb := h.2 rfl
    have ha : a^2 = 1 := by simpa [hb] using h.1
    simp [ha,hb]
  | true =>
    linarith only [mul_le_mul_of_nonneg_left (eigen_le n s) (sq_nonneg a),
      congrArg (· * eigen true n s) h.1]

/-- Simultaneous physical eigenvectors suffice for both levels. Every
selected combination has norm one and energy below the target. -/
theorem attaining (hs : s < 1) (n : ℕ) (β : ℝ) :
    ∃ F G, ∀ (q : Bool) (a b : ℝ), Mode q a b → total n (a • F+b • G) = 1 ∧
      form n s β (a • F+b • G) ≤ value q n s β := by
  obtain ⟨v,hu,hv,ho,he,hf⟩ := pair_exists n s
  obtain ⟨F,hF⟩ := represent (ground n s)
  obtain ⟨G,hG⟩ := represent v
  have h₁ := self_dot hu.1
  have h₂ := self_dot hv
  have h₃ := (dotProduct_comm v (ground n s)).trans ho
  refine ⟨F,G,?_⟩
  intro q a b hm
  have ht : total n (a • F+b • G) = 1 := by
    rw [← vector_total,vector_linear,hF,hG]
    simp only [sq]
    change (a • ground n s+b • v) ⬝ᵥ (a • ground n s+b • v) = 1
    simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,
      h₁,h₂,h₃,ho,smul_eq_mul,mul_zero,mul_one,add_zero,zero_add]
    exact (by simpa only [sq] using hm.1)
  refine ⟨ht,?_⟩
  rw [form_eq hs,ht,vector_linear,hF,hG,value,mul_one,mul_one]
  apply add_le_add_left
  apply div_le_div_of_nonneg_right _ (core_pos _).le
  apply sub_le_sub_right
  change (a • ground n s+b • v) ⬝ᵥ (bushHLam n 1 s *ᵥ (a • ground n s+b • v)) ≤ _
  rw [mulVec_add,mulVec_smul,mulVec_smul,he,hf]
  simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,
    h₁,h₂,h₃,ho,smul_eq_mul,mul_zero,mul_one,add_zero,zero_add]
  linarith only [mode_value n s hm]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
