/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Levels
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A min-max upper bound using one or two trial directions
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

/-- The shifted physical form controls the sign of the original excess energy. -/
theorem negative_excess (hs : s < 1) (hm : 0 < total n F)
    (hu : form n s β F ≤ L*total n F) (hv : L < value q n s β) :
    Inertia.excess (bushHLam n 1 s) (eigen q n s) (vector n F) < 0 := by
  have ht := hu.trans_lt (mul_lt_mul_of_pos_right hv hm)
  rw [form_eq hs,value,add_mul,add_lt_add_iff_right,div_mul_eq_mul_div,
    div_lt_div_iff_of_pos_right (core_pos n)] at ht
  rw [Inertia.excess,Inertia.mass,vector_total]
  linarith only [ht]

/-- A bound on the Rayleigh quotient of each trial combination controls
the corresponding physical ordered level. No normalization or exact
orthogonality of the two trial columns is required. -/
theorem test (hs : s < 1) (F G : ℕ → ℝ × ℝ)
    (h : ∀ a b, Mode q a b → 0 < total n (a • F+b • G) ∧
      form n s β (a • F+b • G) ≤ L*total n (a • F+b • G)) :
    value q n s β ≤ L := by
  by_contra! hv
  have ht (a b : ℝ) (hm : Mode q a b) :=
    negative_excess hs (h a b hm).1 (h a b hm).2 hv
  cases q with
  | false =>
    have he := Inertia.first_lt (ground_min n s) ⟨_,ht _ _ (first_mode _)⟩
    simp [eigen] at he
  | true =>
    have hx : ∀ v : Site n → ℝ, ∃ x, v ⬝ᵥ x = 0 ∧
        Inertia.excess (bushHLam n 1 s) (eigen true n s) x < 0 := by
      intro v
      obtain ⟨a,b,hm,he⟩ := plane (v ⬝ᵥ vector n F) (v ⬝ᵥ vector n G)
      refine ⟨_,?_,ht _ _ hm⟩
      rw [vector_linear,dotProduct_add,dotProduct_smul,dotProduct_smul]
      exact he
    have he := Inertia.second_lt (bushHLam_isHermitian n 1 s) (size n) (ground_min n s) hx
    change _+bushLamGapAt n 1 s < _ at he
    rw [gap_eq] at he
    exact lt_irrefl _ he

/-- It suffices to compare energies with a common strictly positive
lower bound on the trial norms when the proposed level is nonnegative. -/
theorem test_scale (hs : s < 1) (hμ : 0 < μ) (hL : 0 ≤ L) (F G : ℕ → ℝ × ℝ)
    (h : ∀ a b, Mode q a b → μ ≤ total n (a • F+b • G) ∧
      form n s β (a • F+b • G) ≤ L*μ) :
    value q n s β ≤ L := by
  apply test hs F G
  intro a b hm
  obtain ⟨hl,hu⟩ := h a b hm
  exact ⟨hμ.trans_le hl,hu.trans (mul_le_mul_of_nonneg_left hl hL)⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
