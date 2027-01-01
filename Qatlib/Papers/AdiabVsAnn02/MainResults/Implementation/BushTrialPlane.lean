/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A variational direction can be selected without a loss of index

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}
open Matrix

/-- Any admissible combination of two controlled columns is again controlled. -/
theorem SmoothSpin.combo (h : SmoothSpin I U) (g : SmoothSpin I V)
    (hm : ∀ᶠ n in atTop, Mode q (X n) (Y n)) :
    SmoothSpin I (fun n => X n • U n+Y n • V n) := by
  constructor
  · apply (h.mass.add g.mass).le
    filter_upwards [hm] with n hn i _
    exact ⟨sq_nonneg _,mode_entry hn _ _⟩
  apply (h.edges.add g.edges).le
  filter_upwards [hm] with n hn i hi
  have ht := (stiffness_bounds hi).1
  refine ⟨mul_nonneg ht (sq_nonneg _),?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_add_comm,← mul_sub,← mul_add]
  exact mul_le_mul_of_nonneg_left (mode_entry hn _ _) ht

/-- One Rayleigh direction has energy at least the selected physical level
times its mass. The plane may depend on the spin size and may even be singular. -/
theorem physical_direction (hs : s < 1) (n : ℕ) (q : Bool) (β : ℝ)
    (u v : ℕ → ℝ × ℝ) :
    ∃ a b, Mode q a b ∧
      value q n s β*total n (a • u+b • v) ≤ form n s β (a • u+b • v) := by
  by_contra! hh
  have ht (a b : ℝ) (ha : Mode q a b) :
      Inertia.excess (bushHLam n 1 s) (eigen q n s) (vector n (a • u+b • v)) < 0 := by
    have he := hh a b ha
    rw [form_eq hs,value,add_mul,add_lt_add_iff_right,div_mul_eq_mul_div,
      div_lt_div_iff_of_pos_right (core_pos n)] at he
    rw [Inertia.excess,Inertia.mass,vector_total]
    linarith only [he]
  cases q with
  | false =>
    have he := Inertia.first_lt (ground_min n s) ⟨_,ht _ _ (first_mode _)⟩
    simp [eigen] at he
  | true =>
    have hx : ∀ z : Site n → ℝ, ∃ x, z ⬝ᵥ x = 0 ∧
        Inertia.excess (bushHLam n 1 s) (eigen true n s) x < 0 := by
      intro z
      obtain ⟨a,b,hm,he⟩ := plane (z ⬝ᵥ vector n u) (z ⬝ᵥ vector n v)
      refine ⟨_,?_,ht _ _ hm⟩
      rw [vector_linear,dotProduct_add,dotProduct_smul,dotProduct_smul]
      exact he
    have he := Inertia.second_lt (bushHLam_isHermitian n 1 s) (size n) (ground_min n s) hx
    change _+bushLamGapAt n 1 s < _ at he
    rw [gap_eq] at he
    exact lt_irrefl _ he

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
