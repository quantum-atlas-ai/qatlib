/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Template
public import Mathlib.RingTheory.Algebraic.Defs

@[expose] public section

/-!
# Why a singleton sign record specifies a real algebraic coordinate
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open ExactAngle Polynomial Set
open scoped Classical

private theorem cut_or_neighbour {ι : Type} {s : Finset ι} {f g : ι → ℝ → ℝ}
    {a b c d x : ℝ} (h : Aligned s f g a b c d) (hx : x ∈ Ioo a b) :
    Marked s f x x ∨ ∃ y ∈ Ioo a b, y ≠ x ∧ Agree s f f x y := by
  induction h with
  | @one a b c d _ cd _ _ h =>
    obtain ⟨y,hy⟩ := exists_between hx.1
    obtain ⟨z,hz⟩ := exists_between cd
    have hy' : y ∈ Ioo a b := ⟨hy.1,hy.2.trans hx.2⟩
    exact Or.inr ⟨y,hy',hy.2.ne,fun i hi =>
      (h x hx z hz i hi).trans (h y hy' z hz i hi).symm⟩
  | @join a b c d y z mark l r hl hr =>
    rcases lt_trichotomy x y with h|rfl|h
    · rcases hl ⟨hx.1,h⟩ with hm|⟨t,ht,hne,he⟩
      · exact Or.inl hm
      exact Or.inr ⟨t,⟨ht.1,ht.2.trans r.ordered.1⟩,hne,he⟩
    · exact Or.inl mark
    rcases hr ⟨h,hx.2⟩ with hm|⟨t,ht,hne,he⟩
    · exact Or.inl hm
    exact Or.inr ⟨t,⟨l.ordered.1.trans ht.1,ht.2⟩,hne,he⟩

/-- A uniquely accepted interior point is a zero of an actual
nonzero rational test polynomial in the emitted record. This
covers repeated roots and tests that vanish identically. -/
theorem interior_root {r : Record ℚ} {x : ℝ} (h : Denotes r x)
    (hu : ∀ y, Denotes r y → y = x) (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ j, r.2.1 j ≠ 0 ∧ eval₂RingHom (algebraMap ℚ ℝ) x (r.2.1 j) = 0 := by
  let s := Finset.univ.image r.2.1
  let v := algebraMap ℚ ℝ
  obtain ⟨_,ht⟩ := chart s
  have hm := ht v v (fun _ _ => Same.refl _)
  rcases cut_or_neighbour hm hx with mark|⟨y,hy,hne,he⟩
  · obtain ⟨f,hf,h₀,w,hw⟩ := mark
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
    refine ⟨j,fun e => hw ?_,?_⟩
    · rw [← at_lift,e,map_zero]
    exact (at_lift v x _).trans h₀
  have heq : (fun i => direction (eval₂RingHom v x (r.2.1 i))) =
      (fun i => direction (eval₂RingHom v y (r.2.1 i))) := by
    funext i
    apply direction_eq.mpr
    rw [at_lift,at_lift]
    exact he _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hs := h.2
  change r.2.2 (fun i => direction (eval₂RingHom v x (r.2.1 i))) = true at hs
  rw [heq] at hs
  exact (hne (hu y ⟨⟨hy.1.le,hy.2.le⟩,hs⟩)).elim

/-- A singleton record represents a real algebraic number. At the
endpoints the rational equations X = 0 and X − 1 = 0 suffice. -/
theorem singleton_algebraic {r : Record ℚ} {x : ℝ} (h : Denotes r x)
    (hu : ∀ y, Denotes r y → y = x) : IsAlgebraic ℚ x := by
  rcases h.1.1.eq_or_lt with e|hl
  · exact ⟨X,X_ne_zero,by rw [aeval_X,← e]⟩
  rcases h.1.2.eq_or_lt with e|hr
  · exact ⟨X-C 1,X_sub_C_ne_zero 1,by simp [e]⟩
  obtain ⟨j,h₀,hj⟩ := interior_root h hu ⟨hl,hr⟩
  exact ⟨_,h₀,hj⟩

/-- Every coordinate of the exact answer has a rational algebraic
description. The angles themselves are interpreted by the phase decoder. -/
theorem output_algebraic {K : Type} [Fintype K] {p : ℕ}
    (P : K → MvPolynomial (Coord p) ℚ) (w : K → ℕ) (i : Coord p) {x : ℝ}
    (h : Denotes (output P w i) x) : IsAlgebraic ℚ x :=
  singleton_algebraic h fun _ hy => (output_unique P w i).unique hy h

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
