/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Project
public import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Finite sign records as exact real output codes
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open ExactAngle Polynomial
open scoped Classical

variable {R K : Type} [CommRing R]

/-- A finite number of univariate tests and one Boolean table
on their sign vectors. This representation has no real input data. -/
abbrev Record (R : Type) [CommRing R] :=
  Σ n : ℕ, (Fin n → R[X]) × ((Fin n → Ordering) → Bool)

/-- Interpret the code over a given specialization. The sign tests
run only on the candidate point in the closed unit interval. -/
def Accepts (r : Record R) (v : R →+* ℝ) (z : ℝ) :=
  z ∈ Set.Icc (0 : ℝ) 1 ∧
    r.2.2 (fun i => direction (eval₂RingHom v z (r.2.1 i))) = true

/-- Replace the coefficients of a finite record, retaining every
test and every answer including all zero-sign branches. -/
def specialize {A : Type} [CommRing A] (f : R →+* A) (r : Record R) : Record A :=
  ⟨r.1,(fun i => (r.2.1 i).map f),r.2.2⟩

/-- Specialization of the coefficients has exactly the semantics
of composing the evaluation homomorphisms. -/
theorem accepts_map {A : Type} [CommRing A] (r : Record R)
    (f : R →+* A) (g : A →+* ℝ) (z : ℝ) :
    Accepts (specialize f r) g z ↔ Accepts r (g.comp f) z := by
  have he (i : Fin r.1) :
      eval₂RingHom g z ((r.2.1 i).map f) = eval₂RingHom (g.comp f) z (r.2.1 i) := by
    exact eval₂_map f g z
  simp only [Accepts,specialize,he]

/-- Every fixed finite sign decision on a polynomial ring has an
equivalent Boolean table indexed by the signs of a fixed list. -/
theorem tabulate {F : (R[X] →+* ℝ) → Prop} (h : Decided F) :
    ∃ r : Record R, ∀ (v : R →+* ℝ) (z : ℝ), Accepts r v z ↔
      z ∈ Set.Icc (0:ℝ) 1 ∧ F (eval₂RingHom v z) := by
  have hd (b : Bool) : Decided (fun v => b = true ↔ F v) := by
    cases b
    · exact h.neg.congr fun v => by simp
    exact h.congr fun v => by simp
  obtain ⟨s,t,ht⟩ := lookup hd
  let e := Fintype.equivFin s
  let r : Record R := ⟨Fintype.card s,fun i => (e.symm i).val,fun f => t (f ∘ e)⟩
  refine ⟨r,fun v z => ?_⟩
  let u := eval₂RingHom v z
  have hr : t (observations s u) = true ↔ F u :=
    ht u ⟨decide (F u),by simp⟩
  have he : (fun i => direction (u (e.symm i).val)) ∘ e = observations s u := by
    funext j
    simp only [Function.comp_apply,Equiv.symm_apply_apply,observations]
  exact and_congr Iff.rfl (by
    change t ((fun i => direction (u (e.symm i).val)) ∘ e) = true ↔ F u
    rw [he]
    exact hr)

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
