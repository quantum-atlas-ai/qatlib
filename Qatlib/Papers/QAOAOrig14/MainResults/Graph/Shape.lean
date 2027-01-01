/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Region
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Quotient

@[expose] public section

/-!
# A finite catalogue of marked graphs, up to isomorphism

The ambient vertex labels and graph size disappear. Finite marked
edge sets on at most q wires suffice. Including unused shapes in the
catalogue does not affect the weighted sum in Eq. (25).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V : Type} [DecidableEq V] {p : ℕ} {u v : V}

namespace Graph

variable {q : ℕ}


/-- A marked graph on a consecutive register of size at most q. -/
abbrev Shape (q : ℕ) := Σ j : Fin (q+1),
  Finset (Sym2 (Fin j.val)) × Sym2 (Fin j.val)

/-- The classical relabeling test on marked graphs. -/
def sameShape (x y : Shape q) :=
  ∃ e : Fin x.1.val ≃ Fin y.1.val,
    x.2.1.image (Sym2.map e) = y.2.1 ∧ Sym2.map e x.2.2 = y.2.2

/-- A marked shape is identified only under a bijective relabeling
preserving the full edge set and the marked unordered pair. -/
def shapeSetoid (q : ℕ) : Setoid (Shape q) where
  r := sameShape
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · intro x
      refine ⟨Equiv.refl _,?_,?_⟩ <;> simp
    · rintro x y ⟨e,h,k⟩
      refine ⟨e.symm,?_,?_⟩
      · rw [← h,Finset.image_image]
        have he : Sym2.map e.symm ∘ Sym2.map e = id := by
          funext z
          induction z using Sym2.inductionOn with
          | _ a b => simp
        rw [he,Finset.image_id]
      · rw [← k]
        generalize x.2.2 = z
        induction z using Sym2.inductionOn with
        | _ a b => simp
    · rintro x y z ⟨e,h,k⟩ ⟨f,hf,kf⟩
      have he : Sym2.map f ∘ Sym2.map e = Sym2.map (e.trans f) := by
        funext a
        induction a using Sym2.inductionOn with
        | _ i j => rfl
      refine ⟨e.trans f,?_,?_⟩
      · rw [← hf,← h,Finset.image_image,he]
      · rw [← kf,← k,← he]
        rfl

/-- True isomorphism types for the sum over edge-centered subgraphs. -/
abbrev Kind (q : ℕ) := Quotient (shapeSetoid q)

/-- Finiteness depends only on the width bound, not the number of
vertices or edges in the problem instance. -/
theorem finite_shapes (q : ℕ) : Finite (Kind q) := by
  infer_instance

/-- The expected local edge contribution on the small register. -/
def evalShape (β γ : Fin p → ℝ) (x : Shape q) : ℝ :=
  (value β γ x.2.1 x.2.2).re

/-- Readout is invariant under simultaneous transport of the cost and
the marked edge by a wire permutation. -/
theorem same_value (β γ : Fin p → ℝ) {x y : Shape q} (h : sameShape x y) :
    evalShape β γ x = evalShape β γ y := by
  obtain ⟨e,h,k⟩ := h
  let b : Fin x.1.val ≃ (↥(Finset.univ : Finset (Fin y.1.val))) :=
    { toFun := fun i => ⟨e i,Finset.mem_univ _⟩
      invFun := fun i => e.symm i.val
      left_inv := fun i => e.symm_apply_apply i
      right_inv := fun i => Subtype.ext (e.apply_symm_apply _) }
  unfold evalShape
  rw [← value_place b,← h,← k]
  rfl

/-- The common value of all representatives of one marked type. -/
def evalKind (β γ : Fin p → ℝ) : Kind q → ℝ :=
  Quotient.lift (evalShape β γ) (fun _ _ h => same_value β γ h)

end Graph

end Qatlib.Papers.QAOAOrig14.MainResults
