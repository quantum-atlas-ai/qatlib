/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Coordinates
public import Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle.Logic

@[expose] public section

/-!
# Eliminating all phase variables on a finite unit cube
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open ExactAngle Polynomial Set
open scoped Classical

variable {ι R : Type} [CommRing R]
variable {F : (R →+* ℝ) → (ι → ℝ) → Prop}

/-- A uniform comparison formula when the free real coordinates
are supplied by arbitrary ring elements. This condition is stable
under adjoining formal variables. -/
def Uniform (F : (R →+* ℝ) → (ι → ℝ) → Prop) : Prop :=
  ∀ {S : Type} [CommRing S] (a : R →+* S) (x : ι → S),
    Decided fun v : S →+* ℝ => F (v.comp a) (fun i => v (x i))

private theorem replace_at {S : Type} [CommRing S] (v : S →+* ℝ)
    (x : ι → S) (i : ι) (z : ℝ) (j : ι) :
    eval₂RingHom v z (if j = i then (X : S[X]) else C (x j)) =
      if j = i then z else v (x j) := by
  split <;> simp

private theorem partial_projection (h : Uniform F) (s : Finset ι)
    {S : Type} [CommRing S] (a : R →+* S) (x : ι → S) :
    Decided (fun v : S →+* ℝ => ∃ y : ι → ℝ, Cube y ∧
      F (v.comp a) (fun i => if i ∈ s then y i else v (x i))) := by
  induction s using Finset.induction_on generalizing S with
  | empty =>
    refine (h a x).congr fun v => ?_
    simp only [Finset.notMem_empty,↓reduceIte]
    exact ⟨fun hv => ⟨0,fun _ => ⟨le_rfl,zero_le_one⟩,hv⟩,fun ⟨_,_,hv⟩ => hv⟩
  | @insert i s hi ih =>
    have ht := ih (C.comp a) (fun j => if j = i then X else C (x j))
    refine ht.exists_unit.congr fun v => ?_
    have he (z : ℝ) : (eval₂RingHom v z).comp (C.comp a) = v.comp a := by
      ext r
      simp
    simp only [he,replace_at]
    constructor
    · rintro ⟨z,hz,y,hy,hf⟩
      let w : ι → ℝ := fun j => if j = i then z else y j
      have hw : Cube w := by
        intro j
        unfold w
        split
        · exact hz
        exact hy _
      have heq :
          (fun j => if j ∈ insert i s then w j else v (x j)) =
          (fun j => if j ∈ s then y j else if j = i then z else v (x j)) := by
        funext j
        by_cases e : j = i
        · simp [e,hi,w]
        simp [e,w]
      exact ⟨w,hw,heq.symm ▸ hf⟩
    rintro ⟨y,hy,hf⟩
    refine ⟨y i,hy i,y,hy,?_⟩
    have heq :
        (fun j => if j ∈ s then y j else if j = i then y i else v (x j)) =
        (fun j => if j ∈ insert i s then y j else v (x j)) := by
      funext j
      by_cases e : j = i <;> simp [e]
    rw [heq]
    exact hf

/-- Eliminate every coordinate in an arbitrary finite product of
closed unit intervals. The resulting finite sign family is fixed
before any real input parameters are known. -/
theorem exists_cube [Fintype ι] (h : Uniform F) :
    Decided (fun v : R →+* ℝ => ∃ x, Cube x ∧ F v x) := by
  apply (partial_projection h Finset.univ (RingHom.id R) 0).congr
  intro v
  simp

/-- Universal quantification over the same cube also gives a fixed
sign table. -/
theorem forall_cube [Fintype ι] (h : Uniform F) :
    Decided (fun v : R →+* ℝ => ∀ x, Cube x → F v x) := by
  have hn : Uniform (fun v x => ¬ F v x) := fun a x => (h a x).neg
  exact (exists_cube (F := fun v x => ¬ F v x) @hn).neg.congr fun _ => by simp

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
