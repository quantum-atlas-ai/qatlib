/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle.Cells
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Data.Finset.Basic

@[expose] public section

/-!
# Discarding auxiliary sign tests

The extra remainders used to compare values at roots may introduce their
own breakpoints. Continuity removes each such breakpoint when projecting
to a smaller family, including the case of a zero polynomial.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle

open Set

variable {ι : Type} {s : Finset ι} {f g : ι → ℝ → ℝ}

/-- Matching evaluations for a finite list of tests. -/
def Agree (s : Finset ι) (f g : ι → ℝ → ℝ) (x y : ℝ) : Prop :=
  ∀ i ∈ s, Same (f i x) (g i y)

/-- An internal cut is backed by a nontrivial zero on the first axis. -/
def Marked (s : Finset ι) (f : ι → ℝ → ℝ) (x _y : ℝ) : Prop :=
  ∃ i ∈ s, f i x = 0 ∧ ∃ w, f i w ≠ 0

/-- Subdivisions of two intervals matching a finite collection of signs. -/
abbrev Aligned (s : Finset ι) (f g : ι → ℝ → ℝ) :=
  Cells (Agree s f g) (Marked s f)

private theorem close_sign {a b r u : ℝ} {q : ℝ → ℝ} (hq : Continuous q)
    (ab : a < b) (hr : r ∈ Icc a b) (hn : q r ≠ 0)
    (hs : ∀ z ∈ Ioo a b, Same (q z) u) : Same (q r) u := by
  rw [← closure_Ioo ab.ne] at hr
  rcases hn.lt_or_gt with h|h
  · obtain ⟨z, hz, hz'⟩ := mem_closure_iff.mp hr (q ⁻¹' Iio 0) (isOpen_Iio.preimage hq) h
    exact Same.neg h ((hs _ hz').1.mp hz)
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.mp hr (q ⁻¹' Ioi 0) (isOpen_Ioi.preimage hq) h
  exact Same.pos h ((hs _ hz').2.mp hz)

private theorem agree_side {a b c d r t : ℝ} (h : Across (Agree s f g) a b c d)
    (hf : ∀ i, Continuous (f i)) (ab : a < b) (cd : c < d)
    (hr : r ∈ Icc a b) (hn : ¬ Marked s f r t) (i : ι) (hi : i ∈ s) :
    (∀ x ∈ Ioo a b, Same (f i r) (f i x)) ∧ (∀ y ∈ Ioo c d, Same (f i r) (g i y)) := by
  have e (y : ℝ) (hy : y ∈ Ioo c d) : Same (f i r) (g i y) := by
    by_cases q : f i r = 0
    · obtain ⟨x, hx⟩ := exists_between ab
      refine Same.zero q ((h x hx y hy i hi).eq_zero.mp ?_)
      exact by_contra fun h' => hn ⟨i, hi, q, x, h'⟩
    exact close_sign (hf i) ab hr q fun z hz => h z hz y hy i hi
  obtain ⟨y, hy⟩ := exists_between cd
  exact ⟨fun x hx => (e y hy).trans (h x hx y hy i hi).symm, e⟩

/-- Fusing two cells across a point with no retained nontrivial zero
preserves all retained signs. -/
theorem smooth (s : Finset ι) (f g : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    Cells.Smooth (Agree s f g) (Marked s f) := by
  intro r t a b c d ar rb ct td ht hn hl hu x hx y hy i hi
  have l := agree_side hl hf ar ct (right_mem_Icc.mpr ar.le) hn i hi
  have u := agree_side hu hf rb td (left_mem_Icc.mpr rb.le) hn i hi
  have e : Same (f i r) (f i x) := by
    rcases lt_trichotomy x r with h|h|h
    · exact l.1 _ ⟨hx.1, h⟩
    · rw [h]
    exact u.1 _ ⟨h, hx.2⟩
  apply e.symm.trans
  rcases lt_trichotomy y t with h|h|h
  · exact l.2 _ ⟨hy.1, h⟩
  · exact h.symm ▸ ht i hi
  exact u.2 _ ⟨h, hy.2⟩

/-- Forget auxiliary tests without leaving any unmarked breakpoint. -/
theorem project {t : Finset ι} {a b c d : ℝ} (h : Aligned t f g a b c d)
    (hf : ∀ i, Continuous (f i)) (hs : s ⊆ t) : Aligned s f g a b c d :=
  h.project (fun _ _ e i hi => e i (hs hi)) (smooth s f g hf)

/-- At retained cuts we remember the entire earlier sign record. This
is where the signs of the remainders will be read during lifting. -/
theorem project_cuts {t : Finset ι} {a b c d : ℝ} (h : Aligned t f g a b c d)
    (hf : ∀ i, Continuous (f i)) (hs : s ⊆ t) :
    Cells (Agree s f g) (fun x y => Marked s f x y ∧ Agree t f g x y) a b c d := by
  induction h with
  | one ab cd l r i =>
    exact .one ab cd (fun j hj => l _ (hs hj)) (fun j hj => r _ (hs hj))
      fun x hx y hy j hj => i x hx y hy _ (hs hj)
  | join _ l _ il ir =>
    refine Cells.paste ?_ il ir
    intro _ _ _ _ ar rb ct td h k
    exact smooth s f g hf ar rb ct td h (fun m => k ⟨m, l.ends.2⟩)

end Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle
