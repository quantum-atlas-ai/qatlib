/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle.Crossing
public import Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle.Projection

@[expose] public section

/-!
# Lifting a sign subdivision

Given a subdivision containing the derivative and values at all its
breakpoints, insert a polynomial while keeping both endpoint ties.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle

open Set

variable {ι : Type} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ → ℝ}
  {p q : ι} {a b c d : ℝ}

private theorem insert_point {x y : ℝ} (h : Agree s f g x y) (j : Same (f p x) (g p y)) :
    Agree (insert p s) f g x y := by
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact j
  exact h _ hi

private theorem insert_open (h : Across (Agree s f g) a b c d)
    (j : Across (fun x y => Same (f p x) (g p y)) a b c d) :
    Across (Agree (insert p s) f g) a b c d :=
  fun x hx y hy => insert_point (h x hx y hy) (j x hx y hy)

/-- Insert a test into one elementary pair of cells. -/
theorem insert_cell (ab : a < b) (cd : c < d)
    (l : Agree (insert p s) f g a c) (r : Agree (insert p s) f g b d)
    (h : Across (Agree s f g) a b c d) (i : Crossing (f p) (g p) a b c d) :
    Aligned (insert p s) f g a b c d := by
  rcases i with j|⟨x,hx,y,hy,hf,hg,hn,u,v⟩
  · exact .one ab cd l r (insert_open h j)
  have z := insert_point (p := p) (h x hx y hy) (Same.zero hf hg)
  refine .join ⟨p, Finset.mem_insert_self _ _, hf, a, hn⟩
    (.one hx.1 hy.1 l z (insert_open ?_ u)) (.one hx.2 hy.2 z r (insert_open ?_ v))
  · exact fun w hw t ht => h w ⟨hw.1,hw.2.trans hx.2⟩ t ⟨ht.1,ht.2.trans hy.2⟩
  exact fun w hw t ht => h w ⟨hx.1.trans hw.1,hw.2⟩ t ⟨hy.1.trans ht.1,ht.2⟩

/-- Reinsert one differentiable function. The derivative is retained
during this step, then any auxiliary tests may be projected away. -/
theorem insert_test {t : Finset ι}
    (h : Cells (Agree s f g) (fun x y => Marked s f x y ∧ Agree t f g x y) a b c d)
    (hf : Differentiable ℝ (f p)) (hg : Differentiable ℝ (g p))
    (hq : q ∈ s) (df : f q = deriv (f p)) (dg : g q = deriv (g p))
    (at_cut : ∀ x y, Agree t f g x y → Marked s f x y → Same (f p x) (g p y))
    (l : Same (f p a) (g p c)) (r : Same (f p b) (g p d)) :
    Aligned (insert p s) f g a b c d := by
  induction h with
  | one ab cd hl hr e =>
    apply insert_cell ab cd (insert_point hl l) (insert_point hr r) e
    apply crossing ab cd hf hg l r
    intro x hx y hy
    rw [← df, ← dg]
    exact e x hx y hy _ hq
  | join k _ _ il ir =>
    have z := at_cut _ _ k.2 k.1
    obtain ⟨i, hi, k'⟩ := k.1
    exact .join ⟨i, Finset.mem_insert_of_mem hi, k'⟩ (il l z) (ir z r)

end Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle
