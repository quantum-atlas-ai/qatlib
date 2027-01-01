/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.Chart
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# An exact cover of the closed three-dimensional chart

Each split transforms a homogeneous pair by two nonnegative integer maps.
The cover includes the boundary, so no density or limiting argument is
required for an angle with a zero sine or cosine.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric

/-- Compose a window with the lower half of the compact coordinate. -/
def left (w : Window) : Window := ⟨2*w.a,w.a+w.b,2*w.c,w.c+w.d⟩

/-- Compose a window with the upper half of the compact coordinate. -/
def right (w : Window) : Window := ⟨w.a+w.b,2*w.b,w.c+w.d,2*w.d⟩

/-- Strict positivity for all points of one transformed chart. -/
def Positive (σ ρ : ℤ) (k : Cell) :=
  ∀ p : Coordinates, Admissible p → 0 < homogeneous σ ρ (image k p)

/-- A successful packed coefficient test proves positivity on a whole cell. -/
theorem leaf {σ ρ : ℤ} {k : Cell} (d : ℕ)
    (ht : accepts d (Form.determinant σ ρ k) = true) : Positive σ ρ k := by
  intro p hp
  rw [← Form.determinant_value]
  exact positive_of_accepts _ _ ht hp

private theorem splitPair {x y : ℝ} {P : ℝ → ℝ → Prop}
    (h : 0 ≤ x ∧ 0 ≤ y ∧ 0 < x+y)
    (hl : ∀ a b, (0 ≤ a ∧ 0 ≤ b ∧ 0 < a+b) → P (2*a+b) b)
    (hr : ∀ a b, (0 ≤ a ∧ 0 ≤ b ∧ 0 < a+b) → P a (a+2*b)) : P x y := by
  obtain ⟨hx,hy,hs⟩ := h
  rcases le_total y x with h | h
  · have hv := hl ((x-y)/2) y ⟨by linarith,hy,by linarith⟩
    rwa [show 2*((x-y)/2)+y = x by ring] at hv
  · have hv := hr x ((y-x)/2) ⟨hx,by linarith,by linarith⟩
    rwa [show x+2*((y-x)/2) = y by ring] at hv

/-- Positivity on both halves of the x coordinate implies positivity on the entire window. -/
theorem splitX {σ ρ : ℤ} {k : Cell}
    (hl : Positive σ ρ {k with x := left k.x})
    (hr : Positive σ ρ {k with x := right k.x}) : Positive σ ρ k := by
  intro p hp
  let P := fun x y => 0 < homogeneous σ ρ (image k {p with x₀ := x, x₁ := y})
  refine splitPair (P := P) hp.1 ?_ ?_
  · intro x y hx
    have he : image k {p with x₀ := 2*x+y, x₁ := y} =
        image {k with x := left k.x} {p with x₀ := x, x₁ := y} := by
      unfold image
      congr 1 <;> simp [left] <;> ring
    unfold P
    rw [he]
    exact hl _ ⟨hx,hp.2⟩
  · intro x y hx
    have he : image k {p with x₀ := x, x₁ := x+2*y} =
        image {k with x := right k.x} {p with x₀ := x, x₁ := y} := by
      unfold image
      congr 1 <;> simp [right] <;> ring
    unfold P
    rw [he]
    exact hr _ ⟨hx,hp.2⟩

/-- Positivity on both halves of the y coordinate implies positivity on the entire window. -/
theorem splitY {σ ρ : ℤ} {k : Cell}
    (hl : Positive σ ρ {k with y := left k.y})
    (hr : Positive σ ρ {k with y := right k.y}) : Positive σ ρ k := by
  intro p hp
  let P := fun x y => 0 < homogeneous σ ρ (image k {p with y₀ := x, y₁ := y})
  refine splitPair (P := P) hp.2.1 ?_ ?_
  · intro x y hx
    have he : image k {p with y₀ := 2*x+y, y₁ := y} =
        image {k with y := left k.y} {p with y₀ := x, y₁ := y} := by
      unfold image
      congr 1 <;> simp [left] <;> ring
    unfold P
    rw [he]
    exact hl _ ⟨hp.1,hx,hp.2.2⟩
  · intro x y hx
    have he : image k {p with y₀ := x, y₁ := x+2*y} =
        image {k with y := right k.y} {p with y₀ := x, y₁ := y} := by
      unfold image
      congr 1 <;> simp [right] <;> ring
    unfold P
    rw [he]
    exact hr _ ⟨hp.1,hx,hp.2.2⟩

/-- Positivity on both halves of the z coordinate implies positivity on the entire window. -/
theorem splitZ {σ ρ : ℤ} {k : Cell}
    (hl : Positive σ ρ {k with z := left k.z})
    (hr : Positive σ ρ {k with z := right k.z}) : Positive σ ρ k := by
  intro p hp
  let P := fun x y => 0 < homogeneous σ ρ (image k {p with z₀ := x, z₁ := y})
  refine splitPair (P := P) hp.2.2 ?_ ?_
  · intro x y hx
    have he : image k {p with z₀ := 2*x+y, z₁ := y} =
        image {k with z := left k.z} {p with z₀ := x, z₁ := y} := by
      unfold image
      congr 1 <;> simp [left] <;> ring
    unfold P
    rw [he]
    exact hl _ ⟨hp.1,hp.2.1,hx⟩
  · intro x y hx
    have he : image k {p with z₀ := x, z₁ := x+2*y} =
        image {k with z := right k.z} {p with z₀ := x, z₁ := y} := by
      unfold image
      congr 1 <;> simp [right] <;> ring
    unfold P
    rw [he]
    exact hr _ ⟨hp.1,hp.2.1,hx⟩

/-- The initial window is the identity on all six coordinates. -/
theorem original_chart {σ ρ : ℤ} (h : Positive σ ρ entire)
    {p : Coordinates} (hp : Admissible p) : 0 < homogeneous σ ρ p := by
  have he : image entire p = p := by simp [image,entire,whole]
  exact he ▸ h p hp

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric
