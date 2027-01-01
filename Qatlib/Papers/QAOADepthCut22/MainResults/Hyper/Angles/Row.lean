/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Dimension
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.RowEnclosure

@[expose] public section

/-!
# A second row for the last-mixer optimization certificate

The center row with terminal mixer zero is already present in the
off-center part of the original matrix. This identifies a second
response without replaying the full path sum at new angles.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Definitions Message Real

namespace Terminal

variable {p : ℕ}

/-- The physical center row on the positive positions. -/
def row (β γ : Fin p → ℝ) (i : Fin p) := G β γ p (middle p) (left i)

private theorem away (i : Fin p) : left i ≠ middle p := by
  intro h
  exact i.isLt.ne (congrArg Fin.val h)

/-- On a zero terminal mixer only paths aligned to its left neighbor
can have nonzero weight. -/
theorem aligns (β : Fin p → ℝ) (a : Bits (p+1))
    (ha : a (left (Fin.last p)) ≠ a (middle (p+1))) :
    f (append β 0) a = 0 := by
  have e : innerLeft (Fin.last p) = middle (p+1) := rfl
  rw [paired,Fin.prod_univ_castSucc,pair,e]
  simp [append,q,ha]

/-- The center row at terminal angle zero is the last ordinary row
at the originally supplied angles. -/
theorem row_zero (β : Fin p → ℝ) (γ : Fin (p+1) → ℝ) (θ : ℝ) (i : Fin (p+1)) :
    row (append β 0) γ i =
      G (append β θ) γ (p+1) (left (Fin.last p)) (left i) := by
  obtain ⟨h,hh,he⟩ := incoming 1 β γ (p+1)
  rw [row,← binary_correlation,← binary_correlation,he,he,
    independent β θ h hh (away _) (away _)]
  unfold Hyper.moment
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a (left (Fin.last p)) = a (middle (p+1))
  · rw [ha]
  · rw [aligns β a ha,zero_mul,zero_mul,zero_mul]

/-- Harmonic reconstruction restricted to the positive half. -/
theorem row_eq (β : Fin p → ℝ) (γ : Fin (p+1) → ℝ) (θ : ℝ) (i : Fin (p+1)) :
    row (append β θ) γ i =
      (Real.cos (2*θ) : ℂ) * row (append β 0) γ i +
      (Real.sin (2*θ) : ℂ) * row (append β (π/4)) γ i := by
  simp only [row,← binary_correlation]
  exact center 1 β γ _ θ (away _)

/-- The preceding column and a final 1 give this row in sequence. -/
theorem last_column (β γ : Fin (p+1) → ℝ) (i : Fin (p+1)) :
    row (append (Fin.init β) 0) γ i =
      if i.val = p then 1 else G β γ (p+1) (left i) (left (Fin.last p)) := by
  rw [row_zero _ _ (β (Fin.last p)),append,Fin.snoc_init_self,G_comm]
  split
  · rename_i h
    rw [show i = Fin.last p from Fin.ext h,G_diagonal]
  · rfl

end Terminal

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
