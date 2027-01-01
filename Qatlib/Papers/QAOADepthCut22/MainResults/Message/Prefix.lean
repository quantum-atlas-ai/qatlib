/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Stream

@[expose] public section

/-!
# Truncating the exponent to a pass of width t

For a path produced in a pass, both diagonal and off-diagonal terms
vanish beyond the cutoff. The truncated sum needs t diagonal cells
and at most t² pair inspections.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


variable {t : ℕ}

/-- Sum over a prefix, discarding only certified zero summands. -/
theorem prefix_sum (h : t ≤ p) (g : Fin p → ℂ) (hz : ∀ r, t ≤ r.val → g r = 0) :
    ∑ r : Fin t, g (Fin.castLE h r) = ∑ r, g r := by
  have hf : ∑ r with r.val < t, g r = ∑ r, g r := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hn => hz r ?_
    exact le_of_not_gt fun hl => hn (Finset.mem_filter.mpr ⟨hr,hl⟩)
  rw [← hf]
  refine Finset.sum_bij (fun r _ => Fin.castLE h r) ?_ ?_ ?_ ?_
  · exact fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,r.isLt⟩
  · exact fun _ _ _ _ he => Fin.ext (congrArg (fun i : Fin p => i.val) he)
  · exact fun r hr => ⟨⟨r.val,(Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩
  · exact fun _ _ => rfl

variable (γ : Fin p → ℝ) (a : Bits p) (M : Fin p → Fin p → ℂ)

def truncated (h : t ≤ p) :=
  -(∑ s : Fin t, diagonal γ a (Fin.castLE h s)) -
    ∑ s : Fin t, ∑ r : Fin t,
      if r < s then coupling γ a M (Fin.castLE h r) (Fin.castLE h s) else 0

theorem truncated_eq (h : t ≤ p) (ha : T a ≤ t) : truncated γ a M h = exponent γ a M := by
  let g (s r : Fin p) := if r < s then coupling γ a M r s else 0
  have hd (s : Fin p) (hs : t ≤ s.val) : diagonal γ a s = 0 := by
    simp only [diagonal,matched a (ha.trans hs),zz_same,sub_self,mul_zero]
  have he (s : Fin p) (hs : t ≤ s.val) : ∑ r, g s r = 0 := by
    simp only [g,coupling_zero γ (ha.trans hs),ite_self,Finset.sum_const_zero]
  simp only [truncated,exponent,Finset.sum_filter,prefix_sum h _ hd]
  congr 1
  refine Eq.trans ?_ (prefix_sum h (fun s => ∑ r, g s r) he)
  refine Finset.sum_congr rfl fun s _ => ?_
  have hr (r : Fin p) (htr : t ≤ r.val) : g (Fin.castLE h s) r = 0 :=
    ite_eq_right (not_lt.mpr (show Fin.castLE h s ≤ r from s.isLt.le.trans htr))
  exact prefix_sum h _ hr

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
