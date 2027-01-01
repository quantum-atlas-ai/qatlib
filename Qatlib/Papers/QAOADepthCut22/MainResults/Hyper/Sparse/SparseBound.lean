/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Scale

@[expose] public section

/-!
# One finite-degree coefficient bound from sparse geometry

Fix the depth and the degree first. A sufficiently fine fixed mesh then
allows the number of vertices to grow until all score and probability
tests hold. The final bound is uniform in the chosen angles.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Filter Sampling

variable {k t L p : ℕ} {θ : ℝ}

/-- The number of vertices grows at each fixed positive grid size. -/
theorem sizes_grow (k : ℕ) (hL : 0 < L) : Tendsto (size k L) atTop atTop :=
  grows (show 0 < (k+1)*L by positivity)

/-- The collision test and conditional variance tolerances become
available simultaneously for all sufficiently large sizes. -/
theorem size_conditions (k p : ℕ) (ht : 0 < t) (hL : 0 < L) :
    ∀ᶠ j : ℕ in atTop,
      radius k (cutoff t) p * k ≤ size k L j ∧
      allowance k t p ≤ (size k L j:ℝ) * tolerance L ∧
      (↑(((k+1)*(cutoff t+1))^(p+p+1)) : ℝ) <
        (1 / (L+1:ℕ)) * spare k t ^ 2 * (↑(L*blockSize t j:ℕ) : ℝ) := by
  have hm : Tendsto (fun j => L*blockSize t j) atTop atTop := by
    simpa only [blockSize,Nat.mul_assoc] using
      grows (show 0 < L*t^4 by positivity)
  have htyp := (tendsto_natCast_atTop_atTop.comp (sizes_grow k hL)).atTop_mul_const
    (tolerance_pos L)
  have hc : 0 < (1 / (L+1:ℕ) : ℝ) * spare k t ^ 2 := by unfold spare; positivity
  have hvar := (tendsto_natCast_atTop_atTop.comp hm).const_mul_atTop hc
  exact ((sizes_grow k hL).eventually (eventually_ge_atTop _)).and
    ((htyp.eventually (eventually_ge_atTop _)).and (hvar.eventually (eventually_gt_atTop _)))

/-- Uniform finite value bound for the fixed regular tree, obtained
without asserting a coupled overlap gap on regular inputs. -/
theorem sparse_bound [NeZero k] (ht : 0 < t) (hc : ceiling k t θ ≤ 1)
    (g : Geometry k t θ) (β γ : Fin p → ℝ) :
    target k (cutoff t) (finiteValue k β γ (cutoff t)).re < ceiling k t θ := by
  obtain ⟨a,b,_,hab,hb,h⟩ := g
  obtain ⟨L,hL,hmesh⟩ := mesh k t p hab
  obtain ⟨C,hC,hg⟩ := h L hL
  have he := (sizes_grow k hL).eventually (affordable L (t^4) hC)
  obtain ⟨j,hj,⟨hn,htyp,hsize⟩,he',h₁,h₂⟩ :=
    ((eventually_gt_atTop (0:ℕ)).and ((size_conditions k p ht hL).and (he.and hg))).exists
  have hm := dimension k t L j
  have hcount : L * blockSize t j ≤ t^4 * size k L j := by
    rw [← hm]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hr : 0 ≤ rare C (size k L j) := by unfold rare; positivity
  have hpair := coupled hr h₁ h₂ (he' _ hcount)
  let : NeZero L := ⟨hL.ne'⟩
  let : NeZero (blockSize t j) := ⟨by unfold blockSize; positivity⟩
  let : NeZero (size k L j) := ⟨by unfold size; positivity⟩
  refine finite ht hab hb ?_ ?_ ?_ hpair ?_ hc hsize β γ
  · rwa [Fintype.card_fin]
  · rwa [Fintype.card_fin]
  · rwa [Fintype.card_fin]
  · rw [Fintype.card_fin]
    exact hmesh j

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
