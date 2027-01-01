/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One-sided growth along the off chain and a final root edge

When the transverse driver remaining on all leaves has size at least
one eighth in coupling units, the diagonal on the entire off chain is
uniformly controlled. We avoid products of the large on-branch costs.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

variable {x : Site n → ℝ}

private theorem contribution {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {v : ι → ℝ} (ha : OffNonpos A) (hv : ∀ i, 0 < v i)
    (he : A *ᵥ v = E • v) {i j : ι} (h : i ≠ j) :
    (-A i j)*v j ≤ (A i i-E)*v i := by
  have hh := congrFun he i
  simp only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] at hh
  rw [← add_sum_erase _ _ (mem_univ i)] at hh
  have hl : (-A i j)*v j ≤ ∑ k ∈ univ.erase i, (-A i k)*v k := by
    refine single_le_sum (f := fun k => (-A i k)*v k) ?_
      (mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩)
    intro k hk
    exact mul_nonneg (neg_nonneg.mpr (ha i k (mem_erase.mp hk).1.symm)) (hv k).le
  simp only [neg_mul,sum_neg_distrib] at hl
  linarith only [hl,hh]

/-- Common estimate for any selected edge from the off branch. The
second inequality accounts for the actual edge energy in a variance bound. -/
theorem link_bounds (hd : 0 < d) (hs : s < 1) (ht : 1/8 ≤ drive s * n)
    (hu : strength n d ≤ n) (hx : ∀ z, 0 < x z) (he : bushHLam n d s *ᵥ x = E • x)
    (hE : 0 ≤ E) {i : Fin (n+1)} {z : Site n} (hz : (1,i) ≠ z)
    {w : ℝ} (hw : 1 ≤ w) (ha : -(bushHLam n d s (1,i) z) = drive s * w) :
    w*x z ≤ 10*n*x (1,i) ∧
      x z ≤ 80*(n:ℝ)^2 * (-(bushHLam n d s (1,i) z)) * x (1,i) := by
  have hp : 0 < drive s := half_pos (sub_pos.mpr hs)
  have hg := contribution (off_sign n hd.le hs.le) hx he hz
  rw [off_diag,ha] at hg
  have hb : drive s * (strength n d + n) + s - E ≤ drive s*(10*n) := by
    linarith [mul_le_mul_of_nonneg_left hu hp.le]
  have hf : w*x z ≤ 10*n*x (1,i) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hg,mul_le_mul_of_nonneg_right hb (hx (1,i)).le]
  refine ⟨hf,?_⟩
  refine (le_mul_of_one_le_left (hx z).le hw).trans (hf.trans ?_)
  rw [ha]
  apply mul_le_mul_of_nonneg_right _ (hx _).le
  have hm : 10*(n:ℝ) ≤ 80*n^2*drive s := by
    linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) n)]
  rw [← mul_assoc]
  exact hm.trans (le_mul_of_one_le_right (by positivity) hw)

/-- A selected leaf link controls both the unweighted ratio and
the ratio relative to its physical coupling. -/
theorem leaf_bounds (hd : 0 < d) (hs : s < 1) (ht : 1/8 ≤ drive s * n)
    (hu : strength n d ≤ n) (hx : ∀ z, 0 < x z) (he : bushHLam n d s *ᵥ x = E • x)
    (hE : 0 ≤ E) (i : Fin n) :
    edge n i.val * x (1,i.succ) ≤ 10*n*x (1,i.castSucc) ∧
      x (1,i.succ) ≤ 80*(n:ℝ)^2 * (-(bushHLam n d s (1,i.castSucc) (1,i.succ))) *
        x (1,i.castSucc) := by
  refine link_bounds hd hs ht hu hx he hE ?_ (edge_range i.isLt).1 (leaf_entry _ _ _)
  intro h
  have := congrArg (fun z : Site n => z.2.val) h
  simp at this

/-- The terminal root link costs at most one additional factor of
10n when the physical root strength is at least one. -/
theorem root_bounds (hd : 0 < d) (hs : s < 1) (ht : 1/8 ≤ drive s * n)
    (hu : strength n d ∈ Set.Icc (1:ℝ) n)
    (hx : ∀ z, 0 < x z) (he : bushHLam n d s *ᵥ x = E • x) (hE : 0 ≤ E)
    (i : Fin (n+1)) :
    x (0,i) ≤ 10*n*x (1,i) ∧
      x (0,i) ≤ 80*(n:ℝ)^2 * (-(bushHLam n d s (1,i) (0,i))) * x (1,i) := by
  have h := link_bounds hd hs ht hu.2 hx he hE (by simp) hu.1 (root_entry d s i)
  exact ⟨(le_mul_of_one_le_left (hx _).le hu.1).trans h.1,h.2⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
