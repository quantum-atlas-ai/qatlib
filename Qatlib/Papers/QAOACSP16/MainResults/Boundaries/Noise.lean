/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Crossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Variance of centered coefficient times deleted response

Both the diagonal and the cross moments are controlled by the same row
of deletion costs. The resulting estimate contains no count of pairs of
intersecting neighborhoods.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Boundary

open Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {m : ℕ} {P : Type} [Fintype P] [DecidableEq P]

private theorem contraction {a : ℝ} (ha : |a| ≤ 1) (x : ℝ) :
    (a*x)^2 ≤ x^2 := by
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) ha 2)

variable (p : Fin m → FinDist P) (a : Fin m → P → ℝ)
  (f : Fin m → (Fin m → P) → ℝ) (g : Fin m → Fin m → (Fin m → P) → ℝ)

/-- Mean square cost of deleting the second index from a response. -/
def charge (i j : Fin m) :=
  (independentSampleLaw p).expect fun x => (f i x - g i j x)^2

variable (hc : ∀ i, (p i).expect (a i) = 0) (hb : ∀ i z, |a i z| ≤ 1)
  (hf : ∀ i, ignores {i} (f i))
  (hg : ∀ i j, ignores {i} (g i j) ∧ ignores {j} (g i j))
include hc hb hf hg

/-- One mixed square term, including the diagonal case. -/
theorem pair_charge (i j : Fin m) :
    let L := independentSampleLaw p
    2 * L.expect (fun x => a i (x i) * f i x * (a j (x j) * f j x)) ≤
      (if i = j then 2 * L.expect (fun x => f i x ^ 2) else 0) +
        charge p f g i j + charge p f g j i := by
  let L := independentSampleLaw p
  dsimp only
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    have hn : 0 ≤ charge p f g i i := by
      unfold charge
      exact Finset.sum_nonneg fun x _ => mul_nonneg (L.nonneg x) (sq_nonneg _)
    have h := Avg.mono L fun x => contraction (hb i (x i)) (f i x)
    simp only [← sq]
    linarith only [h,hn]
  rw [ite_eq_right hij, zero_add, double_delete p hij (hc i) (hc j) (hf i) (hf j)
    (hg i j).2 (hg j i).2 (hg j i).1, charge, charge, ← Avg.mul, ← Avg.add]
  apply Avg.mono
  intro x
  have h (u v : ℝ) : 2 * (a i (x i) * u * (a j (x j) * v)) ≤ u^2 + v^2 := by
    nlinarith only [sq_nonneg (a i (x i) * u - a j (x j) * v),
      contraction (hb i (x i)) u, contraction (hb j (x j)) v]
  exact h _ _

/-- Aggregate diagonal and off-diagonal estimates over all rows. -/
theorem sum_charge :
    let L := independentSampleLaw p
    L.expect (fun x => (∑ i, a i (x i) * f i x)^2) ≤
      ∑ i, (L.expect (fun x => f i x ^ 2) + ∑ j, charge p f g i j) := by
  let L := independentSampleLaw p
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => pair_charge p a f g hc hb hf hg i j
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum] at h
  rw [Finset.sum_comm (f := fun i j => charge p f g j i)] at h
  simp only [sq, Finset.sum_mul_sum, Avg.collect, Finset.sum_add_distrib]
  simp only [sq] at h
  linarith only [h]

/-- A dimension-free second moment estimate per input term. -/
theorem noise {u v : ℝ}
    (hm : ∀ i, |(independentSampleLaw p).expect (f i)| ≤ u)
    (hr : ∀ i x, ∑ j, (f i x - g i j x)^2 ≤ v) :
    (independentSampleLaw p).expect (fun x => (∑ i, a i (x i) * f i x)^2) ≤
      m * (u^2 + 2*v) := by
  let L := independentSampleLaw p
  apply (sum_charge p a f g hc hb hf hg).trans
  calc
    _ ≤ ∑ _ : Fin m, (u^2 + 2*v) := by
      apply Finset.sum_le_sum
      intro i _
      have e : ∑ j, charge p f g i j ≤ v := by
        have h := Avg.mono L (hr i)
        rw [Avg.constant, Avg.collect L Finset.univ
          (fun j x => (f i x - g i j x)^2)] at h
        exact h
      have t : L.expect (fun x => f i x ^ 2) ≤
          (L.expect (f i))^2 + ∑ j, charge p f g i j :=
        tensorization p (f i) (g i) (fun j => (hg i j).2)
      have s : (L.expect (f i))^2 ≤ u^2 := sq_le_sq.mpr ((hm i).trans (le_abs_self _))
      linarith only [e,t,s]
    _ = _ := by simp [mul_add]

end Qatlib.Papers.QAOACSP16.MainResults.Boundary
