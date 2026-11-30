/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel

/-!
# A cyclic clock for site-independent matrix product states

The cyclic block matrices from Theorem 3 encode the site index in the bond.
Their length-`N` trace is the sum of all starting-site contractions. A
rotation-invariant state therefore admits a site-independent representation
on a clock of size `N` times the original padded bond dimension.

## References

* [PerezGarciaEtAl2007]
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.MatrixProd07

variable {n d : ℕ} {α : Type}

/-- Multiply the site tensors in word order, starting at clock position `s`. -/
noncomputable def siteProduct
    (A : ZMod (n + 1) → α → Matrix (Fin d) (Fin d) ℂ) :
    ZMod (n + 1) → List α → Matrix (Fin d) (Fin d) ℂ
  | _, [] => 1
  | s, a :: w => A s a * siteProduct A (s + 1) w

/-- Move the first symbol of a nonempty word to its last position. -/
def rotateWord : List α → List α
  | [] => []
  | a :: w => w ++ [a]

/-- Put the block at site `s` in the column for clock position `s+k`. -/
noncomputable def clockBlock (k : ZMod (n + 1))
    (A : ZMod (n + 1) → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (ZMod (n + 1) × Fin d) (ZMod (n + 1) × Fin d) ℂ :=
  fun i j => if j.1 = i.1 + k then A i.1 i.2 j.2 else 0

private theorem clockBlock_mul (k l : ZMod (n + 1))
    (A B : ZMod (n + 1) → Matrix (Fin d) (Fin d) ℂ) :
    clockBlock k A * clockBlock l B =
      clockBlock (k + l) (fun s => A s * B (s + k)) := by
  classical
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  calc
    _ = ∑ s : ZMod (n + 1), if s = i.1 + k then
        ∑ x : Fin d, A i.1 i.2 x * (if j.1 = s + l then B s x j.2 else 0)
        else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s = i.1 + k <;> simp [clockBlock, h]
    _ = _ := by
      rw [Finset.sum_ite_eq']
      by_cases h : j.1 = i.1 + (k + l) <;>
        simp [clockBlock, add_assoc, h, Matrix.mul_apply]

/-- The product of the one-step clock matrices contains the site products
in the blocks advanced by the word length. -/
theorem clockWord_eq_siteProduct
    (A : ZMod (n + 1) → α → Matrix (Fin d) (Fin d) ℂ) (w : List α) :
    (w.map (fun a => clockBlock 1 (fun s => A s a))).prod =
      clockBlock (w.length : ZMod (n + 1)) (fun s => siteProduct A s w) := by
  induction w with
  | nil =>
      ext i j
      rcases i with ⟨s, x⟩
      rcases j with ⟨t, y⟩
      by_cases h : s = t <;>
        simp [clockBlock, siteProduct, Matrix.one_apply, h, eq_comm]
  | cons a w ih =>
      simp only [List.map_cons, List.prod_cons, ih, clockBlock_mul, List.length_cons,
        Nat.cast_succ, add_comm (1 : ZMod (n + 1)), siteProduct]

/-- At one full lap, the trace of the clock word sums the contractions over
all starting positions. -/
theorem clockWord_trace_eq_sum
    (A : ZMod (n + 1) → α → Matrix (Fin d) (Fin d) ℂ)
    (w : List α) (hw : w.length = n + 1) :
    Matrix.trace (w.map (fun a => clockBlock 1 (fun s => A s a))).prod =
      ∑ s : ZMod (n + 1), Matrix.trace (siteProduct A s w) := by
  rw [clockWord_eq_siteProduct, hw, ZMod.natCast_self]
  simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, clockBlock]

private theorem siteProduct_append
    (A : ZMod (n + 1) → α → Matrix (Fin d) (Fin d) ℂ)
    (s : ZMod (n + 1)) (w v : List α) :
    siteProduct A s (w ++ v) =
      siteProduct A s w * siteProduct A (s + w.length) v := by
  induction w generalizing s with
  | nil => simp [siteProduct]
  | cons a w ih =>
      simp only [List.cons_append, siteProduct, ih, List.length_cons, Nat.cast_succ,
        Matrix.mul_assoc]
      congr 2
      abel_nf

private theorem trace_rotate
    (A : ZMod (n + 1) → α → Matrix (Fin d) (Fin d) ℂ) (s : ZMod (n + 1))
    (w : List α) (hw : w.length = n + 1) :
    Matrix.trace (siteProduct A s w) =
      Matrix.trace (siteProduct A (s + 1) (rotateWord w)) := by
  cases w with
  | nil => simp at hw
  | cons a w =>
      have hz : (s + 1) + (w.length : ZMod (n + 1)) = s := by
        have hl : ((w.length : ℕ) : ZMod (n + 1)) + 1 = 0 := by
          have hcast := congrArg (fun m : ℕ => (m : ZMod (n + 1))) hw
          change ((w.length + 1 : ℕ) : ZMod (n + 1)) = ((n + 1 : ℕ) : ZMod (n + 1)) at hcast
          rw [ZMod.natCast_self, Nat.cast_succ] at hcast
          exact hcast
        rw [add_assoc, add_comm (1 : ZMod (n + 1)), hl, add_zero]
      simp only [rotateWord, siteProduct_append, hz, siteProduct, mul_one]
      exact Matrix.trace_mul_comm _ _

private theorem trace_independent_of_start
    (A : ZMod (n + 1) → α → Matrix (Fin d) (Fin d) ℂ)
    (hTI : ∀ w : List α, w.length = n + 1 →
      Matrix.trace (siteProduct A 0 (rotateWord w)) = Matrix.trace (siteProduct A 0 w))
    (w : List α) (hw : w.length = n + 1) (s : ZMod (n + 1)) :
    Matrix.trace (siteProduct A s w) = Matrix.trace (siteProduct A 0 w) := by
  suffices ih : ∀ (k : ℕ) (v : List α), v.length = n + 1 →
      Matrix.trace (siteProduct A (-(k : ZMod (n + 1))) v) =
        Matrix.trace (siteProduct A 0 v) by
    simpa only [ZMod.natCast_zmod_val, neg_neg] using ih (-s).val w hw
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      intro v hv
      have hlength : (rotateWord v).length = v.length := by
        cases v <;> simp [rotateWord]
      have hs : -((k + 1 : ℕ) : ZMod (n + 1)) + 1 = -(k : ZMod (n + 1)) := by
        push_cast
        abel
      rw [trace_rotate A _ _ hv, hs, ih _ (hlength.trans hv), hTI v hv]

private theorem prod_map_smul {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : ℂ) (B : α → Matrix ι ι ℂ) (w : List α) :
    (w.map (fun a => r • B a)).prod = r ^ w.length • (w.map B).prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ',
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_comm (r ^ w.length) r]

/-- Theorem 3's cyclic block construction on a padded common bond space.
One-step rotation invariance of the original amplitudes suffices for a
site-independent trace representation of dimension `(n+1)*d`. -/
theorem siteIndependent_of_rotation
    (A : ZMod (n + 1) → α → Matrix (Fin d) (Fin d) ℂ)
    (hTI : ∀ w : List α, w.length = n + 1 →
      Matrix.trace (siteProduct A 0 (rotateWord w)) = Matrix.trace (siteProduct A 0 w)) :
    ∃ B : α → Matrix (ZMod (n + 1) × Fin d) (ZMod (n + 1) × Fin d) ℂ,
      Fintype.card (ZMod (n + 1) × Fin d) = (n + 1) * d ∧
      ∀ w : List α, w.length = n + 1 →
        Matrix.trace (w.map B).prod = Matrix.trace (siteProduct A 0 w) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((↑(n + 1) : ℂ)⁻¹) (Nat.succ_pos n)
  refine ⟨fun a => r • clockBlock 1 (fun s => A s a), by simp, ?_⟩
  intro w hw
  rw [prod_map_smul, Matrix.trace_smul, hw, hr, clockWord_trace_eq_sum A w hw]
  simp only [trace_independent_of_start A hTI w hw, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (Nat.succ_ne_zero n)), one_mul]

end Qatlib.Papers.MatrixProd07
