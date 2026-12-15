/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.SortDistinct01.MainResults.ThresholdQuery
import Qatlib.Foundations.Operator.Spectrum.SpectralForms.HilbertBounds.Bilinear
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic

/-!
# Hilbert bound for the actual ordered-threshold query

[HoyerNeerbekShi2001], §3.2, Lemma 7, sums over pairs of thresholds on opposite sides
of the queried position. At fixed position i, reindex the two sides by i−k and l−i−1;
only their sum plus one ≤ N−1 can contribute. Extending each vector by zeros places
that query's contribution in a finite Hilbert matrix. The two sides partition the
squared block mass, giving the factor πN after summing over query positions.
-/

public section

noncomputable section

namespace Qatlib.Papers.SortDistinct01.MainResults

open Qatlib.Papers.SortDistinct01.MainResults.QueryDefs
open Qatlib.Foundations.SpectralForms.HilbertBounds
open scoped BigOperators

private abbrev Index (n : ℕ) := Fin (n + 2)

private def leftIndex {n : ℕ} (i : Index n) := Equiv.subLeft i

private def rightIndex {n : ℕ} (i : Index n) := (Equiv.subRight i).trans (Equiv.subRight 1)

private theorem entry_at_query {n : ℕ} (k i l : Index n) (hki : k ≤ i) (hil : i < l) :
    hilbEntry ((leftIndex i) k).val ((rightIndex i) l).val = 1 / ((l : ℝ) - k) := by
  have h1 : (1 : Index n) ≤ l - i := by
    rw [Fin.le_iff_val_le_val, Fin.val_one, Fin.sub_val_of_le hil.le]
    have hv : i.val < l.val := hil
    omega
  change 1 / (((i-k).val : ℝ) + (((l-i)-1).val : ℝ) + 1) = _
  rw [Fin.sub_val_of_le hki, Fin.sub_val_of_le h1, Fin.sub_val_of_le hil.le, Fin.val_one]
  have h := (threshold_displacement_cutoff k l i hki hil).1
  have hh := congrArg (fun z : ℕ => (z : ℝ)) h
  push_cast at hh
  rw [← Nat.cast_sub (hki.trans hil.le)]
  rw [hh]

private theorem query_cut_bound {n : ℕ} (i : Index n) (x : Index n → ℝ) :
    (∑ k, ∑ l, if k ≤ i ∧ i < l then 2 / ((l : ℝ) - k) * (x k * x l) else 0) ≤
      Real.pi * ∑ k, (x k)^2 := by
  classical
  let a (k : Index n) := if k ≤ i then x k else 0
  let b (l : Index n) := if i < l then x l else 0
  let g (j : Index n) := a ((leftIndex i).symm j)
  let d (j : Index n) := b ((rightIndex i).symm j)
  have hterm (k l : Index n) :
      (if k ≤ i ∧ i < l then 2 / ((l : ℝ) - k) * (x k * x l) else 0) =
        2 * (g (leftIndex i k) * hilbEntry (leftIndex i k).val (rightIndex i l).val *
          d (rightIndex i l)) := by
    by_cases hk : k ≤ i <;> by_cases hl : i < l <;> simp [a,b,g,d,hk,hl]
    rw [entry_at_query k i l hk hl]
    ring
  let F (j r : Index n) := g j * hilbEntry j.val r.val * d r
  have hsum :
      (∑ k : Index n, ∑ l : Index n, F (leftIndex i k) (rightIndex i l)) = ∑ j, ∑ r, F j r := by
    simp_rw [Equiv.sum_comp (rightIndex i)]
    exact Equiv.sum_comp (leftIndex i) (fun j => ∑ r, F j r)
  have hg : (∑ j, (g j)^2) = ∑ k, (a k)^2 :=
    Equiv.sum_comp (leftIndex i).symm (fun k => (a k)^2)
  have hd : (∑ j, (d j)^2) = ∑ k, (b k)^2 :=
    Equiv.sum_comp (rightIndex i).symm (fun k => (b k)^2)
  have hmass : (∑ k, (a k)^2) + ∑ k, (b k)^2 = ∑ k, (x k)^2 := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl
    intro k _; by_cases hk : k ≤ i <;> simp [a,b,hk, not_lt.mpr, lt_of_not_ge]
  have hform := (le_abs_self (∑ j, ∑ r, F j r)).trans (hilbert_bilinear_norm (n+2) g d)
  rw [hg,hd] at hform
  have ha := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) (fun k _ => sq_nonneg (a k)))
  have hb := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) (fun k _ => sq_nonneg (b k)))
  have hc : 2 * Real.sqrt (∑ k, (a k)^2) * Real.sqrt (∑ k, (b k)^2) ≤ ∑ k, (x k)^2 := by
    nlinarith [sq_nonneg (Real.sqrt (∑ k, (a k)^2) - Real.sqrt (∑ k, (b k)^2))]
  simp_rw [hterm, ← Finset.mul_sum]
  change 2 * (∑ k, ∑ l, F (leftIndex i k) (rightIndex i l)) ≤ _
  rw [hsum]
  nlinarith [mul_le_mul_of_nonneg_left hc Real.pi_pos.le]

/-- For N≥2, the weighted progress on all legal ordered words changes by at most πN
under a genuine threshold phase query and any common unitary on states of norm at most one. -/
theorem threshold_query_progress_le {Z N : ℕ} (hN : 2 ≤ N) (ψ : Fin N → QState Z N)
    (hu : ∀ k, ‖ψ k‖ ≤ 1) (U : QState Z N ≃ₗᵢ[ℂ] QState Z N) :
    ‖thresholdPotential ψ - thresholdPotential (fun k => U (phaseOracle (thresholdPhase k) (ψ k)))‖ ≤
      Real.pi * N := by
  classical
  obtain ⟨n,rfl⟩ : ∃ n, N = n+2 := ⟨N-2, by omega⟩
  let x (k i : Index n) := blockNorm (ψ k) i
  let term (i k l : Index n) := if k ≤ i ∧ i < l then 2 / ((l : ℝ)-k) * (x k i * x l i) else 0
  have hkl (k l : Index n) :
      (if k < l then 2 / ((l : ℝ)-k) * ∑ i ∈ Finset.univ.filter (fun i => k ≤ i ∧ i < l),
        x k i * x l i else 0) = ∑ i, term i k l := by
    by_cases h : k < l
    · simp only [h, ↓reduceIte, Finset.sum_filter, Finset.mul_sum, term, mul_ite, mul_zero]
    · have hf (i : Index n) : ¬(k ≤ i ∧ i < l) := fun hp => h (lt_of_le_of_lt hp.1 hp.2)
      simp [h,term,hf]
  have hm (k : Index n) : (∑ i : Index n, (x k i)^2) ≤ 1 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hu k) 2
    simpa only [x, blockNorm_sq, blockNormSq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Finset.sum_comm (f := fun (z : Fin Z) (i : Index n) => ‖ψ k (z,i)‖ ^ 2), one_pow] using h
  apply (threshold_step_interval ψ U).trans
  change (∑ k, ∑ l, if k < l then _ * ∑ i ∈ _, x k i * x l i else 0) ≤ _
  simp_rw [hkl]
  simp_rw [Finset.sum_comm (f := fun l i => term i _ l)]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i, Real.pi * ∑ k, (x k i)^2 :=
      Finset.sum_le_sum fun i _ => query_cut_bound i (fun k => x k i)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      exact (Finset.sum_le_sum fun k _ => hm k).trans_eq (by simp)

end Qatlib.Papers.SortDistinct01.MainResults
