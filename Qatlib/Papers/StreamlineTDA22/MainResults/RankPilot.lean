/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A pilot for a constant-factor rank bound

The precision choice for estimating the persistent rank in
[StreamlineTDA22], Appendix D depends on the rank. When the amplitude is
positive, a dyadic sequence of successful additive readouts can supply an
upper bound within a constant factor. The deterministic pilot below depends
only on the readouts. It does not use the true rank to choose its stopping
round.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Papers.StreamlineTDA22.MainResults

/-- The accuracy requested in pilot trial i. -/
noncomputable def pilotTol (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ i

/-- The upper confidence endpoint of the amplitude in a successful trial. -/
noncomputable def pilotUpper (estimate : ℕ → ℝ) (i : ℕ) : ℝ :=
  estimate i + pilotTol i

/-- The first trial whose estimate is above twice the tolerance supplies
a constant-factor upper endpoint. Through that trial, the sum of the
nominal inverse tolerances is at most twelve times the inverse true amplitude. -/
theorem pilot_endpoint (estimate : ℕ → ℝ) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (haccurate : ∀ i, |estimate i - a| ≤ pilotTol i) :
    ∃ r : ℕ, 2 * pilotTol r < estimate r ∧
      (∀ j < r, estimate j ≤ 2 * pilotTol j) ∧
      a ≤ pilotUpper estimate r ∧ pilotUpper estimate r ≤ 3 * a ∧
      (∑ j ∈ Finset.range (r + 1), (2 : ℝ) ^ j) ≤ 12 / a := by
  classical
  have hfound : ∃ i, 2 * pilotTol i < estimate i := by
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < a / 3)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hb := (abs_le.mp (haccurate i)).1
    change pilotTol i < a / 3 at hi
    exact ⟨i, by linarith⟩
  let r := Nat.find hfound
  have hstop : 2 * pilotTol r < estimate r := Nat.find_spec hfound
  have hearly : ∀ j < r, estimate j ≤ 2 * pilotTol j :=
    fun j hj => le_of_not_gt (Nat.find_min hfound hj)
  have hpos : 0 < r := by
    by_contra! hr
    have hr₀ : r = 0 := Nat.eq_zero_of_le_zero hr
    have hzero := (abs_le.mp (haccurate 0)).2
    rw [hr₀] at hstop
    simp only [pilotTol, pow_zero] at hstop hzero
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have ht := haccurate r
  have hlow : a ≤ pilotUpper estimate r := by
    unfold pilotUpper
    linarith [(abs_le.mp ht).1]
  have hhigh : pilotUpper estimate r ≤ 3 * a := by
    unfold pilotUpper
    linarith [(abs_le.mp ht).2]
  have hprev := hearly j (by rw [hj]; exact Nat.lt_succ_self j)
  have hprev' := (abs_le.mp (haccurate j)).1
  have hdyadic : pilotTol j = 2 * pilotTol r := by
    rw [hj, pilotTol, pilotTol, pow_succ]
    ring
  have hsize : a ≤ 6 * pilotTol r := by linarith
  have hphase : a * (2 : ℝ) ^ r ≤ 6 := by
    have h := mul_le_mul_of_nonneg_right hsize (by positivity : 0 ≤ (2 : ℝ) ^ r)
    have hcancel : 6 * pilotTol r * (2 : ℝ) ^ r = 6 := by
      rw [pilotTol, mul_assoc, ← mul_pow]
      norm_num
    rwa [hcancel] at h
  refine ⟨r, hstop, hearly, hlow, hhigh, ?_⟩
  rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  apply (le_div_iff₀ ha).mpr
  rw [pow_succ]
  norm_num
  nlinarith

/-- Applying the pilot to the normalized-rank amplitude gives a certified
bound between the true rank and nine times that rank, with an inverse-root
query-scale bound. The case of rank zero uses a separate decision procedure. -/
theorem pilot_rank (estimate : ℕ → ℝ) {s β : ℝ} (hβ : 0 < β) (hβs : β ≤ s)
    (haccurate : ∀ i, |estimate i - Real.sqrt (β / s)| ≤ pilotTol i) :
    ∃ r : ℕ, 2 * pilotTol r < estimate r ∧
      (∀ j < r, estimate j ≤ 2 * pilotTol j) ∧
      β ≤ s * (pilotUpper estimate r) ^ 2 ∧ s * (pilotUpper estimate r) ^ 2 ≤ 9 * β ∧
      (∑ j ∈ Finset.range (r + 1), (2 : ℝ) ^ j) ≤ 12 / Real.sqrt (β / s) := by
  have hs : 0 < s := hβ.trans_le hβs
  have ha : 0 < Real.sqrt (β / s) := Real.sqrt_pos.2 (div_pos hβ hs)
  have ha₁ : Real.sqrt (β / s) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one hs).mpr hβs)
  obtain ⟨r, hstop, hearly, hlow, hhigh, hcost⟩ := pilot_endpoint estimate ha ha₁ haccurate
  have hsq : s * Real.sqrt (β / s) ^ 2 = β := by
    rw [Real.sq_sqrt (div_nonneg hβ.le hs.le), mul_comm, div_mul_cancel₀ _ hs.ne']
  have hr : 0 ≤ pilotUpper estimate r := ha.le.trans hlow
  refine ⟨r, hstop, hearly, ?_, ?_, hcost⟩
  · rw [← hsq]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ ha.le hr).mpr hlow) hs.le
  · calc
      _ ≤ s * (3 * Real.sqrt (β / s)) ^ 2 :=
        mul_le_mul_of_nonneg_left ((sq_le_sq₀ hr (by positivity)).mpr hhigh) hs.le
      _ = 9 * (s * Real.sqrt (β / s) ^ 2) := by ring
      _ = _ := by rw [hsq]

/-- An upper bound on the label count lets the pilot stop after a fixed
maximum number of trials. For an integer rank greater than zero, it
finds a certified upper bound using only the finite readout sequence. -/
theorem pilot_rank_cap {K s β : ℕ} (estimate : Fin (K + 1) → ℝ)
    (hβ : 0 < β) (hβs : β ≤ s)
    (hcap : pilotTol K < Real.sqrt (1 / (s : ℝ)) / 3)
    (haccurate : ∀ i, |estimate i - Real.sqrt ((β : ℝ) / (s : ℝ))| ≤ pilotTol i) :
    ∃ r : Fin (K + 1), 2 * pilotTol r < estimate r ∧
      (∀ j : Fin (K + 1), j < r → estimate j ≤ 2 * pilotTol j) ∧
      (β : ℝ) ≤ (s : ℝ) * (estimate r + pilotTol r) ^ 2 ∧
      (s : ℝ) * (estimate r + pilotTol r) ^ 2 ≤ 9 * (β : ℝ) ∧
      (∑ j ∈ Finset.range (r.val + 1), (2 : ℝ) ^ j) ≤ 12 / Real.sqrt ((β : ℝ) / (s : ℝ)) := by
  let a := Real.sqrt ((β : ℝ) / (s : ℝ))
  let padded (i : ℕ) : ℝ := if hi : i < K + 1 then estimate ⟨i, hi⟩ else a
  have hall (i : ℕ) : |padded i - a| ≤ pilotTol i := by
    unfold padded
    split
    · exact haccurate ⟨i, by assumption⟩
    · simp only [sub_self, abs_zero]
      unfold pilotTol
      positivity
  have hβ' : 0 < (β : ℝ) := by exact_mod_cast hβ
  have hβs' : (β : ℝ) ≤ (s : ℝ) := by exact_mod_cast hβs
  obtain ⟨r, hstop, hearly, hlo, hhi, hcost⟩ := pilot_rank padded hβ' hβs' hall
  have ha : Real.sqrt (1 / (s : ℝ)) ≤ a := by
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right (by exact_mod_cast hβ) (Nat.cast_nonneg s)
  let last : Fin (K + 1) := ⟨K, Nat.lt_succ_self K⟩
  have hlast : 2 * pilotTol K < estimate last := by
    have h := (abs_le.mp (haccurate last)).1
    change -pilotTol K ≤ estimate last - a at h
    linarith
  have hr : r < K + 1 := by
    by_contra! h
    have hb := hearly K (by omega)
    exact (not_le_of_gt hlast) (by simpa [padded, last] using hb)
  let q : Fin (K + 1) := ⟨r, hr⟩
  have hp : padded r = estimate q := dite_eq_left hr
  refine ⟨q, ?_, ?_, ?_, ?_, hcost⟩
  · rw [hp] at hstop
    exact hstop
  · intro j hj
    simpa only [padded, dite_eq_left j.isLt, Fin.eta] using hearly j.val hj
  · simpa only [pilotUpper, hp] using hlo
  · simpa only [pilotUpper, hp] using hhi

/-- With zero true amplitude, successful readouts never pass the positive
rank test. Reaching the cap with no stopping trial distinguishes this case
under the same simultaneous accuracy condition. -/
theorem pilot_zero {K : ℕ} (estimate : Fin (K + 1) → ℝ)
    (haccurate : ∀ i, |estimate i| ≤ pilotTol i) (i : Fin (K + 1)) :
    estimate i ≤ 2 * pilotTol i := by
  have ht : 0 ≤ pilotTol i := by unfold pilotTol; positivity
  linarith [(abs_le.mp (haccurate i)).2]

end Qatlib.Papers.StreamlineTDA22.MainResults
