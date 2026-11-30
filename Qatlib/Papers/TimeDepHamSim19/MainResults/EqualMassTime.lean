/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Equal-integrated-norm simulation intervals

[BerryEtAl2019TimeDependent], Theorem 7, Eq. (74)
([arXiv:1906.07115v2](https://arxiv.org/html/1906.07115v2#S3.SS1)).
A nonnegative integrable density of positive total mass admits a subdivision
of any positive size with equal segment integrals. For continuous qDRIFT the
density is the instantaneous operator norm of the Hamiltonian.
-/

@[expose] public section

open MeasureTheory Set

namespace Qatlib.Papers.TimeDepHamSim19.MainResults

/-- The integrated-norm partition used in Eq. (74), including the initial and
final times and strict ordering of the cuts. -/
theorem exists_equal_mass_subdivision (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable f volume a b) (hnn : ∀ y ∈ Icc a b, 0 ≤ f y)
    (hm : 0 < ∫ y in a..b, f y) {r : ℕ} (hr : 0 < r) :
    ∃ cut : Fin (r + 1) → ℝ, cut 0 = a ∧ cut (Fin.last r) = b ∧ StrictMono cut ∧
      ∀ j : Fin r, (∫ y in cut j.castSucc..cut j.succ, f y) = (∫ y in a..b, f y) / (r : ℝ) := by
  classical
  let F (x : ℝ) := ∫ y in a..x, f y
  let M := F b
  have hM : 0 < M := hm
  have hrReal : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hFa : F a = 0 := by simp [F]
  have hInt (x y : ℝ) (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
      IntervalIntegrable f volume x y := by
    apply hi.mono_set
    rw [uIcc_of_le hxy, uIcc_of_le hab]
    exact Icc_subset_Icc hax hyb
  have hadd (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      F x + (∫ t in x..y, f t) = F y :=
    intervalIntegral.integral_add_adjacent_intervals
      (hInt a x le_rfl hx.1 hx.2) (hInt x y hx.1 hxy hy.2)
  have hmono : MonotoneOn F (Icc a b) := by
    intro x hx y hy hxy
    have hn : 0 ≤ ∫ t in x..y, f t :=
      intervalIntegral.integral_nonneg hxy fun t ht => hnn t (Icc_subset_Icc hx.1 hy.2 ht)
    linarith only [hadd x y hx hy hxy, hn]
  have hcont : ContinuousOn F (Icc a b) := by
    simpa only [F, uIcc_of_le hab] using
      (intervalIntegral.continuousOn_primitive_interval' hi (left_mem_uIcc : a ∈ uIcc a b))
  let q (i : Fin (r + 1)) : ℝ := (i.val : ℝ) * M / (r : ℝ)
  have hexists (i : Fin (r + 1)) : ∃ x ∈ Icc a b, F x = q i := by
    apply intermediate_value_Icc hab hcont
    refine ⟨?_, ?_⟩
    · rw [hFa]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hM.le) hrReal.le
    · apply (div_le_iff₀ hrReal).2
      change (i.val : ℝ) * M ≤ M * r
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) hM.le
  choose p hp hq using hexists
  let cut (i : Fin (r + 1)) := if i = 0 then a else if i = Fin.last r then b else p i
  have hlast : Fin.last r ≠ (0 : Fin (r + 1)) := by
    intro h
    have heq := congrArg Fin.val h
    exact hr.ne' (by simpa using heq)
  have hcut (i : Fin (r + 1)) : cut i ∈ Icc a b := by
    unfold cut
    split_ifs
    · exact left_mem_Icc.mpr hab
    · exact right_mem_Icc.mpr hab
    · exact hp i
  have hval (i : Fin (r + 1)) : F (cut i) = q i := by
    by_cases h0 : i = 0
    · subst i
      simp [cut, q, hFa]
    by_cases hlast' : i = Fin.last r
    · subst i
      simp only [cut, ite_eq_right hlast, ite_true, q, Fin.val_last]
      change M = (r : ℝ) * M / (r : ℝ)
      field_simp [hrReal.ne']
    · simpa [cut, h0, hlast'] using hq i
  have hstrict : StrictMono cut := by
    intro i j hij
    have hqij : q i < q j := div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hM) hrReal
    by_contra! hji
    have hle := hmono (hcut j) (hcut i) hji
    rw [hval, hval] at hle
    exact hqij.not_ge hle
  refine ⟨cut, by simp [cut], by simp [cut, hlast], hstrict, ?_⟩
  intro j
  have hat := hadd (cut j.castSucc) (cut j.succ) (hcut j.castSucc) (hcut j.succ)
    (hstrict Fin.castSucc_lt_succ).le
  rw [hval, hval] at hat
  have hd : q j.succ - q j.castSucc = M / (r : ℝ) := by
    simp only [q, Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
    ring
  change (∫ y in cut j.castSucc..cut j.succ, f y) = M / (r : ℝ)
  linarith only [hat, hd]

end Qatlib.Papers.TimeDepHamSim19.MainResults
