/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspTriangularElimination
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.SmithIntermediateBitGrowth
public import Mathlib.Data.Nat.Size

@[expose] public section

/-!
# Bit bounds for a materialized Euclidean column pass

[Kitaev1995], Section 1. Each counted Euclidean step acts on just
two generator vectors and materializes its new matrix. Controlling
the selected coordinate controls the Euclidean arguments throughout
the pass. The proof bounds the accumulated division count and the
bit lengths of all intermediate matrix entries.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.IntWordFraming.WordFraming
open Qatlib.Concepts.QueryComplexity.DegreeMethod

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Apply one counted Euclidean pair to the generator vectors and
materialize the new values. The second result counts the pair's
quotient-remainder divisions. -/
def aspCountedColumnStep {t d : ℕ} (p : Fin d)
    (S : Matrix (Fin (t+1)) (Fin d) ℤ × ℕ) (r : Fin t) :
    Matrix (Fin (t+1)) (Fin d) ℤ × ℕ :=
  let pair := smithEuclidPairCounted (S.1 0 p) (S.1 r.succ p)
  (materializeMatrix (rowMix 0 r.succ pair.1.1 S.1), S.2 + pair.2)

/-- The materialized update has the same values as the locked
reversible elimination step, without storing unused change
of basis matrices. -/
theorem asp_counted_column_step_values {t d : ℕ} (p : Fin d)
    (S : ColumnEliminationState (t+1) d) (w : ℕ) (r : Fin t) :
    (aspCountedColumnStep p (S.value,w) r).1 = (columnStep p S r).value := by
  simp only [aspCountedColumnStep, smithEuclidPairCounted_value, materializeMatrix_eq, columnStep]

/-- All entries in the selected column stay within the original
Euclidean input bound. -/
theorem asp_counted_column_step_selected {t d D : ℕ} (p : Fin d)
    (S : Matrix (Fin (t+1)) (Fin d) ℤ × ℕ) (r : Fin t)
    (h : ∀ i, (S.1 i p).natAbs ≤ D) :
    ∀ i, ((aspCountedColumnStep p S r).1 i p).natAbs ≤ D := by
  obtain ⟨A,w⟩ := S
  let V : ColumnEliminationState (t+1) d := ⟨A,1,1⟩
  have he := asp_counted_column_step_values p V w r
  change (aspCountedColumnStep p (A,w) r).1 = (columnStep p V r).value at he
  intro i
  rw [he]
  have hp := columnStep_pivot p V r
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [hp.1, Int.natAbs_natCast]
    change Int.gcd (A 0 p) (A r.succ p) ≤ D
    by_cases h0 : A 0 p = 0
    · rw [h0, Int.gcd_zero_left]
      exact h r.succ
    · exact (Int.gcd_le_natAbs_left _ h0).trans (h 0)
  · by_cases hr : j = r
    · subst j
      rw [hp.2]
      exact Nat.zero_le _
    · have hh : (columnStep p V r).value j.succ p = A j.succ p := by
        simp [columnStep, rowMix, V, hr]
      rw [hh]
      exact h j.succ

/-- Each update uses at most the bit-size bound for one Euclidean
reduction on two selected-column entries. -/
theorem asp_counted_column_step_work {t d D : ℕ} (p : Fin d)
    (S : Matrix (Fin (t+1)) (Fin d) ℤ × ℕ) (r : Fin t)
    (h : ∀ i, (S.1 i p).natAbs ≤ D) :
    (aspCountedColumnStep p S r).2 ≤ S.2 + (2*D.size+2) := by
  apply Nat.add_le_add (Nat.le_refl _)
  have hi : max (S.1 0 p).natAbs (S.1 r.succ p).natAbs ≤ D := max_le (h 0) (h r.succ)
  have hh := Nat.size_le_size hi
  exact (smithEuclidPairCounted_bit_work (S.1 0 p) (S.1 r.succ p)).trans (by omega)

/-- A row update grows the entry magnitude bound by at most twice
one plus the bound on the selected column. -/
theorem asp_counted_column_step_magnitude {t d D X : ℕ} (p : Fin d)
    (S : Matrix (Fin (t+1)) (Fin d) ℤ × ℕ) (r : Fin t)
    (h : ∀ i, (S.1 i p).natAbs ≤ D) (hX : ∀ i j, (S.1 i j).natAbs ≤ X) :
    ∀ i j, ((aspCountedColumnStep p S r).1 i j).natAbs ≤ X*(2*(D+1)) := by
  let a := S.1 0 p
  let b := S.1 r.succ p
  let C := (smithEuclidPairCounted a b).1.1
  have hM : max a.natAbs b.natAbs ≤ D := max_le (h 0) (h r.succ)
  have hC (u v : Fin 2) : (C u v).natAbs ≤ D+1 :=
    ((smithEuclidPairCounted_entry_abs a b u v).1).trans (Nat.add_le_add_right hM 1)
  have hlin (u : Fin 2) (j : Fin d) :
      (C u 0 * S.1 0 j + C u 1 * S.1 r.succ j).natAbs ≤ X*(2*(D+1)) := by
    calc
      _ ≤ (C u 0 * S.1 0 j).natAbs + (C u 1 * S.1 r.succ j).natAbs :=
        Int.natAbs_add_le _ _
      _ ≤ (D+1)*X + (D+1)*X := by
        simp only [Int.natAbs_mul]
        exact Nat.add_le_add (Nat.mul_le_mul (hC u 0) (hX 0 j))
          (Nat.mul_le_mul (hC u 1) (hX r.succ j))
      _ = _ := by ring
  intro i j
  simp only [aspCountedColumnStep, materializeMatrix_eq]
  change (rowMix 0 r.succ C S.1 i j).natAbs ≤ _
  unfold rowMix
  split_ifs
  · exact hlin 0 j
  · exact hlin 1 j
  · exact (hX i j).trans (Nat.le_mul_of_pos_right _ (by omega))

/-- Folding actual materialized steps agrees with projecting the
values of the reversible reduction. -/
theorem asp_counted_column_fold_values {t d : ℕ} (p : Fin d)
    (ks : List (Fin t)) (S : ColumnEliminationState (t+1) d) (w : ℕ) :
    (ks.foldl (aspCountedColumnStep p) (S.value,w)).1 =
      (ks.foldl (columnStep p) S).value := by
  induction ks generalizing S w with
  | nil => rfl
  | cons r ks ih =>
    simp only [List.foldl_cons]
    generalize hT : aspCountedColumnStep p (S.value,w) r = T
    have he := asp_counted_column_step_values p S w r
    rw [hT] at he
    have hpair : T = ((columnStep p S r).value,T.2) := Prod.ext he rfl
    rw [hpair]
    exact ih _ _

/-- The selected-column, division-work and magnitude invariants
hold after every prefix of the actual step list. -/
theorem asp_counted_column_fold_bounds {t d D X : ℕ} (p : Fin d) (ks : List (Fin t))
    (S : Matrix (Fin (t+1)) (Fin d) ℤ × ℕ)
    (h : ∀ i, (S.1 i p).natAbs ≤ D) (hX : ∀ i j, (S.1 i j).natAbs ≤ X) :
    let R := ks.foldl (aspCountedColumnStep p) S
    (∀ i, (R.1 i p).natAbs ≤ D) ∧
    R.2 ≤ S.2 + ks.length*(2*D.size+2) ∧
    ∀ i j, (R.1 i j).natAbs ≤ X*(2*(D+1))^ks.length := by
  induction ks generalizing X S with
  | nil => simpa using And.intro h (And.intro (Nat.le_refl S.2) hX)
  | cons r ks ih =>
    let T := aspCountedColumnStep p S r
    obtain ⟨hp,hwork,hmag⟩ := ih T (asp_counted_column_step_selected p S r h)
      (asp_counted_column_step_magnitude p S r h hX)
    refine ⟨hp, ?_, ?_⟩
    · have hw := asp_counted_column_step_work p S r h
      change T.2 ≤ S.2+(2*D.size+2) at hw
      change (ks.foldl (aspCountedColumnStep p) T).2 ≤ S.2+(ks.length+1)*(2*D.size+2)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · intro i j
      exact (hmag i j).trans_eq (by simp only [List.length_cons, pow_succ]; ring)

/-- For a modulus-sized input the counted pass takes at most
`2(n+1)+2` divisions per processed row. For every prefix, the
matrix's signed magnitudes use at most `n+(n+2)r+1` bits. -/
theorem asp_counted_column_prefix_bit_budget {t d : ℕ} (n : ℕ) (p : Fin d)
    (A : Matrix (Fin (t+1)) (Fin d) ℤ) (hA : ∀ i j, (A i j).natAbs ≤ 2^n)
    (ks : List (Fin t)) :
    let R := ks.foldl (aspCountedColumnStep p) (A,0)
    R.2 ≤ ks.length*(2*(n+1)+2) ∧
    ∀ i j, (R.1 i j).natAbs.size ≤ n+(n+2)*ks.length+1 := by
  let R := ks.foldl (aspCountedColumnStep p) (A,0)
  obtain ⟨_,hwork,hmag⟩ := asp_counted_column_fold_bounds (D := 2^n) (X := 2^n)
    p ks (A,0) (fun i => hA i p) hA
  have hD : (2^n).size ≤ n+1 := by
    apply Nat.size_le.mpr
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have hbase : 2*(2^n+1) ≤ 2^(n+2) := by
    have hn : 0 < (2 : ℕ)^n := by positivity
    rw [pow_add (2 : ℕ) n 2]
    omega
  refine ⟨?_,?_⟩
  · change R.2 ≤ 0+ks.length*(2*(2^n).size+2) at hwork
    rw [Nat.zero_add] at hwork
    exact hwork.trans (Nat.mul_le_mul_left _ (by omega : 2*(2^n).size+2 ≤ 2*(n+1)+2))
  · intro i j
    have hm : (R.1 i j).natAbs ≤ 2^(n+(n+2)*ks.length) := by
      calc
        _ ≤ 2^n*(2*(2^n+1))^ks.length := hmag i j
        _ ≤ 2^n*(2^(n+2))^ks.length := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
        _ = _ := by rw [pow_add (2 : ℕ) n ((n+2)*ks.length), pow_mul]
    apply Nat.size_le.mpr
    exact hm.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
