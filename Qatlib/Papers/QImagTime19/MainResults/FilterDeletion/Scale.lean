/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterDeletion.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# An explicit smallness condition for overlapping filter lists
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterDeletion

open Finset

variable {ι : Type} [DecidableEq ι] {P Q D E B : Finset ι}
  {i : ι} {a : ι → Finset ι} {d : ℕ} {b : ℝ}
variable {U : Finset ι} {w : ι → ℝ} {X : Finset ι → Finset ι → ℂ}

private theorem power_linear (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (1+x)^n * (1-n*x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_assoc,Nat.cast_succ]
    have hd : (1+x)*(1-(n+1)*x) ≤ 1-n*x := by
      nlinarith only [show 0 ≤ ((n:ℝ)+1)*x^2 from by positivity]
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans ih

theorem power_bound {n : ℕ} (hb : 0 ≤ b) (h : 32*n*b ≤ 1) :
    (1+16*b)^n ≤ 2 := by
  have hu : 1/2 ≤ 1-n*(16*b) := by linarith only [h]
  have hp := (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ (1+16*b)^n)).trans (power_linear n _ (by positivity))
  linarith only [hp]

omit [DecidableEq ι] in
/-- A sufficient bound involving only the maximum number of
overlapping updates per physical filter. -/
theorem weak_of_degree {n : ℕ} (hn : 0 < n) (hb : 0 ≤ b) (h : 32*n*b ≤ 1)
    (hd : ∀ i ∈ U, (a i).card ≤ n) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i ∈ U, w i ≤ b) :
    Weak U a w b := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : b ≤ 1/32 := by linarith only [h,mul_le_mul_of_nonneg_right hp hb]
  refine ⟨hb,hs,hw,hu,?_⟩
  intro i hi
  exact (pow_le_pow_right₀ (by linarith only [hb] : 1 ≤ 1+16*b)
    (hd i hi)).trans (power_bound hb h)

/-- Only the number of updates touching the observed region is needed
to price a final test. The bound has no factor growing with the number
of qubits or with the total number of nonoverlapping filters. -/
theorem local_error {n s : ℕ} (hw : Weak U a w b) (hx : Laws U a w X)
    (hd : D ⊆ U) (hp : i ∉ D) (ha : Away a B d {i})
    (hi : w i ≤ 1) (hc : (a i).card ≤ n*s) (hs : 32*n*b ≤ 1) :
    2^d*‖X {i} D - X {i} (D \ B)‖ ≤ 2*2^s := by
  refine (delete hw hx hd (disjoint_singleton_left.mpr hp) ha).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [capacity,prod_singleton]
  have hh := (card_le_card (active_single a D i)).trans hc
  refine (mul_le_mul hi (pow_le_pow_right₀ hw.base hh)
    (pow_nonneg (zero_le_one.trans hw.base) _) zero_le_one).trans ?_
  rw [one_mul,pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hw.base) _)
    (power_bound hw.nonneg hs) _

end Qatlib.Papers.QImagTime19.MainResults.FilterDeletion
