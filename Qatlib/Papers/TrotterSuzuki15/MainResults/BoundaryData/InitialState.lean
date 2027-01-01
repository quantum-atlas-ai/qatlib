/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.SeriesBudget
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The true initial-state local error and the missing shifted input
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Obstruction
open Population
variable {α β D E η δ : ℝ} {r : ℕ}


variable {c h : ℝ}

/-- Norm of the actual one-step error on the indicated input.
The step size is h and the implementation is a single recursive
block of fixed order 2(k+1). -/
def localError (q k : ℕ) (U : ℝ → Gate (Hilbert 1)) (h : ℝ) (z : Hilbert 1) :=
  ‖U h z - product (word q k 1 h) z‖

/-- Applying the inverse block gives exactly the error norm
defined with W†U−I in the paper. -/
theorem inverse_error (q k : ℕ) (U : ℝ → Gate (Hilbert 1)) (h : ℝ) (z : Hilbert 1) :
    localError q k U h z = ‖(product (word q k 1 h)).symm (U h z) - z‖ := by
  rw [← (product (word q k 1 h)).norm_map ((product (word q k 1 h)).symm (U h z) - z),
    map_sub,LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- A fixed number input has a local error coefficient
independent of the subsequently chosen trajectory cutoff. -/
theorem local_number (hq : 2 ≤ q) (k m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, m+1 ≤ n → ∀ h : ℝ, Short q (width n) h →
      ∀ U, Solves (generators q).sum U →
        localError q k U h (inclusion 1 (mode m)) ≤ B*h^(2*(k+1)+1) := by
  obtain ⟨C,hC,hl⟩ := word_local hq k
  let s := width ((m+1:ℕ):ℝ)
  have hs : 1 ≤ s := width_ge (by exact_mod_cast Nat.le_add_left 1 m)
  have hs₀ := zero_lt_one.trans_le hs
  obtain ⟨j,hj,hw,hn⟩ := (number_mode m).low
  refine ⟨C*s^(2*q+2*(k+1)*(q-2)),by positivity,fun n hm h hh U hu => ?_⟩
  have hd : Short q s h := by
    have hle : s ≤ width n :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) (by norm_num)
    exact ⟨hh.1,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀.le hle _) hh.1).trans hh.2⟩
  exact (hl s hs h hd j hj _ hw hn U hu).trans_eq (by ring)

/-- At all sufficiently large cutoffs the first term of the
displayed series dominates the exact local error on the fixed
initial number input. This statement concerns that input alone. -/
theorem initial_dominated (hq : 2 ≤ q) (k m : ℕ) (hc : 1 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ h : ℝ, Short q (width n) h →
      ∀ U, Solves (generators q).sum U →
        localError q k U h (inclusion 1 (mode m)) ≤ initialTerm q k n c h := by
  obtain ⟨B,_,hb⟩ := local_number hq k m
  obtain ⟨M,hM⟩ := exists_nat_gt B
  refine ⟨max (m+1) M,fun n hn h hh U hu => ?_⟩
  have hm := (le_max_left _ _).trans hn
  have hw : 1 ≤ width n := width_ge (by exact_mod_cast (show 1 ≤ n by omega))
  have hi : B ≤ width n^(2*q+2*(k+1)*(q-2)) := by
    have hl : B ≤ (n:ℝ) := hM.le.trans (by exact_mod_cast (le_max_right _ _).trans hn)
    refine hl.trans ?_
    exact (width_four (Nat.cast_nonneg n)).ge.trans
      (pow_le_pow_right₀ hw (by omega))
  refine (hb n hm h hh U hu).trans ?_
  rw [initialTerm,mul_right_comm (prefactor k c ^ _)]
  exact mul_le_mul_of_nonneg_right (hi.trans (le_mul_of_one_le_left
    (by have := zero_lt_one.trans_le hw; positivity) (one_le_pow₀ (prefactor_ge k hc))))
      (pow_nonneg hh.1 _)

/-- If the complete error exceeds r times a proposed local
bound, that bound fails at some exact intermediate state. -/
theorem missed_input (hu : Solves (generators q).sum U) (hr : 0 < r)
    (hb : (r:ℝ)*C < ‖U t z - product (word q k r t) z‖) :
    ∃ j : ℕ, j < r ∧ C < localError q k U (t/r) (U (j*(t/r)) z) := by
  by_contra! hh
  apply hb.not_ge
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    accumulate_errors (k := k) (t := t) (z := z) hu hr (fun _ => C) hh

end Obstruction

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
