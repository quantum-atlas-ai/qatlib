/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Squares.Bins
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Explicit failure and resource bounds for perfect-square counts
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Squares

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Adaptive

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend

/-- Run one counting experiment with no knowledge of the square root. -/
def experiment (S : Finset (Fin N)) :=
  law (positive_size N) (pad S) (show 2 ≤ width N from two_le _)

/-- Total success probability under the register measurement law. -/
def success (S : Finset (Fin N)) :=
  ∑ z ∈ correct (width N) S.card, (experiment S).prob z

/-- A putative square root lies in the first half of the register. -/
theorem half_width (hN : 0 < N) {b : ℕ} (ht : b^2 ≤ N) : 2*b ≤ width N := by
  have hb : (b:ℝ) ≤ sqrt N := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast ht
  have he := (mul_le_mul Real.two_le_pi hb (Nat.cast_nonneg _) Real.pi_pos.le).trans
    (width_bounds hN).1
  exact_mod_cast he

/-- The failure probability is at most (64/3) t³/N², with no restriction
on N being a power of two. In particular, fixed perfect squares and every
sequence with t³/N² tending to zero are recovered with vanishing error. -/
theorem square_count (hN : 0 < N) (S : Finset (Fin N)) {b : ℕ} (hs : S.card = b^2) :
    1 - success S ≤ (64/3) * ((S.card:ℝ)^3 / (N:ℝ)^2) := by
  have ht : b^2 ≤ N := hs.symm.trans_le
    ((Finset.card_le_univ S).trans_eq (Fintype.card_fin N))
  have hp : 2 ≤ width N := two_le _
  have hh : (pad S).card = b^2 := (pad_size S).trans hs
  unfold success experiment
  rw [hs]
  by_cases hz : b = 0
  · subst b
    norm_num only [Nat.zero_pow,Nat.cast_zero,zero_pow,zero_div,mul_zero] at hh ⊢
    linarith only [empty_count (positive_size N) (pad S) hp hh]
  have hb := Nat.pos_of_ne_zero hz
  have he := recovery (positive_size N) (pad S) hp hb (half_width hN ht) hh (pad_interior S)
  have hu := sq_le_sq.mpr ((discrepancy hb ht).trans (le_abs_self _))
  rw [Nat.cast_pow]
  rw [show (64/3)*(((b:ℝ)^2)^3/N^2) = (8*(b:ℝ)^3/N)^2/3 by ring]
  linarith only [hu,he]

/-- The sampler has an explicit physical implementation and makes fewer
than 2π√N controlled marked queries. -/
theorem square_cost (hN : 0 < N) (S : Finset (Fin N)) :
    let A := countedAECircuit (width N) (QFTMatrix (population N))
      (⟨0,positive_size N⟩ : Fin (population N))
    (∃ j : ℕ, width N = 2^j) ∧ population N ≤ 4*N ∧ IsUnitaryCircuit A ∧
      QueryCount A = width N - 1 ∧ (QueryCount A:ℝ) < 2*pi*sqrt N ∧
      GateCount A = 5*(width N - 1)+3 := by
  obtain ⟨hq,hg,hu⟩ := counted (positive_size N) (pad S) (show 2 ≤ width N from two_le _)
  refine ⟨shape _,population_le hN,hu,hq,?_,hg⟩
  rw [hq]
  exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans_lt (width_bounds hN).2

end Qatlib.Papers.QSearchBoyer96.MainResults.Squares
