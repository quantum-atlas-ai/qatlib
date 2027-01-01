/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Spread.Single
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Finite search with an observed output at the original degree setting
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Spread

variable {n : ℕ}
open scoped BigOperators
open Readout Physical GridBound

variable {D m k : ℕ} {A : E3Instance n}

open Qatlib.Papers.QAOAOrig14.MainResults
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open FinDist

variable {r : ℕ}

open Real (log)
open Filter

private theorem enough (hx : 10^9 ≤ log D) (hm : 0 < m) :
    16384 * log m ≤ ((shots m * (order D + 1) : ℕ) : ℝ) := by
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hl := Real.log_nonneg hp
  have hs : log m ≤ (shots m : ℝ) := by
    exact (le_mul_of_one_le_left hl hp).trans (Nat.le_ceil _)
  have hn := exponent D
  push_cast at hn ⊢
  rw [mul_comm (shots m : ℝ)]
  exact mul_le_mul (by linarith only [hx,hn]) hs hl (by positivity)

/-- If a single angle need not work at the printed confidence, sampling
the entire grid still suffices. This argument works down to two equations. -/
theorem low_table (hd : 0 < D) (hx : 10^9 ≤ log D) (hm : 2 ≤ A.numEquations)
    (hs : slack D A.numEquations < 2) :
    1 - 1/(A.numEquations:ℝ) ≤ chance A D D (shots A.numEquations) := by
  have hp : 0 < A.numEquations := by omega
  have h := all_rows A D (shots_bound hm).1
  rw [eq_sub_iff_add_eq.mpr h]
  apply sub_le_sub_left
  have hb := power (by norm_num : (0:ℝ) ≤ 1 - 1/16384)
    (by norm_num : (0:ℝ) < 16384) le_rfl hp (enough hx hp)
  refine le_trans ?_ hb
  rw [pow_mul]
  have hn : Fintype.card (Fin (order D + 1)) = order D + 1 := Fintype.card_fin _
  conv_rhs => rhs; rw [← hn,← Finset.card_univ]
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (nonneg _ _ _ _) _) fun i _ => ?_
  exact pow_le_pow_left₀ (nonneg _ _ _ _)
    (mass hd hx hp hs (angle_bound D (order D) i) (Real.pi/4)) _

/-- The integer scan returns a measured assignment meeting (45) with
confidence 1−1/m. It only uses the printed rows, with no cap on D. -/
theorem table (hb : A.BoundedOccurrence D) (hd : 0 < D) (hx : 10^9 ≤ log D)
    (hm : 2 ≤ A.numEquations) :
    1 - 1/(A.numEquations:ℝ) ≤ chance A D D (shots A.numEquations) := by
  rcases lt_or_ge (slack D A.numEquations) 2 with hs|hs
  · exact low_table hd hx hm hs
  obtain ⟨i,hi,he⟩ := equation44 hb hd hx
  let j : Fin (order D + 1) := ⟨i,Nat.lt_succ_of_le hi⟩
  have h := high_single (D := D) hm j ((add_le_add_right hs _).trans he)
  exact h.trans (row_le_chance (shots_bound hm).1 j le_rfl)

/-- For all sufficiently large D, a uniform bound on settings, the
number of actual preparations and the probability of returning a
solution. There is no restriction on how m varies with D. -/
theorem search : ∀ᶠ D : ℕ in atTop, ∀ {n : ℕ} (A : E3Instance n),
    A.BoundedOccurrence D → 2 ≤ A.numEquations →
      ((order D + 1 : ℕ) : ℝ) ≤ 5 * log D ∧
      (Fintype.card (Fin (order D + 1) × Fin (shots A.numEquations)) : ℝ) ≤
        5 * log D * shots A.numEquations ∧
      1 - 1/(A.numEquations:ℝ) ≤ chance A D D (shots A.numEquations) := by
  filter_upwards [large_degree] with D h n A hb hm
  have hu := settings (show 1 ≤ log D by linarith only [h.2])
  refine ⟨hu,?_,table hb h.1 h.2 hm⟩
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

end Qatlib.Papers.QAOABddOcc14.MainResults.Spread
