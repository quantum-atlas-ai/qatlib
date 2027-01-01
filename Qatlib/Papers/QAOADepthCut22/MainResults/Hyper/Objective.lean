/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Clause
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The signed objective and its Born expectation

The normalization uses the actual number of hyperedges. The
fraction counts precisely the clauses satisfied in a sampled
computational basis string. No approximate ratio or bound on
random-instance optima is assumed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Definitions Message Circuit

variable {V E : Type} [Fintype E] (H : E → Finset V) (J : E → Bool)

/-- The score before division by the number of clauses. -/
def score (x : V → Bool) : ℝ := ∑ e, (1 + signedSpin H J e x) / 2

/-- The measurement result is a clause count as in Eq. (8.1). -/
theorem score_eq (x : V → Bool) :
    score H J x = ((Finset.univ.filter (fun e => parity (H e) x = spin (J e))).card : ℝ) := by
  have hp (S : Finset V) : parity S x ^ 2 = 1 := by
    rw [parity,← Finset.prod_pow]
    exact Finset.prod_eq_one fun v _ => by cases hv : x v <;> simp [spin]
  rw [score,← Finset.sum_boole]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hh := hp (H e)
  rw [sq_eq_one_iff] at hh
  rcases hh with hh|hh <;> cases he : J e <;> simp [signedSpin,hh,he,spin] <;> norm_num

variable {H} [Fintype V] [DecidableEq V] {k D p : ℕ}

/-- Counting incidences by sites or by hyperedges gives n(D+1)/q. -/
theorem edge_count (hu : uniform H k) (hd : regular H D) :
    Fintype.card E = Fintype.card V * (D+1) / (k+1) := by
  have hc : (∑ e, (H e).card) = ∑ v, (starAt H v).card := by
    calc
      _ = ∑ e, ∑ v : V, if v ∈ H e then 1 else 0 := by
        simp
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [starAt,Finset.sum_boole,Nat.cast_id]
  simp only [hu _,hd _,Finset.sum_const,Finset.card_univ,smul_eq_mul] at hc
  rw [← hc, Nat.mul_div_cancel _ (by omega)]

variable (H) (D)

/-- Expected fraction of satisfied clauses for the full circuit. -/
def fraction (β γ : Fin p → ℝ) : ℝ :=
  (∑ x, probability β γ (cost H J D) x * score H J x) / Fintype.card E

/-- Convert the normalized expected score to per-edge signed observables. -/
theorem fraction_eq (β γ : Fin p → ℝ) :
    fraction H J D β γ =
    (∑ e, (1 + ∑ x, probability β γ (cost H J D) x * signedSpin H J e x) / 2) /
      Fintype.card E := by
  unfold fraction score
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [← mul_div_assoc,← Finset.sum_div,mul_add,mul_one,Finset.sum_add_distrib,probability_total]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
