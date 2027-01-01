/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.HardInstance
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.SignedPerformance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A fully satisfiable instance with bounded QAOA performance

Equation (8.5) lets any signing serve as an upper bound on all
the others. In particular a fully satisfiable instance has the
same expected score as one of the hard signings. This gives a
finite bound uniform in the angles, even if the angles depend
on the signs. For q = 2 its coefficient is √(log 2), distinct
from the Parisi coefficient used asymptotically in Section 8.1.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

open Circuit

variable {V E : Type} [Fintype E] (H : E → Finset V)

/-- The all-positive instance has an assignment of value one per clause. -/
theorem satisfiable :
    score H (fun _ => false) (fun _ => false) = (Fintype.card E : ℝ) ∧
      ∀ x, score H (fun _ => false) x ≤ Fintype.card E := by
  constructor
  · rw [score_eq]
    simp [parity,spin]
  · intro x
    rw [score_eq]
    exact_mod_cast Finset.card_le_univ _

variable [Fintype V] [DecidableEq V] [Nonempty E] {p : ℕ}
  (J : E → Bool) (β γ : Fin p → ℝ)

/-- Any pointwise bound applies to the normalized Born expectation. -/
theorem fraction_le (D : ℕ) {c : ℝ}
    (h : ∀ x, score H J x ≤ c * Fintype.card E) : fraction H J D β γ ≤ c := by
  rw [fraction,div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ x, probability β γ (cost H J D) x * (c * Fintype.card E) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (probability_nonneg _ _ _ _)
    _ = _ := by rw [← Finset.sum_mul,probability_total,one_mul]

/-- A sufficient finite degree for a strict loss on satisfiable inputs. -/
theorem margin_lt_half {k D : ℕ} (h : 2*(k+1) ≤ D+1) : margin k D < 1/2 := by
  have hg : (2:ℝ)*(k+1) ≤ D+1 := by exact_mod_cast h
  have hl : Real.log 2 < 1 := by
    linarith only [Real.log_lt_sub_one_of_pos (show (0:ℝ) < 2 by norm_num) (by norm_num)]
  rw [margin,Real.sqrt_lt' (by norm_num),div_lt_iff₀ (by positivity)]
  linarith only [hg,mul_lt_mul_of_pos_left hl (show 0 < (k:ℝ)+1 by positivity)]

variable [DecidableEq E] {H} {k D : ℕ} [NeZero k]
variable (hu : uniform H k) (hd : regular H D) (hg : largeGirth H p)
include hu hd hg

/-- The same hypergraph with any other signing provides a comparison
against its best classical value. -/
theorem transfer (J' : E → Bool) {c : ℝ}
    (h : ∀ x, score H J' x ≤ c * Fintype.card E) : fraction H J D β γ ≤ c := by
  rw [sign_independent J β γ hu hd hg J']
  exact fraction_le _ _ _ _ _ h

/-- A finite upper bound on the expected fraction for any signing,
without a limit or an external existence theorem. -/
theorem worst_case :
    fraction H J D β γ ≤ 1/2 + margin k D := by
  obtain ⟨J',hJ'⟩ := hard_signing hu hd
  exact transfer J β γ hu hd hg J' hJ'

/-- For D+1 ≥ 2q the all-positive instance has optimum one yet
the expected fraction is strictly smaller for all angle choices. -/
theorem strict_loss (h : 2*(k+1) ≤ D+1) :
    score H (fun _ => false) (fun _ => false) = (Fintype.card E : ℝ) ∧
    fraction H (fun _ => false) D β γ < 1 := by
  refine ⟨(satisfiable H).1,(worst_case _ β γ hu hd hg).trans_lt ?_⟩
  linarith only [margin_lt_half h]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
