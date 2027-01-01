/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Charge
public import Qatlib.Papers.AdiabVsAnn02.MainResults.TieReference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Leaf probabilities while the root is on

The comparison law from the tied-minimum example applies verbatim to the
root-on energy. It describes missing leaves by independent bits. Its largest
atom controls the rare configurations at which the root can change back.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

open Annealing.Ties

/-- An on-branch leaf proposal is the reference update for missing leaves. -/
theorem leaf_avg (i : Fin n) (b : Bath) (p : Fin n → ℝ) (f : State n → ℝ) :
    avg (ones p) (fun z => step energy proposal ⟨some i,b⟩ f (true,z)) =
      avg (ones (update ⟨i,b⟩ p)) (fun z => f (true,z)) :=
  reference_update p ⟨i,b⟩ (fun z => f (true,z))

/-- The fair law is invariant under exchanging zeros and ones. -/
theorem ones_fair (n : ℕ) : ones (fair n) = fair n := by
  funext i
  norm_num [ones,fair]

/-- The fair initial law meets the marginal bounds at rate one. -/
theorem fair_range (n : ℕ) : Balanced 1 (fair n) := fun _ => ⟨le_rfl,le_rfl⟩

variable {x y : ℝ} {p : Fin n → ℝ}

/-- Cooling without a leaf proposal weakens the lower bound. -/
theorem lower (hp : Balanced x p) (hy : y ≤ x) : Balanced y p :=
  fun i => ⟨(div_le_div_of_nonneg_right hy (by norm_num : (0:ℝ) ≤ 2)).trans (hp i).1,(hp i).2⟩

/-- Before temperature one, every string has exponentially small mass
in the independent reference process. -/
theorem string_bound (hp : Balanced x p) (hx : 1/3 ≤ x) (z : Bits n) :
    law (ones p) z ≤ (5/6:ℝ)^n := by
  have h : law (ones p) z ≤ ∏ _ : Fin n, (5/6:ℝ) := by
    refine prod_le_prod₀ ?_ ?_
    · intro i _
      unfold bern ones
      split <;> linarith [(hp i).1,(hp i).2]
    · intro i _
      unfold bern ones
      split <;> linarith [(hp i).1,(hp i).2]
  simpa only [prod_const,card_univ,Fintype.card_fin] using h

/-- A counting-measure bound transfers to expectations even under the
biased leaf law after a sequence of on-branch updates. -/
theorem average (hp : Balanced x p) (hx : 1/3 ≤ x) {f : Bits n → ℝ}
    (hf : ∀ z, 0 ≤ f z) : avg (ones p) f ≤ (5/6:ℝ)^n * ∑ z, f z := by
  rw [mul_sum]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (string_bound hp hx z) (hf _)

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
