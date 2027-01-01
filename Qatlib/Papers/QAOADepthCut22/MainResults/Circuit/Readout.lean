/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.PathSum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalized readout and rescaling of the diagonal cost

The expectation in the path expansion is the Born expectation of
the output of Eq. (2.1). Adding a constant to the preparation cost
does not change this expectation. Rescaling it rescales the angles
on all layers, as required in the passage from Eq. (2.2) to (2.3).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message
open Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {p : ℕ}

/-- The Born probability of a computational basis string. -/
def probability (β γ : Fin p → ℝ) (c : (V → Bool) → ℝ) (x : V → Bool) : ℝ :=
  ‖state β γ c x‖^2

theorem probability_nonneg (β γ : Fin p → ℝ) (c : (V → Bool) → ℝ) (x : V → Bool) :
    0 ≤ probability β γ c x := sq_nonneg _

/-- The complex amplitude pair equals the actual nonnegative weight. -/
theorem probability_coe (β γ : Fin p → ℝ) (c : (V → Bool) → ℝ) (x : V → Bool) :
    (probability β γ c x : ℂ) = star (state β γ c x) * state β γ c x := by
  unfold probability
  rw [Complex.ofReal_pow, Complex.star_def, Complex.conj_mul']

theorem plus_unit : star (plus V) ⬝ᵥ plus V = 1 := by
  simp only [dotProduct,Pi.star_apply,plus_weight,Finset.prod_const, Finset.card_univ,
    Finset.sum_const,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool]
  rw [Nat.cast_pow,Nat.cast_ofNat,← mul_pow,mul_one_div,div_self (by norm_num),one_pow]

/-- No normalization factor is missing from the actual output. -/
theorem probability_total (β γ : Fin p → ℝ) (c : (V → Bool) → ℝ) :
    ∑ x, probability β γ c x = 1 := by
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  simp only [probability_coe]
  change star (state β γ c) ⬝ᵥ state β γ c = 1
  rw [state,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    show (circuit p β γ c)ᴴ * circuit p β γ c = 1 from (circuit_unitary β γ c).1,
    Matrix.one_mulVec,plus_unit]

/-- Mean of a diagonal observable as a classical weighted sum. -/
theorem expectation_born (β γ : Fin p → ℝ) (c : (V → Bool) → ℝ) (O : (V → Bool) → ℂ) :
    expectation β γ c O = ∑ x, (probability β γ c x : ℂ) * O x := by
  simp only [expectation,probability_coe]

/-- The full Heisenberg expression, with all layers and their adjoints. -/
theorem heisenberg (β γ : Fin p → ℝ) (c : (V → Bool) → ℝ) (O : (V → Bool) → ℂ) :
    expectation β γ c O = star (plus V) ⬝ᵥ
      (((circuit p β γ c)ᴴ * diagonal O * circuit p β γ c) *ᵥ plus V) := by
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec, dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mulVec_diagonal, Pi.star_apply]
  unfold state
  ring

/-- Translating the cost contributes only a global phase. Multiplying
it by a real constant is equivalent to rescaling every `γ`. -/
theorem affine_cost (β γ : Fin p → ℝ) (c : (V → Bool) → ℝ)
    (O : (V → Bool) → ℂ) (a b : ℝ) :
    expectation β γ (fun x => a*c x+b) O =
      expectation β (fun r => a*γ r) c O := by
  rw [path_sum,path_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [pathPhase_layers,pathPhase_layers]
  congr 2
  refine Finset.prod_congr rfl fun r _ => ?_
  congr 1
  push_cast
  ring

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
