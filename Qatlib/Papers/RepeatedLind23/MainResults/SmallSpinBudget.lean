/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SmallSpinRun

@[expose] public section

/-!
# Why a uniform strength bound must retain the cubic term

The frequency and the jump are scaled together. The leading cubic term
in Eq. (23) cannot uniformly be absorbed into the fourth power in Eqs.
(25) and (16) when the strength approaches zero. This family has a
stationary, energy-diagonal bath.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.SmallSpin

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath (lowering lowering_norm)
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)

/-- Bath state and energy at the common inverse-temperature scale. -/
theorem gibbs {g : ℝ} (hg : 0 < g) :
    let β := Real.log 3 / (2*g)
    Thermal.ground (β * (2*g)) = 3/4 ∧
    Thermal.energy (-g) + (g : ℂ) • (1 : Operator 2) =
      (2 * (g : ℂ)) • (Thermal.lowerᴴ * Thermal.lower) := by
  intro β
  rw [show β * (2*g) = Real.log 3 by unfold β; field_simp,
    Paired.finite_temperature.1,← Paired.finite_temperature.2,
    Thermal.energy,Thermal.energy]
  push_cast
  exact ⟨rfl,by module⟩

theorem norm_bound (g : ℝ) : lindbladOneNorm (model g) ≤ 2 * g^2 := by
  refine (generator_norm_le _).trans ?_
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp only [model,ite_true,norm_zero,mul_zero,zero_add]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (pow_le_pow_left₀ (norm_nonneg _) (jump_norm g) 2).trans (sq_abs g).le
  · intro i _ hi
    simp [model,hi]

/-- Physical strength used in Eq. (16), measured before scaling the interaction. -/
def magnitude (g : ℝ) (_ : Fin 1) := Thermal.strength (model g).ham (jump g) (-g)

theorem budget (g : ℝ) :
    lindbladOneNorm (model g) ^ 2 + 1 * maxGamma4 (by decide) (magnitude g) ≤ 5 * g ^ 4 := by
  have h : maxGamma4 (by decide) (magnitude g) ≤ g ^ 4 := by
    unfold maxGamma4
    apply Finset.sup'_le
    intro i _
    rw [magnitude,strength,Even.pow_abs (by decide : Even 4)]
  linarith only [pow_le_pow_left₀ (generator_nonneg _) (norm_bound g) 2,h]

/-- Given any proposed universal multiplier, this single physical instance
violates all three budgets at every positive pass count. -/
theorem uniform_failure {C : ℝ} (hc : 0 < C) :
    ∃ g : ℝ, 0 < g ∧ g ≤ 1 ∧
      Thermal.Matches (model g) (fun _ : Fin 1 => jump g) (fun _ => 3/4) ∧
      ∀ n : ℕ, 0 < n →
        C * theorem2Budget (by decide) (model g) (magnitude g) (1/16) n < error g n ∧
        ∀ ε : ℝ, 0 < ε → error g n ≤ ε →
          C * iterBudget (by decide) (model g) (magnitude g) (1/16) ε < n ∧
          C * mapBudget (by decide) (model g) (magnitude g) (1/16) ε < n := by
  let g := 1 / (12 * (12 + 5*C))
  have hg : 0 < g := by unfold g; positivity
  have hu : g ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hv : 12 * (12 + 5*C) * g = 1 := by unfold g; field_simp
  have hk : C * (5 * g^4) < g^3 / 12 - 11*g^4 := by
    linarith only [congrArg (fun x : ℝ => x * g^3) hv, pow_pos hg 4]
  refine ⟨g,hg,hu,matched g,?_⟩
  intro n hn
  have h : C * theorem2Budget (by decide) (model g) (magnitude g) (1/16) n < error g n := by
    refine lt_of_lt_of_le ?_ (lower hg hu hn)
    have hs := mul_lt_mul_of_pos_right
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (budget g) hc.le) hk)
      (by positivity : (0 : ℝ) < (1/16)^2/n)
    rw [theorem2Budget,Nat.cast_one]
    unfold lindbladOneNorm at hs
    linarith only [hs]
  refine ⟨h,?_⟩
  intro ε he he'
  have h' := h.trans_le he'
  unfold theorem2Budget at h'
  unfold iterBudget mapBudget lindbladOneNorm
  norm_num only [Nat.cast_one, one_mul, one_pow] at h' ⊢
  field_simp at h' ⊢
  constructor <;> linarith only [h']

end Qatlib.Papers.RepeatedLind23.MainResults.SmallSpin
