/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Thermal.ThermalGradient.LocalVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gradient tests and finite descent for thermal minima

[ChenEtAl2023LocalMinima], Lemmas D.2–D.3 and Appendix G. The circuit-to-
Hamiltonian, thermal simulation and gradient estimation bounds are external.
-/

@[expose] public section

namespace Qatlib.Papers.QuantumMinima23.ThermalDescent

open Qatlib.Concepts.ThermalGradient.LocalVariation
open Qatlib.Foundations.PureStateMath

/-- A step using a single allowed jump generator. -/
def axis {m : Nat} (a : Fin m) (t : ℝ) : Fin m → ℝ := fun b => if b = a then t else 0

/-- Lemma D.2 via one-sided quadratic control in each coordinate direction. -/
theorem gradient_bound_of_approxLocal {m : Nat} {energy : (Fin m → ℝ) → ℝ}
    {g : Fin m → ℝ} {c ε : ℝ} (hc : 0 ≤ c)
    (taylor : ∀ a t, 0 ≤ t → energy (axis a t) ≤ energy 0 + t * g a + c * t ^ 2)
    (minimal : ApproxLocal ThermalFeasible energy ε) (a : Fin m) : -ε ≤ g a := by
  obtain ⟨radius, positive, localBound⟩ := minimal
  by_contra! tooNegative
  have gap : 0 < -ε - g a := sub_pos.mpr tooNegative
  have hc' : 0 < 2 * (c + 1) := by linarith
  let t := min radius ((-ε - g a) / (2 * (c + 1)))
  have ht : 0 < t := lt_min positive (div_pos gap hc')
  have feasible : ThermalFeasible (axis a t) := by
    intro b
    unfold axis
    split <;> simp [ht.le]
  have hnorm : l1 (axis a t) = t := by
    simp [l1, axis, apply_ite (fun x : ℝ => |x|), abs_of_nonneg ht.le]
  have lower := localBound (axis a t) feasible (by rw [hnorm]; exact min_le_left _ _)
  rw [hnorm] at lower
  have upper := taylor a t ht.le
  have scaled := (le_div_iff₀ hc').mp (show t ≤ _ from min_le_right _ _)
  have contradictionBound : c * t < -ε - g a := by nlinarith
  have weighted := mul_lt_mul_of_pos_right contradictionBound ht
  nlinarith

/-- Lemma D.3 after evaluating the operator inequality in a state. -/
theorem ground_overlap {m : Nat} (α g : Fin m → ℝ) (hα : ThermalFeasible α)
    (normalized : ∑ a, α a = 1) {ε δ overlap : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (gradientBound : ∀ a, -ε ≤ g a)
    (negativeGradientCondition : (2 * ε / δ) * (1 - overlap) - ε ≤ ∑ a, α a * (-g a)) :
    1 - δ ≤ overlap := by
  have avg : (∑ a, α a * (-g a)) ≤ ε := by
    calc
      _ ≤ ∑ a, α a * ε := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (by linarith [gradientBound a]) (hα a)
      _ = ε := by rw [← Finset.sum_mul, normalized, one_mul]
  have step : ((1 - overlap) * (2 * ε)) / δ ≤ 2 * ε := by
    rw [mul_div_assoc]
    linarith
  have scaled := (div_le_iff₀ hδ).mp step
  have hscale : 0 < 2 * ε := by linarith
  have final : 1 - overlap ≤ δ := by
    by_contra! far
    have greater := mul_lt_mul_of_pos_right far hscale
    exact (not_lt_of_ge (by simpa [mul_comm] using scaled)) greater
  linarith

/-- A gradient estimate within the absolute tolerance leads to a true gradient above
`-ε` when the algorithm stops on that coordinate. -/
theorem stopping_gradient {ε estimate actual : ℝ} (positive : 0 < ε)
    (error : |estimate - actual| < (99 / 10000 : ℝ) * ε)
    (stopped : -(99 / 100 : ℝ) * ε ≤ estimate) : -ε < actual := by
  have bound := (abs_lt.mp error).2
  linarith

/-- The coordinate step of Appendix G gives a uniform energy drop from the
stated gradient error and quadratic upper estimate. -/
theorem coordinate_energy_drop (energy : ℝ → ℝ) {B ε estimate actual : ℝ}
    (hB : 0 < B) (hε : 0 < ε) (chosen : estimate < -(99 / 100 : ℝ) * ε)
    (error : |estimate - actual| < (99 / 10000 : ℝ) * ε)
    (upper : ∀ t, 0 ≤ t → energy t ≤ energy 0 + t * actual + (9 / 2 : ℝ) * B ^ 2 * t ^ 2) :
    energy (-estimate / (9 * B ^ 2)) ≤ energy 0 - ε ^ 2 / (21 * B ^ 2) := by
  let s := -estimate / (9 * B ^ 2)
  have magnitude : (99 / 100 : ℝ) * ε ≤ -estimate := by linarith
  have hs : 0 ≤ s := by
    unfold s
    exact div_nonneg (by linarith) (by positivity)
  have actualBound : actual ≤ (99 / 100 : ℝ) * estimate := by
    linarith [(abs_lt.mp error).1]
  have squared := pow_le_pow_left₀ (show 0 ≤ (99 / 100 : ℝ) * ε by positivity) magnitude 2
  have decrease : ε ^ 2 / (21 * B ^ 2) ≤ ((49 / 900 : ℝ) * estimate ^ 2) / B ^ 2 := by
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg B)
    nlinarith [sq_nonneg ε]
  calc
    energy s ≤ energy 0 + s * actual + (9 / 2 : ℝ) * B ^ 2 * s ^ 2 := upper s hs
    _ ≤ energy 0 + s * ((99 / 100 : ℝ) * estimate) + (9 / 2 : ℝ) * B ^ 2 * s ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left actualBound hs]
    _ = energy 0 - ((49 / 900 : ℝ) * estimate ^ 2) / B ^ 2 := by
      dsimp [s]
      field_simp [hB.ne']
      ring
    _ ≤ _ := sub_le_sub_left decrease _

/-- A finite run with a certified descent of `ε²/(21 B²)` per step satisfies
the iteration bound of Equation (G.10). -/
theorem descent_step_bound (energy : Nat → ℝ) (steps : Nat) {B ε : ℝ}
    (hB : 0 < B) (hε : 0 < ε) (initial : energy 0 ≤ B) (floor : -B ≤ energy steps)
    (drops : ∀ k < steps, energy (k + 1) ≤ energy k - ε ^ 2 / (21 * B ^ 2)) :
    (steps : ℝ) ≤ 42 * B ^ 3 / ε ^ 2 := by
  have telescope (k : Nat) (hk : k ≤ steps) :
      energy k ≤ energy 0 - (k : ℝ) * (ε ^ 2 / (21 * B ^ 2)) := by
    induction k with
    | zero => simp
    | succ k ih =>
        have prev := ih (Nat.le_of_succ_le hk)
        have next := drops k (Nat.lt_of_succ_le hk)
        push_cast
        nlinarith
  have combined := telescope steps le_rfl
  have work : ((steps : ℝ) * ε ^ 2) / (21 * B ^ 2) ≤ 2 * B := by
    rw [mul_div_assoc]
    linarith
  have hden : 0 < 21 * B ^ 2 := mul_pos (by norm_num) (pow_pos hB _)
  apply (le_div_iff₀ (pow_pos hε 2)).2
  have bound := (div_le_iff₀ hden).mp work
  nlinarith

/-- Classical observable output, witnessed by a state satisfying the given local-minimum predicate. -/
def ObservableAnswer {d : Nat} (observable : Operator d) (minimum : Operator d → Prop)
    (ε reported : ℝ) : Prop :=
  -1 ≤ reported ∧ reported ≤ 1 ∧ ∃ ρ : DensityOperator d,
    minimum ρ.val ∧ |reported - expectation observable ρ.val| ≤ ε

end Qatlib.Papers.QuantumMinima23.ThermalDescent
