/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.DigitDissip21.DigitalCycle
public import Qatlib.Concepts.Dynamics.OpenSystems.LindbladFlow.GkslSemigroup.LindbladSemigroupCoreDefs
public import Qatlib.Concepts.Information.Channels.ReferenceError.DensityToRaw.ChannelTraceContraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trace-distance tolerances for digital thermalization

[MetcalfEtAl2021DigitalDissipation], Section IV, identifies finite-bath
and Suzuki–Trotter errors. A bound on the trace-distance difference of
the channels controls the error after a finite number of sweeps. If the
ideal sweep contracts distances to its Gibbs fixed point with factor
strictly below one, the perturbation budget is geometric.
-/

@[expose] public section

namespace Qatlib.Papers.DigitDissip21

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.GibbsMetropolis.RationalBath
open Qatlib.Concepts.QuantumGibbs.DetailedBalance
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.ReferenceError.DensityToRaw
open scoped ComplexOrder

variable {D : ℕ}

private theorem distance_triangle (x y z : Operator D) :
    traceDistance x z ≤ traceDistance x y + traceDistance y z := by
  have h := Matrix.traceNorm_add_le (x - y) (y - z)
  rw [sub_add_sub_cancel] at h
  unfold traceDistance
  linarith

private theorem distance_nonneg (x y : Operator D) : 0 ≤ traceDistance x y :=
  div_nonneg (Matrix.traceNorm_nonneg _) (by norm_num)

private theorem distance_self (x : Operator D) : traceDistance x x = 0 := by
  rw [traceDistance, sub_self, Matrix.traceNorm_zero, zero_div]

/-- Quantum channels are trace-distance nonexpansive on density operators. -/
theorem channel_distance_le (C : QuantumChannel D D) {x y : Operator D}
    (hx : IsDensityOperator x) (hy : IsDensityOperator y) :
    traceDistance (C.map x) (C.map y) ≤ traceDistance x y := by
  have h := channel_hermitian_trace_contraction C (hx.1.isHermitian.sub hy.1.isHermitian)
  rw [map_sub] at h
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- Iterate the same reset-and-discard sweep. -/
noncomputable def run (C : QuantumChannel D D) (ρ : Operator D) : ℕ → Operator D
  | 0 => ρ
  | n + 1 => C.map (run C ρ n)

/-- All iterates of a density input remain density operators. -/
theorem run_is_density (C : QuantumChannel D D) {ρ : Operator D}
    (hρ : IsDensityOperator ρ) (n : ℕ) : IsDensityOperator (run C ρ n) := by
  induction n with
  | zero => exact hρ
  | succ n ih => exact C.preservesDensity ih

/-- An exact fixed point remains fixed after any number of sweeps. -/
theorem run_fixed (C : QuantumChannel D D) {σ : Operator D} (hσ : C.map σ = σ)
    (n : ℕ) : run C σ n = σ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, ih, hσ]

/-- A uniform bound on the difference between two implementations of one sweep. -/
def SweepError (digital ideal : QuantumChannel D D) (ε : ℝ) : Prop :=
  ∀ ρ : Operator D, IsDensityOperator ρ → traceDistance (digital.map ρ) (ideal.map ρ) ≤ ε

/-- Replacing two stages with approximations adds the two trace-distance budgets. -/
theorem comp_error {digital₁ digital₂ ideal₁ ideal₂ : QuantumChannel D D} {ε₁ ε₂ : ℝ}
    (h₁ : SweepError digital₁ ideal₁ ε₁) (h₂ : SweepError digital₂ ideal₂ ε₂) :
    SweepError (digital₂.comp digital₁) (ideal₂.comp ideal₁) (ε₁ + ε₂) := by
  intro ρ hρ
  change traceDistance (digital₂.map (digital₁.map ρ)) (ideal₂.map (ideal₁.map ρ)) ≤ ε₁ + ε₂
  have hDigital := digital₁.preservesDensity hρ
  have hIdeal := ideal₁.preservesDensity hρ
  have htri := distance_triangle (digital₂.map (digital₁.map ρ))
    (ideal₂.map (digital₁.map ρ)) (ideal₂.map (ideal₁.map ρ))
  have hcon := channel_distance_le ideal₂ hDigital hIdeal
  linarith [h₁ ρ hρ, h₂ _ hDigital]

/-- One implemented reset-and-discard cycle, with its ideal comparison channel
and its own uniform trace-distance tolerance. -/
structure CycleApproximation (D : ℕ) where
  digital : QuantumChannel D D
  ideal : QuantumChannel D D
  tolerance : ℝ
  accurate : SweepError digital ideal tolerance

/-- Composing an ordered list of cycles sums their individual tolerances. -/
theorem sweep_error_of_cycle_errors (cycles : List (CycleApproximation D)) :
    SweepError (sweep D (cycles.map CycleApproximation.digital))
      (sweep D (cycles.map CycleApproximation.ideal))
      (cycles.map CycleApproximation.tolerance).sum := by
  induction cycles with
  | nil =>
    intro ρ _
    exact (distance_self _).le
  | cons cycle rest ih =>
    exact comp_error cycle.accurate ih

/-- Without an extra mixing condition, the state error grows at most linearly in the number
of sweeps. -/
theorem run_error {digital ideal : QuantumChannel D D} {ε : ℝ} (hε : SweepError digital ideal ε)
    {ρ : Operator D} (hρ : IsDensityOperator ρ) (n : ℕ) :
    traceDistance (run digital ρ n) (run ideal ρ n) ≤ (n : ℝ) * ε := by
  induction n with
  | zero => simp [run, distance_self]
  | succ n ih =>
      have hd := run_is_density digital hρ n
      have hi := run_is_density ideal hρ n
      have htri := distance_triangle (digital.map (run digital ρ n))
        (ideal.map (run digital ρ n)) (ideal.map (run ideal ρ n))
      have hcon := channel_distance_le ideal hd hi
      rw [run, run, Nat.cast_succ]
      linarith [hε _ hd]

/-- For a detailed-balanced ideal sweep, approximating the sweep perturbs an initial Gibbs
state by at most `n * ε` after `n` sweeps. -/
theorem run_gibbs_error (hD : 0 < D) (E : Fin D → ℝ) (β : ℝ)
    (cycles : List (QuantumChannel D D)) {digital : QuantumChannel D D} {ε : ℝ}
    (hDB : QuantumDetailedBalance (sweep D cycles).map (diagonalGibbsDensity D hD E β))
    (hε : SweepError digital (sweep D cycles) ε) (n : ℕ) :
    traceDistance (run digital (diagonalGibbsDensity D hD E β) n)
      (diagonalGibbsDensity D hD E β) ≤ (n : ℝ) * ε := by
  have h := run_error hε (diagonal_gibbs_weight_density D hD E β).2.2 n
  rw [run_fixed _ (sweep_fixes_gibbs hD E β cycles hDB) n] at h
  exact h

/-- The accumulated weight of a unit perturbation with one contraction per sweep. -/
def geometricWeight (κ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 + κ * geometricWeight κ n

/-- The geometric weight is bounded by the inverse of the contraction deficit. -/
theorem geometric_weight_le {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ₁ : κ < 1) (n : ℕ) :
    geometricWeight κ n ≤ 1 / (1 - κ) := by
  have hd : 0 < 1 - κ := sub_pos.mpr hκ₁
  induction n with
  | zero => exact div_nonneg zero_le_one hd.le
  | succ n ih =>
      rw [geometricWeight]
      calc
        1 + κ * geometricWeight κ n ≤ 1 + κ * (1 / (1 - κ)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hκ₀)
        _ = 1 / (1 - κ) := by field_simp; ring

/-- The ideal sweep contracts towards a specified reference by a supplied factor. -/
def ContractsTo (ideal : QuantumChannel D D) (σ : Operator D) (κ : ℝ) : Prop :=
  ∀ ρ : Operator D, IsDensityOperator ρ →
    traceDistance (ideal.map ρ) σ ≤ κ * traceDistance ρ σ

/-- An arbitrary initial state retains its contracted initial error plus the geometric
perturbation budget. -/
theorem run_error_to_reference {digital ideal : QuantumChannel D D} {ρ σ : Operator D}
    (hρ : IsDensityOperator ρ) {κ ε : ℝ} (hκ : 0 ≤ κ)
    (hcon : ContractsTo ideal σ κ) (hε : SweepError digital ideal ε) (n : ℕ) :
    traceDistance (run digital ρ n) σ ≤
      κ ^ n * traceDistance ρ σ + ε * geometricWeight κ n := by
  induction n with
  | zero => simp [run, geometricWeight]
  | succ n ih =>
      have hn := run_is_density digital hρ n
      rw [run, pow_succ, geometricWeight]
      calc
        traceDistance (digital.map (run digital ρ n)) σ ≤
            ε + κ * traceDistance (run digital ρ n) σ :=
          (distance_triangle _ (ideal.map (run digital ρ n)) _).trans
            (add_le_add (hε _ hn) (hcon _ hn))
        _ ≤ ε + κ * (κ ^ n * traceDistance ρ σ + ε * geometricWeight κ n) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hκ)
        _ = _ := by ring

/-- Repeating the implemented sweep uses each cycle once per pass. The same ordered
list determines the trace-distance bias, with a supplied ideal contraction factor. -/
theorem thermalization_cycle_budget (cycles : List (CycleApproximation D))
    {ρ σ : Operator D} (hρ : IsDensityOperator ρ) {κ : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ < 1)
    (hcon : ContractsTo (sweep D (cycles.map CycleApproximation.ideal)) σ κ) (n : ℕ) :
    traceDistance (run (sweep D (cycles.map CycleApproximation.digital)) ρ n) σ ≤
        κ ^ n * traceDistance ρ σ + (cycles.map CycleApproximation.tolerance).sum / (1 - κ) ∧
      ((List.replicate n cycles).flatten).length = n * cycles.length := by
  have hsum (cs : List (CycleApproximation D)) : 0 ≤ (cs.map CycleApproximation.tolerance).sum := by
    induction cs with
    | nil => simp
    | cons cycle rest ih =>
      exact add_nonneg ((distance_nonneg _ _).trans (cycle.accurate ρ hρ)) ih
  constructor
  · refine (run_error_to_reference hρ hκ hcon (sweep_error_of_cycle_errors cycles) n).trans ?_
    simpa only [div_eq_mul_inv, one_mul] using add_le_add_right
      (mul_le_mul_of_nonneg_left (geometric_weight_le hκ hκ₁ n) (hsum cycles))
      (κ ^ n * traceDistance ρ σ)
  · induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- A uniform one-sweep tolerance sets the possible bias of a fixed point of the implemented
channel. -/
theorem stationary_bias {digital ideal : QuantumChannel D D} {σ τ : Operator D}
    (hτ : IsDensityOperator τ) (hFixed : digital.map τ = τ)
    {κ ε : ℝ} (hκ : κ < 1) (hcon : ContractsTo ideal σ κ) (hε : SweepError digital ideal ε) :
    traceDistance τ σ ≤ ε / (1 - κ) := by
  have htri := distance_triangle (digital.map τ) (ideal.map τ) σ
  have hStep := hε τ hτ
  rw [hFixed] at htri
  rw [hFixed] at hStep
  apply (le_div_iff₀ (sub_pos.mpr hκ)).2
  linarith [hStep, hcon τ hτ]

/-- A strict contraction towards a density operator allows only one density fixed point. -/
theorem unique_fixed_of_contraction {ideal : QuantumChannel D D} {σ τ : Operator D}
    (hτ : IsDensityOperator τ) (hFixed : ideal.map τ = τ) {κ : ℝ}
    (hκ : κ < 1) (hcon : ContractsTo ideal σ κ) : τ = σ := by
  have hself : SweepError ideal ideal 0 := fun ρ _ => le_of_eq (distance_self (ideal.map ρ))
  have hzero := le_antisymm (by simpa using stationary_bias hτ hFixed hκ hcon hself)
    (distance_nonneg τ σ)
  unfold traceDistance at hzero
  exact sub_eq_zero.mp ((Matrix.traceNorm_zero_iff _).mp (by linarith))

end Qatlib.Papers.DigitDissip21
