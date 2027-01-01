/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SuzukiSchedule
public import Qatlib.Papers.RepeatedLind23.MainResults.CoherentGenerator

@[expose] public section

/-!
# Checks on the printed Suzuki scale and the zero-cost limit

The scale after Eq. (54) fails the cubic order condition. In Eq. (63)
a vanishing commutator cost controls splitting error, while the resulting
commuting evolution can still differ maximally from the empty word.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- Substituting the printed exponent at order four fails cubic cancellation.
The recursive word used in `suzuki_run` satisfies the correct condition. -/
theorem scale_check :
    let u := (4 - (4 : ℝ) ^ ((2 * 2 - 1 : ℝ) / 2))⁻¹
    u = -1 / 4 ∧ 4 * u ^ 3 + (1 - 4*u) ^ 3 = 127 / 16 ∧
    4 * recursiveSuzukiScale 0 ^ 3 + (1-4*recursiveSuzukiScale 0) ^ 3 = 0 := by
  have he : (4 : ℝ) ^ ((2 * 2 - 1 : ℝ) / 2) = 8 := by
    rw [show (2 * 2 - 1 : ℝ) / 2 = (1/2 : ℝ) * (3 : ℕ) by norm_num,
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_eq_rpow]
    norm_num
  exact ⟨by rw [he]; norm_num,by rw [he]; norm_num,recursiveSuzukiScale_order_condition 0⟩

/-- The error split before Eq. (62) and Eq. (67) with the equality as printed
already exceeds the full budget. -/
theorem allocation_check {ε εRI : ℝ} (he : 0 < ε) (h : ε = εRI / 2) : ε < εRI := by
  linarith

/-- A nonzero commuting Hamiltonian with no jump action. -/
def clock : GKSL 2 where
  ham := pauliZ
  hamHermitian := QubitPauli.pauliZ_conjTranspose
  jumps _ := 0

theorem clock_matches :
    Thermal.Matches clock (fun _ : Fin 1 => 0) (fun _ => 1/2) := by
  intro X
  change lindbladApply clock X = _
  simp [lindbladApply, clock, Thermal.noise, Thermal.interaction, RIBudgets.commutator,
    Thermal.drift, Matrix.traceRight]
  ext i j
  simp

theorem commuting_cost (τ : ℝ) :
    let H := fun _ : Fin 1 => pauliZ
    let K := family 1 H 0 0 τ
    commCost K = 0 ∧ ∀ δ, segments K τ δ = 1 := by
  have h : Thermal.interaction (0 : Operator 2) = 0 := by
    ext i j
    simp [Thermal.interaction]
  have he : commCost (family 1 (fun _ : Fin 1 => pauliZ) 0 0 τ) = 0 := by
    rw [family_cost]
    simp [couplingCost, bathCost, h, systemCost, pfComm]
  exact ⟨he,fun δ => by simp [segments,he,positiveCeil]⟩

theorem clock_lowering :
    lindbladSemigroup clock (Real.pi/2) CoherentBath.lowering = -CoherentBath.lowering := by
  have he : lindbladMap clock CoherentBath.lowering =
      (-2 * Complex.I) • CoherentBath.lowering := by
    change lindbladApply clock CoherentBath.lowering = _
    simp [lindbladApply, clock, CoherentBath.lowering_left, CoherentBath.lowering_right]
    module
  rw [CoherentBath.flow_eigen he, show ((Real.pi/2 : ℝ) : ℂ) * (-2 * Complex.I) =
    -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

/-- In the exponential-only model an empty word is the identity. -/
theorem empty_error :
    inducedOneNorm (fun X => lindbladSemigroup clock (Real.pi/2) X - X) = 2 := by
  have hu (X : Operator 2) (hx : X.traceNorm ≤ 1) :
      (lindbladSemigroup clock (Real.pi/2) X - X).traceNorm ≤ 2 := by
    refine (Collision.triangle _ _).trans ?_
    linarith [Collision.flow_le clock (by positivity : 0 ≤ Real.pi/2) X]
  refine le_antisymm (Collision.induced_le hu) ?_
  have h := Collision.le_induced (f := fun X => lindbladSemigroup clock (Real.pi/2) X - X)
    hu CoherentBath.lowering_norm.le
  rw [clock_lowering, show -CoherentBath.lowering - CoherentBath.lowering =
    (-2 : ℂ) • CoherentBath.lowering by module, Matrix.traceNorm_smul,
    CoherentBath.lowering_norm] at h
  simpa using h

end Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula
