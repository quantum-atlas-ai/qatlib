/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.WalkInput

@[expose] public section

/-!
# Three coordinates of the actual prepared-reflection walk

The first three labels of the spin example have identical prepared
amplitudes. Their SELECT phases are distinct. Reflection subtracts the
same common scalar from these three output coordinates.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.WalkInput

open Matrix
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Papers.RepeatedLind23.MainResults.Signal

/-- System and bath basis. -/
abbrev Pair := Fin 2 × Fin 2

/-- Joint labels and target, before any dilation. -/
abbrev Index := Label 3 1 × Pair

/-- The physical SELECT with all coefficient phases included. -/
def selector (τ : ℝ) : Matrix Index Index ℂ :=
  select (phaseAbsorbed (coefficients τ) (branch system spin))

/-- The prepared input embedding on the same decomposition. -/
def signal (τ : ℝ) : Matrix Index Pair ℂ :=
  prepareLift (coefficientAmplitude (coefficients τ))

/-- The walk in Eqs. (46) and (47) without a flag register. -/
def raw (τ : ℝ) : Matrix Index Index ℂ := mirror (signal τ) * selector τ

/-- The prepared vector on the normalized eigenbranch. -/
def prepared (τ : ℝ) : QState Index := signal τ *ᵥ input

/-- Common amplitude of the three system terms in the prepared label. -/
def common (τ : ℝ) : ℂ := (Real.sqrt (1 / coefficientMass (coefficients τ)) : ℂ)

/-- The system-term amplitude is nonzero. -/
theorem common_ne (τ : ℝ) : common τ ≠ 0 := by
  have h := mass_positive τ
  unfold common
  exact_mod_cast (Real.sqrt_pos.mpr (one_div_pos.mpr h)).ne'

/-- The first three coefficients each have unit mass before normalization. -/
theorem system_weight (τ : ℝ) (j : Fin 3) : coefficients τ (.inl j) = 1 := by
  simp [coefficients,weight,system]

/-- All three system coordinates use the same preparation weight. -/
theorem system_amplitude (τ : ℝ) (j : Fin 3) :
    coefficientAmplitude (coefficients τ) (.inl j) = common τ := by
  rw [coefficientAmplitude,system_weight,norm_one,common]

private theorem lift_action {J H : Type} [Fintype H] [DecidableEq H] (a : J → ℂ)
    (v : H → ℂ) (j : J) (i : H) :
    (prepareLift (I := H) a *ᵥ v) (j,i) = a j * v i := by
  simp [Matrix.mulVec,dotProduct,prepareLift,ite_mul]

/-- The normalized eigenvector with the prepared label is itself normalized. -/
theorem prepared_normalized (τ : ℝ) : Normalized (prepared τ) := by
  have h : Normalized (coefficientAmplitude (coefficients τ)) := by
    rw [normalized_iff_inner_self]
    exact coefficientAmplitude_normalized _ (mass_positive τ)
  have he : prepared τ = TensorState (coefficientAmplitude (coefficients τ)) input := by
    funext ⟨j,i⟩
    exact lift_action _ _ _ _
  rw [he]
  exact normalized_tensorState h input_normalized

/-- Coordinate on one of the system labels and physical basis state 00. -/
def entry (x : QState Index) (j : Fin 3) := x (.inl j,0,0)

/-- Every selected coordinate of the input is the same nonzero number. -/
theorem prepared_entries (τ : ℝ) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ j, entry (prepared τ) j = d := by
  refine ⟨common τ * input (0,0),mul_ne_zero (common_ne τ) ?_,?_⟩
  · simp [input,TensorState,Uniform]
  intro j
  rw [entry,prepared,signal,lift_action,system_amplitude]

private theorem select_action {J H : Type} [Fintype H] [Fintype J] [DecidableEq J]
    (U : J → Matrix H H ℂ) (v : J × H → ℂ) (j : J) (i : H) :
    (select U *ᵥ v) (j,i) = (U j *ᵥ fun k => v (j,k)) i := by
  simp [Matrix.mulVec,dotProduct,select,Fintype.sum_prod_type,ite_mul]

/-- SELECT acts on the three coordinates by phases 1, i and −i. -/
theorem select_entries (τ : ℝ) (x : QState Index) (j : Fin 3) :
    entry (selector τ *ᵥ x) j = phase j * entry x j := by
  rw [entry,selector,select_action,phaseAbsorbed,system_weight]
  simp [coefficientPhase,branch,system,gate,Matrix.mulVec,dotProduct,
    Fintype.sum_prod_type,Matrix.one_apply,Matrix.diagonal_apply,entry]

/-- Reflection after SELECT subtracts an identical quantity in all three coordinates. -/
theorem raw_entries (τ : ℝ) (x : QState Index) :
    ∃ b : ℂ, ∀ j, entry (raw τ *ᵥ x) j = phase j * entry x j - b := by
  let y := selector τ *ᵥ x
  let v := (signal τ)ᴴ *ᵥ y
  refine ⟨2 * (common τ * v (0,0)),?_⟩
  intro j
  rw [raw, ← Matrix.mulVec_mulVec,mirror,Matrix.sub_mulVec,Matrix.one_mulVec,
    Matrix.smul_mulVec,← Matrix.mulVec_mulVec]
  change entry (selector τ *ᵥ x) j - 2 * (signal τ *ᵥ v) (.inl j,0,0) = _
  rw [select_entries,signal,lift_action,system_amplitude]

end Qatlib.Papers.RepeatedLind23.MainResults.WalkInput
