/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalCircuit
public import Qatlib.Papers.RepeatedLind23.MainResults.BathGibbs
public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalComparison

@[expose] public section

/-!
# Unitary labels for the collision Hamiltonian

The coefficients may be complex. SELECT absorbs their phases. Only the
system energy is divided by the number of bath labels.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

variable {D L K : ℕ}

/-- A finite list of weighted unitary matrices. -/
structure Terms (D L : ℕ) where
  coeff : Fin L → ℂ
  gate : Fin L → Operator D
  unitary : ∀ i, gate i ∈ Matrix.unitaryGroup _ ℂ

/-- The operator specified by the list. -/
def Terms.op (a : Terms D L) := ∑ i, a.coeff i • a.gate i

/-- System branches, a single free-bath branch and the four Pauli branches
per term in the ladder decomposition. -/
abbrev Label (L K : ℕ) := Fin L ⊕ Unit ⊕ (Fin K × Bool × Bool)

theorem label_count (L K : ℕ) : Fintype.card (Label L K) = L + 4 * K + 1 := by
  simp only [Label, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, Fintype.card_bool]
  ring

/-- A signed complex coefficient for every branch of Eqs. (35)–(39). -/
def weight (m : ℕ) (a : Terms D L) (v : Terms D K) (ω τ : ℝ) : Label L K → ℂ
  | .inl j => (m : ℂ)⁻¹ * a.coeff j
  | .inr (.inl _) => ω
  | .inr (.inr (j,d,b)) =>
    (Real.sqrt τ : ℂ)⁻¹ * (1 / 2) * (if d then star (v.coeff j) else v.coeff j) *
      (if b then (if d then Complex.I else -Complex.I) else 1)

/-- Matrices prior to absorbing each complex phase into SELECT. -/
def branch (a : Terms D L) (v : Terms D K) : Label L K → Joint D
  | .inl j => a.gate j ⊗ₖ (1 : Operator 2)
  | .inr (.inl _) => (1 : Operator D) ⊗ₖ pauliZ
  | .inr (.inr (j,d,b)) =>
    (if d then (v.gate j)ᴴ else v.gate j) ⊗ₖ (if b then pauliY else pauliX)

theorem branch_unitary (a : Terms D L) (v : Terms D K) (j : Label L K) :
    branch a v j ∈ Matrix.unitaryGroup _ ℂ := by
  rcases j with j | _ | ⟨j,d,b⟩
  · exact Matrix.kronecker_mem_unitary (a.unitary j) (one_mem _)
  · exact Matrix.kronecker_mem_unitary (one_mem _) pauliZ_unitary
  · rw [branch]
    apply Matrix.kronecker_mem_unitary
    · split
      · exact adjoint_unitary (v.unitary j)
      · exact v.unitary j
    · split
      · exact pauliY_unitary
      · exact pauliX_unitary

/-- The mass of the unscaled interaction, including its adjoint. -/
def interactionMass (v : Terms D K) := 2 * coefficientMass v.coeff

theorem mass (m : ℕ) (a : Terms D L) (v : Terms D K) (ω τ : ℝ) :
    coefficientMass (weight m a v ω τ) =
      coefficientMass a.coeff / m + |ω| + interactionMass v / Real.sqrt τ := by
  simp only [coefficientMass, interactionMass, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, weight, Bool.false_eq_true,
    ite_true, ite_false, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg τ), norm_neg, norm_star,
    Complex.norm_I, norm_div, norm_one, Complex.norm_ofNat]
  simp only [mul_one, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
