/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ExecutionSchedule
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.LieStrang.CommutatorProductFormula
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RelabelOperatorNorm

@[expose] public section

/-!
# A first-order exponential word on the actual system and bath

Relabel the product register for the finite-family Lie theorem and
transport its unitary, word length and operator error back together.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.TrotterFormula.LieStrang

variable {D L : ℕ}

/-- Flatten the two registers only for the finite-family product-formula API. -/
def pack (D : ℕ) : Joint D ≃ₐ[ℂ] Operator (D*2) :=
  Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv

theorem pack_norm (X : Joint D) : ‖pack D X‖ = ‖X‖ :=
  l2_norm_relabelGate finProdFinEquiv X

theorem pack_adjoint (X : Joint D) : pack D Xᴴ = (pack D X)ᴴ :=
  (Matrix.conjTranspose_reindex _ _ _).symm

theorem pack_hermitian {X : Joint D} (h : X.IsHermitian) : (pack D X).IsHermitian := by
  rw [Matrix.IsHermitian, ← pack_adjoint, h.eq]

theorem pack_pulse (X : Joint D) (τ : ℝ) :
    pack D (pulse X τ) = HamiltonianEvolution (pack D X) τ := by
  have hc : Continuous (pack D) := (pack D).toLinearMap.continuous_of_finiteDimensional
  unfold pulse Collision.exponent HamiltonianEvolution
  rw [NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (pack D) hc _
    (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _), map_smul, neg_mul]

theorem unpack_unitary {Y : Operator (D*2)} (h : Y ∈ Matrix.unitaryGroup _ ℂ) :
    (pack D).symm Y ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at h ⊢
  apply (pack D).injective
  rw [map_mul, pack_adjoint, AlgEquiv.apply_symm_apply, map_one, h]

/-- Ordered sum of pairwise commutator costs in Theorem 6. -/
def commCost (H : Fin L → Joint D) :=
  ∑ i : Fin L, ∑ j : Fin L, if i < j then ‖pfComm (H i) (H j)‖ else 0

theorem comm_nonneg (H : Fin L → Joint D) : 0 ≤ commCost H := by
  unfold commCost
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity

theorem packed_comm (H : Fin L → Joint D) :
    pfCommutatorSum (fun i => pack D (H i)) = commCost H := by
  unfold pfCommutatorSum commCost
  simp only [pfComm, ← map_mul, ← map_sub, pack_norm]

/-- The segmented chronological word in the public product-formula API. -/
def lieWord (H : Fin L → Joint D) (τ : ℝ) (r : ℕ) :=
  pfFamilyWord (fun i => pack D (H i)) τ r

/-- Execute the labelled word and undo the index relabelling. -/
def lie (H : Fin L → Joint D) (τ : ℝ) (r : ℕ) : Joint D :=
  (pack D).symm (pfInterpret (lieWord H τ r))

theorem lie_spec {H : Fin L → Joint D} (h : ∀ j, (H j).IsHermitian) (τ : ℝ)
    {r : ℕ} (hr : 0 < r) :
    lie H τ r ∈ Matrix.unitaryGroup _ ℂ ∧ (lieWord H τ r).length = L*r ∧
    ‖pulse (∑ j, H j) τ - lie H τ r‖ ≤ τ ^ 2 / (2*r) * commCost H := by
  let A := fun i => pack D (H i)
  have ha (i) := pack_hermitian (h i)
  obtain ⟨hu,hl,_,_⟩ := product_formula_actual_word_and_tariffs _ _ r A τ (fun _ => 1) ha
  refine ⟨unpack_unitary hu,hl,?_⟩
  rw [norm_sub_rev, ← pack_norm, map_sub, pack_pulse, map_sum, lie, AlgEquiv.apply_symm_apply,
    ← packed_comm]
  exact product_formula_finite_family_segmented _ _ _ A τ hr ha

end Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula
