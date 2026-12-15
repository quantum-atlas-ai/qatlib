/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Finding.WalkFind.UniformThree.FiniteAbelianState
public import Qatlib.Papers.NilpotentHSP07.MainResults.HidingSet
public import Qatlib.Papers.NilpotentHSP07.MainResults.Reductions
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

/-!
# Oracle preparation of translated coset states

The preparation in [IvanyosSanselmeSantha2007a], Lemma 4, starts with one
evaluation of the hiding function on a uniform group register. Measuring its
value commutes with the subsequent controlled translation and Fourier
transform. Keeping the value register gives the exact Fourier amplitude
on every outcome. The translation group can be the additively labeled
derived subgroup of an exponent-prime nilpotent group.
-/

set_option autoImplicit false

namespace Qatlib.Papers.NilpotentHSP07.CosetFourier

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.NilpotentHSP07.MainResults (Hides cosetState)
open Qatlib.Concepts.WalkFind.UniformThree (fourierGate fourierGate_unitary)
open Qatlib.Concepts.WalshMoment.Forrelation (fourier fourier_apply fourierScale)
open scoped ComplexConjugate

variable {G Z A : Type*} [Group G] [Fintype G] [DecidableEq G]
  [AddCommGroup Z] [Fintype Z] [DecidableEq Z]
  [AddGroup A] [Fintype A] [DecidableEq A]

/-- Reversible evaluation of the hiding function into the additive value register. -/
def valuePermutation (Z : Type*) (f : G → A) : Equiv.Perm ((G × Z) × A) where
  toFun q := (q.1, f q.1.1 + q.2)
  invFun q := (q.1, -f q.1.1 + q.2)
  left_inv q := by simp [← add_assoc]
  right_inv q := by simp [← add_assoc]

/-- Right multiplication by the group element stored in the translation register. -/
def translationPermutation (ι : Multiplicative Z →* G) : Equiv.Perm ((G × Z) × A) where
  toFun q := ((q.1.1 * ι (Multiplicative.ofAdd q.1.2), q.1.2), q.2)
  invFun q := ((q.1.1 * (ι (Multiplicative.ofAdd q.1.2))⁻¹, q.1.2), q.2)
  left_inv q := by simp
  right_inv q := by simp

/-- The matrix of the value oracle in the computational basis. -/
def valueOracle (Z : Type*) [DecidableEq Z] (f : G → A) :
    Matrix ((G × Z) × A) ((G × Z) × A) ℂ :=
  Equiv.Perm.permMatrix ℂ (valuePermutation Z f).symm

/-- Evaluate the hiding function, then translate the group register coherently. -/
def preparationCircuit (ι : Multiplicative Z →* G) : Circuit ((G × Z) × A) :=
  [.query, .gate (Equiv.Perm.permMatrix ℂ (translationPermutation (A := A) ι).symm)]

/-- The inverse-indexed matrix of a basis permutation is unitary. -/
private theorem permutation_unitary {I : Type*} [Fintype I] [DecidableEq I]
    (e : Equiv.Perm I) : Equiv.Perm.permMatrix ℂ e.symm ∈ Matrix.unitaryGroup I ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
  simp

/-- The same unitary word uses one hiding query and one translation gate.
Its amplitude at `((x,c),b)` is the original uniform amplitude times the
indicator that the pretranslation element `x*c⁻¹` has value `b`. -/
theorem preparation_run (ι : Multiplicative Z →* G) (f : G → A) :
    let W := preparationCircuit (A := A) ι
    let ψ := TensorState (TensorState (Uniform G) (Uniform Z)) (Ket (0 : A))
    valueOracle Z f ∈ Matrix.unitaryGroup ((G × Z) × A) ℂ ∧
      IsUnitaryCircuit W ∧ QueryCount W = 1 ∧ GateCount W = 1 ∧
      ∀ (x : G) (c : Z) (b : A), Run (valueOracle Z f) W ψ ((x, c), b) =
        Uniform G x * Uniform Z c * Ket (f (x * (ι (Multiplicative.ofAdd c))⁻¹)) b := by
  dsimp only
  refine ⟨permutation_unitary _, ?_, rfl, rfl, ?_⟩
  · rw [preparationCircuit, isUnitaryCircuit_query, isUnitaryCircuit_gate]
    exact ⟨permutation_unitary _, isUnitaryCircuit_nil⟩
  · intro x c b
    rw [preparationCircuit, run_query, run_gate, run_nil, valueOracle]
    simp only [ApplyGate, Matrix.permMatrix_mulVec]
    change Uniform G (x * (ι (Multiplicative.ofAdd c))⁻¹) * Uniform Z c *
        Ket 0 (-f (x * (ι (Multiplicative.ofAdd c))⁻¹) + b) = _
    simp only [Uniform, Ket, neg_add_eq_zero]
    by_cases hb : b = f (x * (ι (Multiplicative.ofAdd c))⁻¹)
    · rw [ite_eq_left hb.symm, ite_eq_left hb]
    · rw [ite_eq_right (Ne.symm hb), ite_eq_right hb]

/-- A value-register slice is a translated copy of the hidden coset, with
the exact amplitude inherited from the original two uniform registers. -/
theorem preparation_coset_slice (ι : Multiplicative Z →* G) (H : Subgroup G)
    (f : G → A) (hf : Hides f H) (a x : G) (c : Z) :
    let W := preparationCircuit (A := A) ι
    let ψ := TensorState (TensorState (Uniform G) (Uniform Z)) (Ket (0 : A))
    Run (valueOracle Z f) W ψ ((x, c), f a) =
      cosetState H a (Uniform G x * Uniform Z c) (x * (ι (Multiplicative.ofAdd c))⁻¹) := by
  dsimp only
  rw [(preparation_run ι f).2.2.2.2]
  let y := x * (ι (Multiplicative.ofAdd c))⁻¹
  change _ * Ket (f y) (f a) = cosetState H a _ y
  have he : f a = f y ↔ ∃ k ∈ H, y = a * k := by
    rw [hf a y]
    constructor
    · intro h
      exact ⟨_, h, (mul_inv_cancel_left _ _).symm⟩
    · rintro ⟨k, hk, h⟩
      simpa [h] using hk
  classical
  simp only [Ket, cosetState]
  by_cases hh : f a = f y
  · rw [ite_eq_left hh, ite_eq_left (he.mp hh), mul_one]
  · rw [ite_eq_right hh, ite_eq_right (fun h => hh (he.mpr h)), mul_zero]

/-- The Fourier transform on the translation register, with the group and value
registers left in their original computational bases. -/
noncomputable def centralFourierGate (e : Z ≃ AddChar Z ℂ) :
    Matrix ((G × Z) × A) ((G × Z) × A) ℂ :=
  TensorGate (TensorGate 1 (fourierGate e)) 1

/-- The source word with the final Fourier gate appended. The uniform translation
register is supplied as an input, just like the uniform group register. -/
noncomputable def fourierPreparation (ι : Multiplicative Z →* G)
    (e : Z ≃ AddChar Z ℂ) : Circuit ((G × Z) × A) :=
  preparationCircuit ι ++ [.gate (centralFourierGate e)]

omit [Group G] [DecidableEq Z] [AddGroup A] in
/-- A spectator basis pair fixes both spectator coordinates in the Fourier sum. -/
private theorem centralFourierGate_apply (e : Z ≃ AddChar Z ℂ)
    (ψ : QState ((G × Z) × A)) (x : G) (u : Z) (b : A) :
    ApplyGate (centralFourierGate e) ψ ((x, u), b) =
      fourier (fun c => ψ ((x, c), b)) (e u) := by
  classical
  change (∑ y : (G × Z) × A, centralFourierGate e ((x, u), b) y * ψ y) = _
  simp [centralFourierGate, tensorGate_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Qatlib.Concepts.WalkFind.UniformThree.fourierGate,
    Qatlib.Concepts.WalshMoment.Forrelation.fourier, Matrix.mulVec, dotProduct]

/-- Lemma 4's final Fourier amplitudes are obtained by the actual unitary word.
This word uses exactly one evaluation query and two gates from its uniform inputs. -/
theorem fourier_preparation_run (ι : Multiplicative Z →* G)
    (e : Z ≃ AddChar Z ℂ) (H : Subgroup G) (f : G → A) (hf : Hides f H) :
    let W := fourierPreparation (A := A) ι e
    let ψ := TensorState (TensorState (Uniform G) (Uniform Z)) (Ket (0 : A))
    IsUnitaryCircuit W ∧ QueryCount W = 1 ∧ GateCount W = 2 ∧
      ∀ (a x : G) (u : Z), Run (valueOracle Z f) W ψ ((x, u), f a) =
        fourierScale Z * ∑ c : Z, conj (e u c) *
          cosetState H a (Uniform G x * Uniform Z c) (x * (ι (Multiplicative.ofAdd c))⁻¹) := by
  dsimp only
  refine ⟨?_, rfl, rfl, ?_⟩
  · apply (isUnitaryCircuit_append _ _).mpr
    refine ⟨(preparation_run ι f).2.1, (isUnitaryCircuit_gate _ _).mpr
      ⟨?_, isUnitaryCircuit_nil⟩⟩
    exact tensorGate_unitary (tensorGate_unitary (by simp) (fourierGate_unitary e)) (by simp)
  · intro a x u
    rw [fourierPreparation, run_append, run_gate, run_nil, centralFourierGate_apply, fourier_apply]
    simp_rw [preparation_coset_slice ι H f hf]

/-- Every Fourier slice is supported in the enlarged hidden coset. The trivial
character has precisely this support, because its contributing amplitudes are
positive and cannot cancel. This applies to `HG′` when `ι` has image `G′`. -/
theorem fourier_preparation_support (ι : Multiplicative Z →* G) [ι.range.Normal]
    (e : Z ≃ AddChar Z ℂ) (H : Subgroup G) (f : G → A) (hf : Hides f H)
    (a x : G) :
    let W := fourierPreparation (A := A) ι e
    let ψ := TensorState (TensorState (Uniform G) (Uniform Z)) (Ket (0 : A))
    (∀ u : Z, a⁻¹ * x ∉ H ⊔ ι.range → Run (valueOracle Z f) W ψ ((x, u), f a) = 0) ∧
      (Run (valueOracle Z f) W ψ ((x, e.symm 0), f a) ≠ 0 ↔ a⁻¹ * x ∈ H ⊔ ι.range) := by
  classical
  dsimp only
  have hmem : a⁻¹ * x ∈ H ⊔ ι.range ↔
      ∃ (c : Z) (h : G), h ∈ H ∧ x * (ι (Multiplicative.ofAdd c))⁻¹ = a * h := by
    rw [Subgroup.mem_sup_of_normal_right]
    constructor
    · rintro ⟨h, hh, z, ⟨q, rfl⟩, hx⟩
      refine ⟨Multiplicative.toAdd q, h, hh, ?_⟩
      have he := congrArg (a * ·) hx
      simp only [← mul_assoc, mul_inv_cancel, one_mul] at he
      rw [← he]
      exact mul_inv_cancel_right _ _
    · rintro ⟨c, h, hh, hx⟩
      refine ⟨h, hh, _, ⟨Multiplicative.ofAdd c, rfl⟩, ?_⟩
      have he := congrArg (· * ι (Multiplicative.ofAdd c)) hx
      rw [inv_mul_cancel_right] at he
      rw [he, ← mul_assoc, inv_mul_cancel_left]
  have hz (u : Z) (hn : a⁻¹ * x ∉ H ⊔ ι.range) :
      Run (valueOracle Z f) (fourierPreparation ι e)
        (TensorState (TensorState (Uniform G) (Uniform Z)) (Ket 0)) ((x, u), f a) = 0 := by
    rw [(fourier_preparation_run ι e H f hf).2.2.2, mul_eq_zero]
    right
    apply Finset.sum_eq_zero
    intro c _
    have hn' : ¬ ∃ h ∈ H, x * (ι (Multiplicative.ofAdd c))⁻¹ = a * h := by
      rintro ⟨h, hh, hx⟩
      exact hn (hmem.mpr ⟨c, h, hh, hx⟩)
    simp [cosetState, hn']
  refine ⟨hz, fun h => by_contra (fun hn => h (hz _ hn)), ?_⟩
  intro h
  obtain ⟨c, hc⟩ : ∃ c : Z, ∃ k ∈ H, x * (ι (Multiplicative.ofAdd c))⁻¹ = a * k := hmem.mp h
  let S := Finset.univ.filter
    (fun c : Z => ∃ k ∈ H, x * (ι (Multiplicative.ofAdd c))⁻¹ = a * k)
  have hS : 0 < S.card := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  rw [(fourier_preparation_run ι e H f hf).2.2.2, Equiv.apply_symm_apply]
  simp only [AddChar.zero_apply, map_one, one_mul]
  have hsum : (∑ c : Z, cosetState H a (Uniform G x * Uniform Z c)
      (x * (ι (Multiplicative.ofAdd c))⁻¹)) = (S.card : ℂ) *
        (Uniform G x * Uniform Z 0) := by
    simp only [cosetState, Uniform]
    rw [← Finset.sum_filter]
    simp [S]
  rw [hsum]
  have hg : (0 : ℝ) < Real.sqrt (Fintype.card G) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hC : (0 : ℝ) < Real.sqrt (Fintype.card Z) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  simp [fourierScale, Uniform, hg.ne', hC.ne', hS.ne']

end Qatlib.Papers.NilpotentHSP07.CosetFourier
