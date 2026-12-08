/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ArxivCs0506068.MainResults
public import Qatlib.Papers.ArthurMerlin05.StaticGames.Fidelity.ProjectedWitness

/-!
# Supported-state measurement bound on Boolean registers

[MarriottWatrous2005], Lemma 5.2, p. 18, uses the reduced-state set
defined on p. 7. Transport the joint witness, its trace and its support
between the paper's Boolean registers and their finite coordinate spaces.
-/

@[expose] public section
set_option autoImplicit false
open scoped ComplexOrder Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CountingClasses.ClassTransport
open Qatlib.Papers.ArxivCs0506068.MainResults
open Qatlib.Papers.ArthurMerlin05.StaticGames.Fidelity

namespace Qatlib.Papers.ArxivCs0506068.MainResults

/-- The register equivalence used by the paper's joint-state model. -/
private def registers (k m : ℕ) :=
  Equiv.prodCongr (bitVecEquiv k) (bitVecEquiv m)

/-- The fixed register reindexing preserves matrix products. -/
private theorem reg_pair_mul {k m : ℕ} (A B : Matrix (Reg k × Reg m) (Reg k × Reg m) ℂ) :
    regPairOperator k m (A*B) = regPairOperator k m A * regPairOperator k m B := by
  simp only [regPairOperator,Matrix.reindex_apply,Matrix.submatrix_mul_equiv]

/-- The register ordering has no effect on the Born trace. -/
private theorem reg_pair_trace {k m : ℕ} (A : Matrix (Reg k × Reg m) (Reg k × Reg m) ℂ) :
    (regPairOperator k m A).trace = A.trace := by
  simp only [regPairOperator,Matrix.reindex_apply,Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply]
  exact Equiv.sum_comp (registers k m).symm (fun i : Reg k × Reg m => A i i)

/-- The literal register-level statement of Lemma 5.2 holds for any nonzero
accepting projection. Its supported witness has trace one before taking the
partial trace. -/
theorem register_measurement_fidelity {k m : ℕ}
    (τ P Q : Matrix (Reg k × Reg m) (Reg k × Reg m) ℂ)
    (hτ : (regPairOperator k m τ).PosSemidef) (ht : (regPairOperator k m τ).trace=1)
    (hPP : P*P=P) (hP : Pᴴ=P) (hQQ : Q*Q=Q) (hQ : Qᴴ=Q) (hPQ : P*Q=0)
    (hQP : Q*P=0) (hadd : Q+P=1) (hne : P≠0) :
    lemma52_measurement_fidelity_bound_statement τ hτ ht Q P hPP hP
      hQQ hQ hPQ hQP hadd (PartialTrace (regPairOperator k m τ)) rfl := by
  let e := registers k m
  have hi : Function.Injective (regPairOperator k m) := (Matrix.reindex e e).injective
  have hP' : (regPairOperator k m P).IsHermitian := by
    change (Matrix.reindex e e P)ᴴ = Matrix.reindex e e P
    simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, hP]
  have hPP' : regPairOperator k m P * regPairOperator k m P = regPairOperator k m P := by
    rw [←reg_pair_mul,hPP]
  have hzero : regPairOperator k m 0 = 0 := by
    change Matrix.reindex e e 0 = 0
    ext i j
    rfl
  have hne' : regPairOperator k m P ≠ 0 := fun h => hne (hi (h.trans hzero.symm))
  obtain ⟨ρ,⟨Y,hps,htr,hfix,hred⟩,hb⟩ := nonzero_outcome_supported (by positivity : 0 < 2^m)
    (regPairOperator k m P) (regPairOperator k m τ) hP' hPP' hne' hτ ht
  let Z := (Matrix.reindex e e).symm Y
  have hz : regPairOperator k m Z = Y := (Matrix.reindex e e).apply_symm_apply _
  refine ⟨ρ,⟨Z,⟨hz ▸ hps,hz ▸ htr,hi ?_⟩,?_⟩,?_⟩
  · rw [reg_pair_mul,reg_pair_mul,hz,hfix]
  · rw [hz,hred]
  · rw [←reg_pair_mul,reg_pair_trace] at hb
    exact hb

/-- Section 2's source register set is empty for the zero accepting subspace. -/
theorem zero_register_outcome_empty (k m : ℕ) (ρ : Operator (2^k)) :
    ¬ InReducedStateSet k m 0 ρ := by
  rintro ⟨τ,⟨_,ht,hτ⟩,_⟩
  simp only [Matrix.zero_mul] at hτ
  rw [hτ,reg_pair_trace] at ht
  simp at ht

end Qatlib.Papers.ArxivCs0506068.MainResults
