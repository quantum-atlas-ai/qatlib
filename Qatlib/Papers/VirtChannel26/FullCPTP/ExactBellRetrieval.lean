/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.VirtChannel26.FullCPTP.Overhead.ProgrammingOverhead
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact retrieval from one normalized Choi program

The Bell contraction and trace correction of [JingGuoYaoWang2026], Theorem S4
([arXiv v1](https://arxiv.org/abs/2609.01419v1)), give a single target-independent
Hermiticity- and trace-preserving linear map in positive dimension. The program
uses the output-first Choi convention of
`Qatlib.Papers.VirtChannel26.FullCPTP.choiProgram`. The proof establishes exact
reconstruction on all signal operators. Diamond optimality and covariance
uniqueness are separate parts of the source theorem.
-/

@[expose] public section

noncomputable section

open Matrix
open Qatlib.Papers.VirtChannel26.FullCPTP
open scoped BigOperators Matrix

namespace Qatlib.Papers.VirtChannel26.FullCPTP

/-- Contract the signal and program input against the unnormalized Bell vector.
Program indices are ordered as output, then input. -/
def bellContraction (d : ℕ) : MatrixMap (Fin d × (Fin d × Fin d)) (Fin d) ℂ where
  toFun X b b' := ∑ i : Fin d, ∑ j : Fin d, X (i, b, i) (j, b', j)
  map_add' X Y := by
    ext b b'
    change (∑ i, ∑ j, (X + Y) (i, b, i) (j, b', j)) =
      (∑ i, ∑ j, X (i, b, i) (j, b', j)) + (∑ i, ∑ j, Y (i, b, i) (j, b', j))
    simp only [Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' c X := by
    ext b b'
    change (∑ i, ∑ j, (c • X) (i, b, i) (j, b', j)) = c * (∑ i, ∑ j, X (i, b, i) (j, b', j))
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- The linear combination of the Bell contraction and a scalar identity
correction from Theorem S4. The tuple register carries one Choi copy. -/
def bellRetriever (d : ℕ) : MatrixMap (Fin d × (Fin 1 → Fin d × Fin d)) (Fin d) ℂ :=
  let flat : MatrixMap (Fin d × (Fin 1 → Fin d × Fin d)) (Fin d × (Fin d × Fin d)) ℂ :=
    { toFun := fun X a b => X (a.1, fun _ => a.2) (b.1, fun _ => b.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let contract := (bellContraction d).comp flat
  let correction := (d : ℂ)⁻¹ • Matrix.traceLinearMap (Fin d × (Fin 1 → Fin d × Fin d)) ℂ ℂ -
    (Matrix.traceLinearMap (Fin d) ℂ ℂ).comp contract
  (LinearMap.toSpanSingleton ℂ _ (1 : Matrix (Fin d) (Fin d) ℂ)).comp correction +
    (d : ℂ) • contract

/-- Entrywise evaluation of the retriever, with the Bell contraction performed
after identifying the one-copy tuple register with its sole slot. -/
private theorem bellRetriever_apply (d : ℕ)
    (X : Matrix (Fin d × (Fin 1 → Fin d × Fin d)) (Fin d × (Fin 1 → Fin d × Fin d)) ℂ) :
    bellRetriever d X =
      let M := bellContraction d (fun a b => X (a.1, fun _ => a.2) (b.1, fun _ => b.2))
      (((d : ℂ)⁻¹ * X.trace - M.trace) • (1 : Matrix (Fin d) (Fin d) ℂ)) + (d : ℂ) • M := rfl

/-- The trace correction makes the Bell retriever trace-preserving, and the
contraction and correction both preserve Hermiticity. -/
theorem bellRetriever_hptp (d : ℕ) (hd : 0 < d) :
    IsHermiticityPreserving (bellRetriever d) ∧ (bellRetriever d).IsTracePreserving := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  constructor
  · intro X hX
    rw [bellRetriever_apply]
    dsimp only
    let M := bellContraction d (fun a b => X (a.1, fun _ => a.2) (b.1, fun _ => b.2))
    change (((d : ℂ)⁻¹ * X.trace - M.trace) • (1 : Matrix (Fin d) (Fin d) ℂ) +
      (d : ℂ) • M).IsHermitian
    have hM : M.IsHermitian := by
      ext b b'
      change star (∑ i : Fin d, ∑ j : Fin d, X (i, fun _ => (b', i)) (j, fun _ => (b, j))) =
        ∑ i : Fin d, ∑ j : Fin d, X (i, fun _ => (b, i)) (j, fun _ => (b', j))
      simp only [star_sum, show ∀ a b, star (X a b) = X b a from
        fun a b => congrFun₂ hX b a]
      exact Finset.sum_comm
    change _ᴴ = _
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      star_sub, star_mul', star_inv₀, star_natCast, ← Matrix.trace_conjTranspose]
    rw [show Xᴴ = X from hX, show Mᴴ = M from hM]
  · intro X
    rw [bellRetriever_apply]
    dsimp only
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
    simp only [Fintype.card_fin, smul_eq_mul]
    field_simp
    ring

/-- The universal one-copy retriever of Theorem S4 exactly reproduces each CPTP
target on every signal operator, using only its normalized Choi matrix. -/
theorem bellRetriever_exact (d : ℕ) (hd : 0 < d) :
    IsExactRetriever 1 (cptpFamily d) (bellRetriever d) := by
  intro E hE ρ
  -- Use the same equality decision as the general-index Choi program.
  let _ : DecidableEq (Fin d) := fun i j => Classical.propDecidable (i = j)
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let X := kronOp ρ (tensorPow (choiProgram E) 1)
  let M := bellContraction d (fun a b => X (a.1, fun _ => a.2) (b.1, fun _ => b.2))
  change bellRetriever d X = E ρ
  have hM : M = (d : ℂ)⁻¹ • E ρ := by
    conv_rhs => rw [← E.choi_map_inv]
    ext b b'
    simp only [M, X, bellContraction, LinearMap.coe_mk, kronOp,
      tensorPow, Fin.prod_univ_one, choiProgram, Fintype.card_fin, Matrix.smul_apply,
      smul_eq_mul, MatrixMap.of_choi_matrix]
    change (∑ i, ∑ j, ρ i j * ((d : ℂ)⁻¹ * E.choi_matrix (b, i) (b', j))) =
      (d : ℂ)⁻¹ * (∑ i, ∑ j, ρ i j * E.choi_matrix (b, i) (b', j))
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hX : X.trace = ρ.trace := by
    have hp : (choiProgram E).trace = 1 := by
      rw [choiProgram, Matrix.trace_smul, hE.2.trace_choi, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ hd']
    rw [show X.trace = ρ.trace * (tensorPow (choiProgram E) 1).trace from
      Matrix.trace_kronecker ρ _]
    rw [show (tensorPow (choiProgram E) 1).trace = (choiProgram E).trace from by
      simp only [Matrix.trace, Matrix.diag, tensorPow, Fin.prod_univ_one]
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d × Fin d)) _ _ fun _ => rfl]
    rw [hp, mul_one]
  rw [bellRetriever_apply]
  dsimp only
  dsimp only [M] at hM
  rw [hM, hX, Matrix.trace_smul, hE.2, smul_eq_mul, sub_self, zero_smul, zero_add,
    smul_smul, mul_inv_cancel₀ hd', one_smul]

end Qatlib.Papers.VirtChannel26.FullCPTP
