/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SeqEntangle05.MainResults.StandardMap
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section

/-!
# Deterministic preparation of normalized matrix-product states

In [Schön et al., Eqs. (1)–(4)](https://arxiv.org/abs/quant-ph/0501096v1),
the ancillary system factors from the emitted state at the end of the
isometric sequence. Replace the output contraction by a rank-one boundary
map to a specified basis state before doing the isometric factorization.
The resulting joint amplitudes include that basis state explicitly, and
norm preservation of the entire sequence normalizes the new initial
boundary whenever the desired state is normalized.

Each isometry extends to one ancillary-qubit unitary acting on a fresh
qubit initialized to zero. The count is the number of such unitaries.
The block product acts from the rightmost site to the leftmost site.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators Matrix
open Qatlib.Papers.SeqEntangle05.MainResults.MPSDefs
open Qatlib.Papers.SeqEntangle05.MainResults.SequentialGeneration
open Qatlib.Papers.SeqEntangle05.MainResults.StandardMap

namespace Qatlib.Papers.SeqEntangle05.MainResults.DeterministicPreparation

/-- The squared Hilbert-space norm of a finite complex amplitude vector,
expressed as a complex self inner product. -/
def squaredNorm {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℂ := star x ⬝ᵥ x

/-- The sum of the post-step squared norms over the two new bit values
equals the input squared norm. -/
theorem sum_branch_norm {D : ℕ} (V : IsometryMatrix D) (hV : IsIsometry V)
    (x : Fin D → ℂ) :
    (∑ b : Fin 2, squaredNorm (isoBlock V b *ᵥ x)) = squaredNorm x := by
  have hstep : (∑ b : Fin 2, squaredNorm (isoBlock V b *ᵥ x)) =
      squaredNorm (V *ᵥ x) := by
    simp only [squaredNorm, dotProduct, Pi.star_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rfl
  rw [hstep]
  simp only [squaredNorm, star_mulVec, dotProduct_mulVec, vecMul_vecMul, IsIsometry] at *
  rw [hV, Matrix.vecMul_one]

/-- The entire sequential isometry word preserves squared norm when the
final ancillary and emitted bit indices are all retained. -/
theorem joint_norm {D n : ℕ} (V : Fin n → IsometryMatrix D)
    (hV : ∀ k, IsIsometry (V k)) (x : Fin D → ℂ) :
    (∑ bits : Fin n → Fin 2, squaredNorm (blockProd (fun k => isoBlockFamily (V k)) bits *ᵥ x)) =
      squaredNorm x := by
  induction n with
  | zero =>
      simp [blockProd]
  | succ n ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2)).sum_comp]
      simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, blockProd, List.ofFn_succ,
        Fin.cons_zero, Fin.cons_succ, prodBlocks_cons]
      rw [Finset.sum_comm]
      calc
        _ = ∑ bits : Fin n → Fin 2,
            squaredNorm (blockProd (fun k => isoBlockFamily (V k.succ)) bits *ᵥ x) := by
          apply Finset.sum_congr rfl
          intro bits _
          simp only [← Matrix.mulVec_mulVec]
          exact sum_branch_norm (V 0) (hV 0) _
        _ = squaredNorm x := ih (fun k => V k.succ) (fun k => hV k.succ)

/-- Factoring a scalar amplitude against a single ancillary basis state
preserves its squared norm. -/
theorem basis_factor_norm {D : ℕ} (a : Fin D) (z : ℂ) :
    squaredNorm (fun i : Fin D => if i = a then z else 0) = star z * z := by
  classical
  simp [squaredNorm, dotProduct]

/-- A normalized open-boundary MPS has a length-`n` generation by genuine
isometries starting in a normalized ancillary state. The entire final
amplitude vector is the target tensored with the specified ancillary basis
state. -/
theorem normalized_mps_deterministic {D n : ℕ} (a : Fin D)
    {ψ : (Fin n → Fin 2) → ℂ} (hmps : IsMPS D n ψ) (hnorm : squaredNorm ψ = 1) :
    ∃ (V : Fin n → IsometryMatrix D) (x : Fin D → ℂ),
      (∀ k, IsIsometry (V k)) ∧ squaredNorm x = 1 ∧
      ∀ bits, blockProd (fun k => isoBlockFamily (V k)) bits *ᵥ x =
        fun i => if i = a then ψ bits else 0 := by
  classical
  obtain ⟨A, initial, terminal, hψ⟩ := hmps
  let e : Fin D → ℂ := fun i => if i = a then 1 else 0
  let C := vecMulVec e (star terminal)
  obtain ⟨Vs, M, hlen, hVs, hfactor⟩ :=
    factorList (blockFactorization D) C (List.ofFn A)
  have hVn : Vs.length = n := by simpa using hlen
  subst n
  let x := M *ᵥ initial
  have hiso : ∀ k, IsIsometry (Vs.get k) :=
    fun k => hVs _ (List.get_mem Vs k)
  have hsplit (bits : Fin Vs.length → Fin 2) :
      blockProd (fun k => isoBlockFamily (Vs.get k)) bits *ᵥ x =
        fun i => if i = a then ψ bits else 0 := by
    have hmap : List.ofFn (fun k => isoBlockFamily (Vs.get k)) = Vs.map isoBlockFamily := by
      rw [List.ofFn_comp', List.ofFn_get]
    have hf := hfactor (List.ofFn bits) (by rw [List.length_ofFn]; exact hlen)
    simp only [blockProd, hmap, x]
    rw [Matrix.mulVec_mulVec, ← hf, ← Matrix.mulVec_mulVec]
    dsimp only [C]
    rw [Matrix.vecMulVec_mulVec]
    have htrace : star terminal ⬝ᵥ (prodBlocks (List.ofFn A) (List.ofFn bits) *ᵥ initial) =
        ψ bits := by rw [hψ bits]; rfl
    rw [htrace, op_smul_eq_smul]
    ext i
    by_cases hi : i = a <;> simp [e, hi, smul_eq_mul]
  refine ⟨Vs.get, x, hiso, ?_, hsplit⟩
  rw [← joint_norm Vs.get hiso x]
  simp_rw [hsplit, basis_factor_norm]
  exact hnorm

/-- For a normalized target, deterministic sequential generation with a
specified final ancillary basis state characterizes open-boundary MPS. -/
theorem normalized_mps_iff_deterministic {D n : ℕ} (a : Fin D)
    (ψ : (Fin n → Fin 2) → ℂ) (hnorm : squaredNorm ψ = 1) :
    IsMPS D n ψ ↔
      ∃ (V : Fin n → IsometryMatrix D) (x : Fin D → ℂ),
        (∀ k, IsIsometry (V k)) ∧ squaredNorm x = 1 ∧
        ∀ bits, blockProd (fun k => isoBlockFamily (V k)) bits *ᵥ x =
          fun i => if i = a then ψ bits else 0 := by
  classical
  refine ⟨fun h => normalized_mps_deterministic a h hnorm, ?_⟩
  rintro ⟨V, x, _, _, hsplit⟩
  refine ⟨fun k => isoBlockFamily (V k), x, fun i => if i = a then 1 else 0, ?_⟩
  intro bits
  rw [mpsAmplitude, hsplit bits]
  simp

/-- Each step of deterministic sequential generation is realized by a
unitary with a fresh zero input. The `Fin n` index counts one
ancillary-qubit unitary per emitted qubit. -/
theorem normalized_mps_unitary_preparation {D n : ℕ} (a : Fin D)
    {ψ : (Fin n → Fin 2) → ℂ} (hmps : IsMPS D n ψ) (hnorm : squaredNorm ψ = 1) :
    ∃ (U : Fin n → Matrix (Fin D × Fin 2) (Fin D × Fin 2) ℂ) (x : Fin D → ℂ),
      (∀ k, IsUnitary (U k)) ∧ squaredNorm x = 1 ∧
      ∀ bits, blockProd (fun k => isoBlockFamily (atomIsometry (U k))) bits *ᵥ x =
        fun i => if i = a then ψ bits else 0 := by
  obtain ⟨V, x, hV, hx, hbits⟩ := normalized_mps_deterministic a hmps hnorm
  choose U hU heq using fun k => isometryRealizability D (V k) (hV k)
  refine ⟨U, x, hU, hx, ?_⟩
  intro bits
  simp_rw [← heq]
  exact hbits bits

end Qatlib.Papers.SeqEntangle05.MainResults.DeterministicPreparation
