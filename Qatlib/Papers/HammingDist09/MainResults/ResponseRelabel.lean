/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HammingDist09.MainResults.PermutationRank

/-!
# Response labels in the Hamming permutation model

Relabeling the input and output response coordinates can be implemented in the initial
character vector and the final unitary of [MeyerPommersheim2009], Eq. (5.3). In particular,
the six simultaneous response relabelings of the winning three-bit ternary rule remain
distance-zero normalized and attain the same optimum in §6, p. 11.
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped BigOperators
open Qatlib.Papers.HammingDist09.MainResults (Word)
open Qatlib.Foundations.PureStateMath (Normalized)

namespace Qatlib.Papers.HammingDist09.MainResults

/-- Relabeling the response input and output coordinates preserves a strategy value,
using the same input relabeling in the response and undoing the output relabeling
in the final unitary. -/
theorem permutation_readout_response_relabel {n r : ℕ}
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ) (hψ : Normalized ψ)
    (U : Matrix (Word n × Fin r) (Word n × Fin r) ℂ)
    (hU : U ∈ Matrix.unitaryGroup _ _) (p q : Equiv.Perm (Fin r)) :
    ∃ V : Matrix (Word n × Fin r) (Word n × Fin r) ℂ,
      Normalized (ψ ∘ p) ∧ V ∈ Matrix.unitaryGroup _ _ ∧
        permutationReadoutSuccess (fun d => (p.trans (σ d)).trans q) (ψ ∘ p) V =
          permutationReadoutSuccess σ ψ U := by
  let e : Word n × Fin r ≃ Word n × Fin r := Equiv.prodCongr (Equiv.refl _) q.symm
  let V := U.submatrix id e
  have hV : V ∈ Matrix.unitaryGroup _ _ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    change U.submatrix id e * (U.submatrix id e)ᴴ = 1
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    have h := Matrix.mem_unitaryGroup_iff.mp hU
    rw [Matrix.star_eq_conjTranspose] at h
    simpa using h
  have hφ : Normalized (ψ ∘ p) := by
    change (∑ b, ‖ψ (p b)‖ ^ 2) = 1
    rwa [Equiv.sum_comp p (fun b => ‖ψ b‖ ^ 2)]
  let B := permutationQueryMatrix σ ψ
  let C := permutationQueryMatrix (fun d => (p.trans (σ d)).trans q) (ψ ∘ p)
  have hC : C = B.submatrix e id := by
    ext xb a
    simp [B, C, e, permutationQueryMatrix]
  have hMul : V * C = U * B := by
    rw [hC]
    exact Matrix.submatrix_mul_equiv U B id e id
  exact ⟨V, hφ, hV, by
    unfold permutationReadoutSuccess
    change (1 / (2 : ℝ) ^ n) * (∑ p : Word n × Fin r, ‖(V * C) p p.1‖ ^ 2) =
      (1 / (2 : ℝ) ^ n) * (∑ p : Word n × Fin r, ‖(U * B) p p.1‖ ^ 2)
    rw [hMul]⟩

/-- Simultaneous response relabeling produces distinct normalized versions of the
three-bit winning assignment. -/
theorem three_bit_ternary_conjugate_rules_injective :
    Function.Injective (fun p : Equiv.Perm (Fin 3) =>
      (fun d => (p.trans (threeBitPrintedTernaryRule d)).trans p.symm)) := by
  unfold Function.Injective
  decide

/-- Every simultaneous relabeling of the three-bit winning assignment is still normalized
at distance zero and attains the optimum reported in [MeyerPommersheim2009], §6, p. 11. -/
theorem three_bit_ternary_conjugate_rules_optimal (p : Equiv.Perm (Fin 3)) :
    let σ (d : Fin 4) := (p.trans (threeBitPrintedTernaryRule d)).trans p.symm
    σ 0 = Equiv.refl _ ∧
      ∃ (ψ : Fin 3 → ℂ) (U : Matrix (Word 3 × Fin 3) (Word 3 × Fin 3) ℂ),
        Normalized ψ ∧ U ∈ Matrix.unitaryGroup _ _ ∧
        permutationReadoutSuccess σ ψ U = permutationReadoutOptimum 3 3 := by
  intro σ
  obtain ⟨ψ, U, hψ, hU, _, _, hmax⟩ := three_bit_ternary_printed_global_maximum
  obtain ⟨V, hφ, hV, he⟩ := permutation_readout_response_relabel
    threeBitPrintedTernaryRule ψ hψ U hU p p.symm
  refine ⟨by simp [σ, threeBitPrintedTernaryRule], ψ ∘ p, V, hφ, hV, ?_⟩
  rw [show permutationReadoutSuccess σ (ψ ∘ p) V =
    permutationReadoutSuccess threeBitPrintedTernaryRule ψ U from he]
  have h : IsGreatest (permutationReadoutValues 3 3)
      (permutationReadoutSuccess threeBitPrintedTernaryRule ψ U) := by
    refine ⟨⟨threeBitPrintedTernaryRule, ψ, U, hψ, hU, rfl⟩, ?_⟩
    rintro p' ⟨τ, φ, W, hφ, hW, rfl⟩
    exact hmax τ φ hφ W hW
  exact h.csSup_eq.symm

end Qatlib.Papers.HammingDist09.MainResults
