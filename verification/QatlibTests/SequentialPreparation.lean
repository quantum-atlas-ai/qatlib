/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SeqEntangle05.MainResults.DeterministicPreparation
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.SequentialPreparation

open Matrix
open scoped BigOperators Matrix
open Qatlib.Papers.SeqEntangle05.MainResults.MPSDefs
open Qatlib.Papers.SeqEntangle05.MainResults.StandardMap
open Qatlib.Papers.SeqEntangle05.MainResults.DeterministicPreparation

private def onePhoton (bits : Fin 1 → Fin 2) : ℂ :=
  if bits 0 = 1 then 1 else 0

private theorem one_photon_mps : IsMPS 1 1 onePhoton := by
  let A : Block 1 := fun bit _ _ => if bit = 1 then 1 else 0
  refine ⟨fun _ => A, fun _ => 1, fun _ => 1, ?_⟩
  intro bits
  simp [onePhoton, mpsAmplitude, blockProd, List.ofFn_succ, mulVec, dotProduct]
  rw [prodBlocks_cons, prodBlocks_nil_left, Matrix.mul_one]

private theorem one_photon_norm : squaredNorm onePhoton = 1 := by
  unfold squaredNorm dotProduct
  rw [← (Fin.consEquiv (fun _ : Fin 1 => Fin 2)).sum_comp]
  norm_num [Fintype.sum_prod_type, onePhoton, Fin.consEquiv_apply, Fin.sum_univ_two]

example :
    ∃ (U : Fin 1 → Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ) (x : Fin 1 → ℂ),
      (∀ k, IsUnitary (U k)) ∧ squaredNorm x = 1 ∧
      ∀ bits, (blockProd (fun k => isoBlockFamily (atomIsometry (U k))) bits *ᵥ x) 0 =
        onePhoton bits := by
  obtain ⟨U, x, hU, hx, hout⟩ :=
    normalized_mps_unitary_preparation 0 one_photon_mps one_photon_norm
  exact ⟨U, x, hU, hx, fun bits => by simpa using congrFun (hout bits) 0⟩

end QatlibTests.SequentialPreparation
