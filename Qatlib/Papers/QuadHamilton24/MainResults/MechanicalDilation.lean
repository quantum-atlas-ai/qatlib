/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuadHamilton24.MainResults.QuadHamiltonModel
public import Qatlib.Papers.BlockEncMatPw18.MainResults.Complement

@[expose] public section

/-!
# Shared-coordinate dilation of the mechanical matrix

Lemma 5(1) of [Krovi2024] dilates an encoded matrix by adding a sector
bit. This module identifies the target blocks for the mechanical matrix
of Eq. (4.15), keeping the same ancilla coordinate in each sector.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA

namespace Qatlib.Papers.QuadHamilton24.MainResults

open Qatlib.Papers.QuadHamilton24.MainResults
open Qatlib.Papers.BlockEncMatPw18.MainResults

/-- Dilate the mechanical-system matrix of Eq. (4.15) using the same
coordinate fibre in both sectors. The normalization and error of the
input block encoding carry over to the explicit four-sector matrix. -/
theorem mechanical_dilation_block_encoding {J N : Type*}
    [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (j₀ : J) (MinvV MinvR : Matrix N N ℂ)
    (U : Matrix (J × (N ⊕ N)) (J × (N ⊕ N)) ℂ) (α ε : ℝ)
    (hU : BlockEncoding (quadraticA MinvV MinvR) U (encodingFiber j₀) (encodingFiber j₀) α ε) :
    BlockEncoding
      (Matrix.fromBlocks 0 (Matrix.fromBlocks 0 1 (-MinvV) (-MinvR))
        (Matrix.fromBlocks 0 (-MinvVᴴ) 1 (-MinvRᴴ)) 0)
      (complementCircuit U) (complementFiber j₀) (complementFiber j₀) α ε := by
  simpa [hermitianDilation, quadraticA, Matrix.fromBlocks_conjTranspose] using
    lemma6_complement_block_encoding j₀ (quadraticA MinvV MinvR) U α ε hU

end Qatlib.Papers.QuadHamilton24.MainResults
