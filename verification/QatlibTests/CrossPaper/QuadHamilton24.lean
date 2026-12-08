/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuadHamilton24.MainResults.MechanicalDilation
import all Qatlib.Papers.QuadHamilton24.MainResults.MechanicalDilation
meta import QatlibTests.CrossPaper.ProofValue

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Papers.BlockEncMatPw18.MainResults
open Qatlib.Papers.QuadHamilton24.MainResults

example {J N : Type*}
    [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (j₀ : J) (MinvV MinvR : Matrix N N ℂ)
    (U : Matrix (J × (N ⊕ N)) (J × (N ⊕ N)) ℂ) (α ε : ℝ)
    (hU : BlockEncoding (quadraticA MinvV MinvR) U (encodingFiber j₀) (encodingFiber j₀) α ε) :
    BlockEncoding
      (Matrix.fromBlocks 0 (Matrix.fromBlocks 0 1 (-MinvV) (-MinvR))
        (Matrix.fromBlocks 0 (-MinvVᴴ) 1 (-MinvRᴴ)) 0)
      (complementCircuit U) (complementFiber j₀) (complementFiber j₀) α ε :=
  Qatlib.Papers.QuadHamilton24.MainResults.mechanical_dilation_block_encoding j₀ MinvV MinvR U α ε hU

run_cmd do
  QatlibTests.CrossPaper.checkProofValue
    ``Qatlib.Papers.QuadHamilton24.MainResults.mechanical_dilation_block_encoding
    ``Qatlib.Papers.BlockEncMatPw18.MainResults.lemma6_complement_block_encoding
