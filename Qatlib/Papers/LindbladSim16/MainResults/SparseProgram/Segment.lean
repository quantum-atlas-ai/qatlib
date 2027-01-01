/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseProgram.Preparation
public import Qatlib.Papers.LindbladSim16.MainResults.SparseProgram.Cost

@[expose] public section

/-!
# Shared finite-value sampler repeated on fresh tapes
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseProgram

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists (Slots)
open Qatlib.Papers.LindbladSim16.MainResults.SlotTerms (count overhead)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (Spec)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Lists)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

variable {D d n m b a l : ℕ} {S t ε τ : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.SparseData
  (Instance blank lists device)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (jumps indicators uniform)
open Qatlib.Papers.LindbladSim16.MainResults.Relative (Compiled Realized)
open Qatlib.Papers.LindbladSim16.MainResults.Native (pair Compiles)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (word)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (zeroLabel)
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open scoped Classical

variable {h k r q u g : ℕ} {v : Fin D ≃ Reg n}
set_option synthInstance.maxSize 4096

open Qatlib.Papers.LindbladSim16.MainResults.Truncation (compressed bypass identity_branch vacant)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (initialJump initialMarked term)
open Qatlib.Papers.LindbladSim16.MainResults.Meters (Outputs Ordered)
open Qatlib.Papers.LindbladSim16.MainResults.Conditional (Record Jump Marked)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Rows)

variable {Ω : Type} {Q : Relative.Device Ω}

open Qatlib.Papers.LindbladSim16.MainResults.Meters (bits data)

/-- Physical realization at arbitrary legal segment duration and
repetition count. The reference input determines all preparations. -/
theorem repeated (v : Fin D ≃ Reg n) (m d l : ℕ) (hS : 0 < S)
    (ht : 0 ≤ t)
    (hs : ((2^b:ℕ):ℝ)*(t*(lists v l hS (blank D m d hS)).scale) ≤ Real.log 2)
    (hc : Meters.Computes m (count d n l) b h k) (s : ℕ) :
    let Q := device v m d S l
    let q := count d n l
    Realized Q v (workspace Q n m q b h k s)
      (fun ω => Rejection.segment (lists v l hS ω) t b h ^ s)
      (cost Q n m q b h k s) := by
  intro Q q
  obtain ⟨y,hy,hn⟩ := hc
  obtain ⟨f,he,hi,ho⟩ := preparation (lists v l hS (blank D m d hS)) ht hs hn
  let w := scratch Q n m q b h k
  have hg := QuerySelector.program hS v m d l t f y
  have hh := common v hS m d l t b h
  exact hh.power ht hs hy (retain he w) (Wires.pad_code hi w)
    (Wires.pad_code ho w) hg s

end Qatlib.Papers.LindbladSim16.MainResults.SparseProgram
