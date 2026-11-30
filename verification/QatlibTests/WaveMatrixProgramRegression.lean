/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.WaveMatrix23.ProgramComposition

set_option warningAsError true

open Qatlib.Papers.WaveMatrix23
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

example {I J : Type} [Fintype I] [DecidableEq I] (L : J → Matrix I I ℂ) (x y : J) :
    wordProduct L [x, y] = L x * L y := by
  simp [wordProduct]

example {D : ℕ} (A B : QuantumChannel D D) (c t : ℝ) :
    (programWord A B 1 c t 3).length = 3 :=
  programWord_length A B 1 c t 3

example (v : ℝ) (h : v ≠ 0) : ‖(Real.sqrt (programScale v))⁻¹ • v‖ = 1 :=
  normalized_program_norm v h
