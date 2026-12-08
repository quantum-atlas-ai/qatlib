/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NonabelianHSP98.MainResults.FourierGeneratorRecovery

set_option warningAsError true

open Qatlib.Papers.NonabelianHSP98.MainResults.WreathGroup
open Qatlib.Papers.NonabelianHSP98.MainResults.WreathGroup.Wreath
open Qatlib.Papers.NonabelianHSP98.MainResults.VectorModel
open Qatlib.Papers.NonabelianHSP98.MainResults.VectorModel.Orthogonal
open Qatlib.Papers.NonabelianHSP98.MainResults
open scoped Classical

example (U : Subgroup (Wreath 1)) (samples : Set (Wreath 1)) {ι : Type}
    (basis : Module.Basis ι (ZMod 2) (sampleKernel samples))
    (hbase : U ⊓ base 1 = ⊥)
    (hspan : frequencySpan samples = fourierSupport U false ⊔ fourierSupport U true) :
    Subgroup.closure (Set.range (fun i => phiInv (basis i : Vec 1))) = U := by
  simpa using recover_wreath_generators U samples ∅ basis (by simp [hbase]) hspan

example (U : Subgroup (Wreath 1)) :
    ((mixedFourierLaw U).probEvent (L := 8)
      (fun xs => ∃ g : Wreath 1, g ∉ U ⊓ conjSub U ∧
        ∀ i, dot (phi g) (readFourierDraw U (xs i)) = 0)) ≤
      8 * (3 / 4 : ℝ)^8 := by
  simpa only [show 2 * 1 + 1 = 3 by decide, show (2 : ℝ)^3 = 8 by norm_num] using
    mixed_fourier_failure_bound U 8
