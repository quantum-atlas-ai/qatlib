/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NilpotentHSP07.CosetFourier.OracleCosetPreparation
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.NilpotentHSP07.MainResults (Hides)
open Qatlib.Concepts.WalkFind.UniformThree (dualLabeling)
open Qatlib.Papers.NilpotentHSP07.CosetFourier

noncomputable section

example (x : Multiplicative (ZMod 3)) :
    let ι := MonoidHom.id (Multiplicative (ZMod 3))
    let e := dualLabeling (ZMod 3)
    let f : Multiplicative (ZMod 3) → ZMod 3 := Multiplicative.toAdd
    let W := fourierPreparation (A := ZMod 3) ι e
    QueryCount W = 1 ∧ GateCount W = 2 ∧ Run (valueOracle (ZMod 3) f) W
      (TensorState (TensorState (Uniform (Multiplicative (ZMod 3))) (Uniform (ZMod 3)))
        (Ket 0)) ((x, e.symm 0), 0) ≠ 0 := by
  dsimp only
  let ι := MonoidHom.id (Multiplicative (ZMod 3))
  let e := dualLabeling (ZMod 3)
  let f : Multiplicative (ZMod 3) → ZMod 3 := Multiplicative.toAdd
  have hf : Hides f ⊥ := by
    intro a b
    change a = b ↔ a⁻¹ * b ∈ (⊥ : Subgroup (Multiplicative (ZMod 3)))
    rw [Subgroup.mem_bot, inv_mul_eq_one]
  have h := fourier_preparation_run ι e ⊥ f hf
  have hsurj : ι.range = ⊤ :=
    MonoidHom.range_eq_top.mpr fun z => ⟨z, rfl⟩
  let _ : ι.range.Normal := hsurj ▸ inferInstanceAs (⊤ : Subgroup _).Normal
  refine ⟨h.2.1, h.2.2.1, ?_⟩
  apply (fourier_preparation_support ι e ⊥ f hf 1 x).2.mpr
  simp [hsurj]
