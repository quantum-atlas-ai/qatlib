/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.ShiftSpectrum
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

/-!
# Cyclic Fourier entries and eigenphase with the source signs

[Kitaev1995], Section 5, Equation (22). Take the standard
positive-phase cyclic character labels. The forward cyclic
shift has the negative eigenphase in this convention.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Concepts.HspRecovery.AbelianSampling
open Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The cyclic Fourier matrix has the exact positive exponential
coefficient of the original equation for every canonical address. -/
theorem cyclic_fourier_entry {q : ℕ} [NeZero q] (a b : ZMod q) :
    characterQFT (ZMod q) (AddChar.zmodAddEquiv (n := q)).toEquiv b a =
      (((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) * (b.val : ℂ) / (q : ℂ)) := by
  rw [characterQFT_entry]
  simp only [ZMod.card]
  change (((Real.sqrt (q : ℝ))⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (a*b) = _
  have hc : (((a.val : ℤ) * (b.val : ℤ) : ℤ) : ZMod q) = a*b := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hc, ZMod.stdAddChar_coe]
  push_cast
  ring_nf

/-- The forward cyclic shift has the source negative eigenphase
on the positively labeled Fourier vector. -/
theorem cyclic_shift_negative_phase {q : ℕ} [NeZero q] (a : ZMod q) :
    let labels := (AddChar.zmodAddEquiv (n := q)).toEquiv
    orbitRegMatrix (ZMod q) (1 : ZMod q) *ᵥ (fun b => characterQFT (ZMod q) labels b a) =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (q : ℂ))) •
        (fun b => characterQFT (ZMod q) labels b a) := by
  let labels := (AddChar.zmodAddEquiv (n := q)).toEquiv
  have he : labels a (-(1 : ZMod q)) =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (q : ℂ))) := by
    change ZMod.stdAddChar (a * -(1 : ZMod q)) = _
    have hc : ((-(a.val : ℤ) : ℤ) : ZMod q) = a * -(1 : ZMod q) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    rw [← hc, ZMod.stdAddChar_coe]
    push_cast
    ring_nf
  change orbitRegMatrix (ZMod q) (1 : ZMod q) *ᵥ (fun b => characterQFT (ZMod q) labels b a) = _
  rw [characterQFT_shift_eigen, he]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
