/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.GroupTheory.OrderOfElement
public import Qatlib.Papers.AffineHSP02.MainResults.PairQuadrature

@[expose] public section

/-!
# Relative phase of the adjacent Fourier rows

In [MooreEtAl2002], §3, the adjacent phase difference is the selected row
frequency times the fixed shift from the multiplier. The endpoint of
the row cycle has the same phase rule.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.AffineHSP02.MainResults

open Qatlib.Papers.AffineHSP02.MainResults (phase measProb)

/-- The next row of a nonempty cycle, wrapped back to zero. -/
def nextRow {q : ℕ} (u : Fin q) : Fin q :=
  ⟨if u.val + 1 = q then 0 else u.val + 1, by split <;> omega⟩

/-- The successive multiplier is the original multiplier times the base,
including when the last index wraps to the first. -/
theorem pow_next_row {q : ℕ} {R : Type} [Monoid R] (a : R)
    (ha : a ^ q = 1) (u : Fin q) :
    a ^ (nextRow u).val = a ^ u.val * a := by
  change a ^ (if u.val + 1 = q then 0 else u.val + 1) = _
  split
  · rename_i h
    rw [← pow_succ, h, ha, pow_zero]
  · rw [pow_succ]

/-- The source cyclic pair has relative character frequency
`k * a^u * (a-1)` and keeps the column-dependent phase in the common factor. -/
theorem adjacent_phase_factors {p q : ℕ} [NeZero p]
    (a k b c : ZMod p) (ha : a ^ q = 1) (u : Fin q) :
    ZMod.stdAddChar (k * a ^ (nextRow u).val * b - c) =
      ZMod.stdAddChar (k * a ^ u.val * b - c) *
        ZMod.stdAddChar ((k * a ^ u.val * (a - 1)) * b) := by
  rw [← AddChar.map_add_eq_mul, pow_next_row a ha]
  congr 1
  ring

/-- The modular character agrees with the real phase convention used by
the repaired readout, for arbitrary integer representatives. -/
theorem std_char_phase {p : ℕ} [NeZero p] (m b : ℤ) :
    ZMod.stdAddChar ((m : ZMod p) * (b : ZMod p)) =
      Complex.exp (((phase p m b : ℝ) : ℂ) * Complex.I) := by
  rw [← Int.cast_mul, ZMod.stdAddChar_coe]
  congr 1
  simp only [phase, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_intCast, Complex.ofReal_natCast]
  ring

/-- Applying the repaired readout to the two exact cyclic Fourier phases
has the outcome law at their actual frequency, for any column phase. -/
theorem adjacent_row_outcome {p q : ℕ} [NeZero p]
    (a k : ZMod p) (b c : ℤ) (ha : a ^ q = 1) (u : Fin q)
    (m : ℤ) (hm : (m : ZMod p) = k * a ^ u.val * (a - 1)) (o : Bool × Bool) :
    let ψ : Bool → ℂ := fun s =>
      ZMod.stdAddChar (k * a ^ (if s then nextRow u else u).val * (b : ZMod p) -
        (c : ZMod p)) / (Real.sqrt 2 : ℂ)
    ‖quadratureOutput ψ o‖ ^ 2 / 2 = measProb p m b o := by
  let h : ZMod p := k * a ^ u.val * (b : ZMod p) - (c : ZMod p)
  let α : ℝ := 2 * Real.pi * (h.val : ℝ) / p
  have hchar : ZMod.stdAddChar h = Complex.exp ((α : ℂ) * Complex.I) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    simp only [α, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast]
    ring
  have hs : (fun s : Bool =>
      ZMod.stdAddChar (k * a ^ (if s then nextRow u else u).val * (b : ZMod p) -
        (c : ZMod p)) / (Real.sqrt 2 : ℂ)) =
      (fun s : Bool => Complex.exp (((α + (if s then phase p m b else 0) : ℝ) : ℂ) *
        Complex.I) / (Real.sqrt 2 : ℂ)) := by
    funext s
    cases s
    · simpa [h] using congrArg (· / (Real.sqrt 2 : ℂ)) hchar
    · simp only [ite_true]
      rw [adjacent_phase_factors a k (b : ZMod p) (c : ZMod p) ha u, ← hm,
        std_char_phase, ← show h = k * a ^ u.val * (b : ZMod p) - (c : ZMod p) by rfl, hchar, Complex.ofReal_add, add_mul,
        Complex.exp_add]
  change ‖quadratureOutput _ o‖ ^ 2 / 2 = _
  rw [hs]
  exact quadrature_output_probability p m b α o

end Qatlib.Papers.AffineHSP02.MainResults
