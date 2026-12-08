/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Register widths for equal-length codes

The comparison in [Gu and Jordan, 2025](https://arxiv.org/abs/2510.06603v1), §3.3, assumes binary basis encoding of
one alphabet element. It compares alphabets of size `q^2` and `q^3` at
the same block length `q^3`.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.AlgGeomCode25.MainResults

/-- A basis register of width `w` encodes an alphabet exactly when its
ceiling binary logarithm is at most `w`. -/
theorem register_width_iff (S : Type) [Fintype S] (w : ℕ) :
    Nonempty (S ↪ (Fin w → Bool)) ↔ Nat.clog 2 (Fintype.card S) ≤ w := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  rw [Function.Embedding.nonempty_iff_card_le]
  simp

/-- The Hermitian and Reed–Solomon alphabet widths at the same block
length are the ceilings of the two logarithms printed in the paper. -/
theorem two_alphabet_widths (q : ℕ) :
    Nat.clog 2 (q ^ 2) = ⌈2 * Real.logb 2 q⌉₊ ∧
    Nat.clog 2 (q ^ 2) = ⌈(2 / 3 : ℝ) * Real.logb 2 ((q ^ 3 : ℕ) : ℝ)⌉₊ ∧
    Nat.clog 2 (q ^ 3) = ⌈Real.logb 2 ((q ^ 3 : ℕ) : ℝ)⌉₊ := by
  have h (k : ℕ) : Nat.clog 2 (q ^ k) = ⌈(k : ℝ) * Real.logb 2 q⌉₊ := by
    rw [← Real.natCeil_logb_natCast, Nat.cast_pow, Real.logb_pow]
    norm_num
  refine ⟨by simpa using h 2, ?_, (Real.natCeil_logb_natCast 2 (q ^ 3)).symm⟩
  rw [Nat.cast_pow, Real.logb_pow, h 2]
  congr 1
  norm_num
  ring

/-- Ceiling effects change the two-thirds width comparison by less than
one qubit per field element. -/
theorem alphabet_width_rounding (q : ℕ) (hq : 1 ≤ q) :
    |(Nat.clog 2 (q ^ 2) : ℝ) - (2/3) * (Nat.clog 2 (q ^ 3) : ℝ)| < 1 := by
  obtain ⟨hh, _, hr⟩ := two_alphabet_widths q
  have hlog : 0 ≤ Real.logb 2 q :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hq)
  have hH₀ := Nat.le_ceil (2 * Real.logb 2 q)
  have hH₁ := Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hlog : 0 ≤ 2 * Real.logb 2 q)
  have hR₀ := Nat.le_ceil (3 * Real.logb 2 q)
  have hR₁ := Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hlog : 0 ≤ 3 * Real.logb 2 q)
  have hR : Nat.clog 2 (q ^ 3) = ⌈3 * Real.logb 2 q⌉₊ := by
    rw [hr, Nat.cast_pow, Real.logb_pow]
    norm_num
  rw [hh, hR, abs_lt]
  constructor <;> linarith

end Qatlib.Papers.AlgGeomCode25.MainResults
