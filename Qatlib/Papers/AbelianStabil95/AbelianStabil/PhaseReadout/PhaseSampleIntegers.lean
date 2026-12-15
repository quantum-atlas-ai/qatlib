/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.KitaevReadout.EigenphaseHadamardTest

@[expose] public section

/-!
# Integer coordinates of the empirical Hadamard direction

[Kitaev1995], Section 3.2. For each nonempty pair of sample blocks, the
argument of the empirical vector equals the argument of a vector whose
coordinates are signed integer counts. This representation uses the
outcome bits of the source Hadamard tests.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.HspRecovery.KitaevReadout
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The number of true outcomes in the cosine block and the sine block. -/
def phaseSampleCounts (s : ℕ) (x : Fin (s+s) → Bool) : ℕ × ℕ :=
  (∑ j : Fin s, (x (Fin.castAdd s j)).toNat, ∑ j : Fin s, (x (Fin.natAdd s j)).toNat)

/-- The two signed integer coordinates of the empirical direction. -/
def phaseSampleCoordinates (s : ℕ) (x : Fin (s+s) → Bool) : ℤ × ℤ :=
  let c := phaseSampleCounts s x
  ((s : ℤ)-2*(c.1 : ℤ), 2*(c.2 : ℤ)-(s : ℤ))

/-- Both signed coordinates have magnitude at most the sample size. -/
theorem phase_sample_coordinates_bound (s : ℕ) (x : Fin (s+s) → Bool) :
    |(phaseSampleCoordinates s x).1| ≤ (s : ℤ) ∧ |(phaseSampleCoordinates s x).2| ≤ (s : ℤ) := by
  have h (f : Fin s → Bool) : (∑ j : Fin s, (f j).toNat) ≤ s := by
    calc
      _ ≤ ∑ _ : Fin s, (1 : ℕ) := Finset.sum_le_sum (fun j _ => by cases f j <;> decide)
      _ = s := by simp
  have h₁ := h (fun j => x (Fin.castAdd s j))
  have h₂ := h (fun j => x (Fin.natAdd s j))
  have hc₁ : ((phaseSampleCounts s x).1 : ℤ) ≤ s := by exact_mod_cast h₁
  have hc₂ : ((phaseSampleCounts s x).2 : ℤ) ≤ s := by exact_mod_cast h₂
  simp only [phaseSampleCoordinates, abs_le]
  omega

/-- The direction used by the source phase estimator is exactly the
argument of the signed integer sample vector. -/
theorem phase_sample_integer_argument (s : ℕ) (x : Fin (s+s) → Bool) (hs : 0 < s) :
    eigenphaseDecode s x =
      Complex.arg ⟨((phaseSampleCoordinates s x).1 : ℝ), ((phaseSampleCoordinates s x).2 : ℝ)⟩ /
        (2*Real.pi) := by
  let c := phaseSampleCounts s x
  have h (f : Fin s → Bool) : ((∑ j : Fin s, (f j).toNat : ℕ) : ℝ) =
      ∑ j : Fin s, (if f j then (1 : ℝ) else 0) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    cases f j <;> norm_num
  have hcos : (c.1 : ℝ) = ∑ j : Fin s, (if x (Fin.castAdd s j) then (1 : ℝ) else 0) :=
    h (fun j => x (Fin.castAdd s j))
  have hsin : (c.2 : ℝ) = ∑ j : Fin s, (if x (Fin.natAdd s j) then (1 : ℝ) else 0) :=
    h (fun j => x (Fin.natAdd s j))
  let v : ℂ := ((1-2*((c.1 : ℝ)/s) : ℝ) : ℂ) +
    ((2*((c.2 : ℝ)/s)-1 : ℝ) : ℂ)*Complex.I
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hv : ((s : ℝ) : ℂ)*v =
      ⟨((phaseSampleCoordinates s x).1 : ℝ), ((phaseSampleCoordinates s x).2 : ℝ)⟩ := by
    apply Complex.ext <;>
      simp only [v, phaseSampleCoordinates, ← show c = phaseSampleCounts s x from rfl,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, zero_mul, mul_zero,
        zero_add, add_zero, sub_zero, mul_one]
    · field_simp
    · field_simp
  unfold eigenphaseDecode
  rw [← hcos, ← hsin, ← hv, Complex.arg_real_mul v hsR]
  dsimp only [v]
  push_cast
  rfl

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
