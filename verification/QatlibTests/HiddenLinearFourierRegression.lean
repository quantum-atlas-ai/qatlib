/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HiddenLinear95.FourierDecoding

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.HiddenLinear95.FourierDecoding

/-- The order-37 observation at (5, 35) determines the coefficient modulo 15. -/
example : roundedNumerator 15 (35 : Fin 37) ≡
    7 * frequencyQuotient 15 (5 : Fin 37) [ZMOD 15] :=
  roundedNumerator_modEq (by decide) ⟨0, by decide⟩

/-- The order-37 observation at (13, 12) wraps once more and gives residue 1 modulo 3. -/
example : (7 : ℤ) ≡ 1 [ZMOD ((15 / Nat.gcd 15 5 : ℕ) : ℤ)] := by
  have h := roundedNumerator_modEq (q := 15) (a := 7) (s₁ := (13 : Fin 37))
    (s₂ := (12 : Fin 37)) (by decide) ⟨-2, by decide⟩
  exact candidate_modEq_of_frequency (q := 15) (v := 5) (s := 5) (by decide) h (by decide)

/-- Nonunit frequency 5 gives a recursive problem of modulus 5 with the same fibre bound. -/
example : 3 * 5 = (15 : ℕ) ∧ 1 < (3 : ℕ) ∧ 5 < (15 : ℕ) ∧ 2 < Nat.minFac 5 := by
  apply nonunit_modulus (q := 15) (v := 5) (m := 2) (by decide) (by decide) (by decide)
  have hp := (Nat.minFac_prime (by decide : (15 : ℕ) ≠ 1)).two_le
  by_contra h
  have he : (15 : ℕ).minFac = 2 := by omega
  have hd := Nat.minFac_dvd 15
  rw [he] at hd
  exact (by decide : ¬ (2 : ℕ) ∣ 15) hd

/-- At modulus 18 the unreduced frequency 12 is not invertible modulo 3. -/
example : ¬ Nat.Coprime 12 (18 / Nat.gcd 18 12) := by decide

/-- The reduced frequency still decodes the residue of the hidden coefficient. -/
example : (1 : ℤ) ≡ frequencyCandidate 18 12 12 [ZMOD 3] :=
  measured_candidate_modEq (q := 18) (a := 1) (s₁ := (257 : Fin 385))
    (s₂ := (257 : Fin 385)) (by decide) (by decide) ⟨0, by decide⟩

#print axioms roundedNumerator_modEq
#print axioms measured_candidate_modEq
#print axioms recursion_step
