/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Algebraic.Fourier.PeriodSampling.OrderRecovery.RandomBaseFactor
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Repetition with uniform unit bases

[NielsenChuang2010], Theorem 5.3 and Appendix 4, Theorem A4.13. The corrected
one-base estimate concerns exact multiplicative orders and uniform units.
Count failed length-t histories directly to propagate that estimate to
independent draws with replacement. An approximate order readout introduces
another success event.
-/

@[expose] public section

namespace Qatlib.Papers.NielsenChuang10

open Qatlib.Concepts.PeriodSampling.OrderRecovery
open scoped Classical

/-- Among all length-t lists of uniform units, the fraction with no successful
exact-order extraction is the t-th power of the one-draw failure probability. -/
theorem failed_history_fraction (N t : ℕ) [NeZero N] :
    ((Finset.univ.filter (fun xs : Fin t → (ZMod N)ˣ =>
      ∀ i, ¬ randomBaseGood N (xs i))).card : ℝ) /
      Fintype.card (Fin t → (ZMod N)ˣ) = (1 - randomBaseSuccess N) ^ t := by
  classical
  let bad := Finset.univ.filter (fun a : (ZMod N)ˣ => ¬ randomBaseGood N a)
  have hist : Finset.univ.filter (fun xs : Fin t → (ZMod N)ˣ =>
        ∀ i, ¬ randomBaseGood N (xs i)) = Fintype.piFinset (fun _ : Fin t => bad) := by
    ext xs
    simp [bad, Fintype.mem_piFinset]
  have part := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod N)ˣ))
    (fun a => randomBaseGood N a)
  have total : (0 : ℝ) < Fintype.card (ZMod N)ˣ := by exact_mod_cast Fintype.card_pos
  have sumCounts : (((Finset.univ.filter (fun a : (ZMod N)ˣ => randomBaseGood N a)).card : ℝ)
      + (bad.card : ℝ)) = Fintype.card (ZMod N)ˣ := by exact_mod_cast (by simpa [bad] using part)
  rw [hist, Fintype.card_piFinset_const, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_pow, ← div_pow]
  congr 1
  unfold randomBaseSuccess
  field_simp
  linarith

/-- The erratum's uniform-base lower bound on the success of exact-order
factor extraction also covers a single prime-power CRT component, for
which the claimed lower bound is zero. -/
theorem corrected_base_bound (N : ℕ) [NeZero N] (hN : 1 < N) (ho : Odd N) :
    1 - (2 : ℝ) ^ (-(N.primeFactors.card - 1 : ℤ)) ≤ randomBaseSuccess N := by
  by_cases hk : 2 ≤ N.primeFactors.card
  · exact random_base_crt_success_bound N hN ho hk
  · have hpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hN)
    have hone : N.primeFactors.card = 1 := by omega
    simp only [hone, Nat.cast_one, sub_self, neg_zero, zpow_zero]
    unfold randomBaseSuccess
    positivity

/-- For t independent unit draws on an odd modulus greater than one,
the all-failure probability satisfies the corrected
CRT bound raised to t. The zero-draw case is included. -/
theorem crt_retry_failure (N t : ℕ) [NeZero N] (hN : 1 < N) (ho : Odd N) :
    ((Finset.univ.filter (fun xs : Fin t → (ZMod N)ˣ =>
      ∀ i, ¬ randomBaseGood N (xs i))).card : ℝ) /
      Fintype.card (Fin t → (ZMod N)ˣ) ≤ ((2 : ℝ) ^ (-(N.primeFactors.card - 1 : ℤ))) ^ t := by
  rw [failed_history_fraction]
  have h := corrected_base_bound N hN ho
  apply pow_le_pow_left₀ _ (by linarith) t
  unfold randomBaseSuccess
  rw [← div_eq_inv_mul]
  apply sub_nonneg.mpr
  apply (div_le_one (by exact_mod_cast Fintype.card_pos)).mpr
  exact_mod_cast Finset.card_le_univ _

end Qatlib.Papers.NielsenChuang10
