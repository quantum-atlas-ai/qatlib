/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Deviation of coset additions and oblivious carry runways

[GidneyEkera2021], Section 2.9, uses the padding error bounds for the two
encoded additions of [Gidney2019Encoded], Theorems 3.2 and 4.2. We implement
their register arithmetic with explicit modular wraparound and show that,
for each logical input, only the maximum padding word can cause deviation.

## References

* [Gidney and Ekerå, 2021][GidneyEkera2021]
* [Gidney, 2019][Gidney2019Encoded]
-/

namespace Qatlib.Papers.RSAFactoring19

/-- Encode residue `g` with a padding word `c`, add the offset, and wrap at word size
`W`. This is the physical action on one basis index of the coset encoding. -/
def cosetAddWord (N W g k c : ℕ) : ℕ := (g + c * N + k) % W

/-- Encode the low part with an appended padding word and subtract the same word
from the high part modulo its radix. -/
def runwayEncode (B H g c : ℤ) : ℤ × ℤ := (g % B + B * c, (g / B - c) % H)

/-- Add the two offset digits separately, wrapping the low word at its padded radix
and the high word at its original radix. -/
def runwayAddWords (B H L k : ℤ) (encoded : ℤ × ℤ) : ℤ × ℤ :=
  ((encoded.1 + k % B) % (B * L), (encoded.2 + k / B) % H)

/-- Decode the logical word by adding the shifted high digit to the padded low digit
and wrapping at the original logical word size. -/
def runwayDecode (B H : ℤ) (encoded : ℤ × ℤ) : ℤ :=
  (encoded.1 + B * encoded.2) % (B * H)

/-- For every padding word below the maximum, the coset addition has the ideal
residue and remains in the encoded region. The physical size need only contain
all valid encodings. -/
theorem coset_add_word_correct_below_max {N W g k pad : ℕ}
    (hg : g < N) (hk : k < N) (hW : 2 ^ pad * N ≤ W)
    (c : Fin (2 ^ pad)) (hc : c.val + 1 < 2 ^ pad) :
    cosetAddWord N W g k c.val % N = (g + k) % N ∧
      cosetAddWord N W g k c.val < 2 ^ pad * N := by
  have hwide : g + c.val * N + k < 2 ^ pad * N := by
    calc
      g + c.val * N + k < (c.val + 2) * N := by
        rw [Nat.add_mul]
        omega
      _ ≤ 2 ^ pad * N := Nat.mul_le_mul_right N (by omega)
  unfold cosetAddWord
  rw [Nat.mod_eq_of_lt (hwide.trans_le hW)]
  refine ⟨?_, hwide⟩
  rw [show g + c.val * N + k = g + k + c.val * N by omega]
  exact Nat.add_mul_mod_self_right _ _ _

/-- The split addition on every padding word below the maximum decodes to ordinary
logical addition. The offset can be signed. For binary radices this is the action
in [Gidney2019Encoded], Definition 4.1. -/
theorem runway_add_words_correct_below_max {B H : ℤ} (hB : 0 < B) (g k : ℤ)
    {pad : ℕ} (c : Fin (2 ^ pad)) (hc : c.val + 1 < 2 ^ pad) :
    runwayDecode B H (runwayAddWords B H (2 ^ pad) k (runwayEncode B H g c.val)) =
      (g + k) % (B * H) := by
  let low := g % B + B * (c.val : ℤ) + k % B
  let high := (g / B - (c.val : ℤ)) % H + k / B
  have hglo := Int.emod_nonneg g hB.ne'
  have hklo := Int.emod_nonneg k hB.ne'
  have hc0 : (0 : ℤ) ≤ c.val := Int.natCast_nonneg _
  have hlo : 0 ≤ low := by
    dsimp [low]
    exact add_nonneg (add_nonneg hglo (mul_nonneg hB.le hc0)) hklo
  have hgc := Int.emod_lt_of_pos g hB
  have hkc := Int.emod_lt_of_pos k hB
  have hpad : (c.val : ℤ) + 2 ≤ (2 : ℤ) ^ pad := by
    exact_mod_cast (show c.val + 2 ≤ 2 ^ pad by omega)
  have hcut : low < B * (2 : ℤ) ^ pad := by
    calc
      low < B * ((c.val : ℤ) + 2) := by
        dsimp [low]
        nlinarith only [hgc, hkc]
      _ ≤ B * (2 : ℤ) ^ pad := mul_le_mul_of_nonneg_left hpad hB.le
  have hhigh : (high % H) ≡ g / B - (c.val : ℤ) + k / B [ZMOD H] :=
    (Int.mod_modEq high H).trans ((Int.mod_modEq (g / B - (c.val : ℤ)) H).add_right (k / B))
  change (low % (B * 2 ^ pad) + B * (high % H)) % (B * H) = _
  rw [Int.emod_eq_of_lt hlo hcut]
  calc
    (low + B * (high % H)) % (B * H) =
        (low + B * (g / B - (c.val : ℤ) + k / B)) % (B * H) :=
      ((hhigh.mul_left' (c := B)).add_left low).eq
    _ = (g + k) % (B * H) := by
      congr 1
      dsimp [low]
      linear_combination (Int.emod_add_mul_ediv g B) + (Int.emod_add_mul_ediv k B)

/-- An event supported on the maximum padding word has probability at most one
divided by the number of padding words. -/
private theorem max_padding_fault_fraction (pad : ℕ)
    (bad : Fin (2 ^ pad) → Prop) [DecidablePred bad]
    (hbad : ∀ c, bad c → c.val = 2 ^ pad - 1) :
    ((Finset.univ.filter bad).card : ℝ) / (2 ^ pad : ℕ) ≤ 1 / (2 : ℝ) ^ pad := by
  have hp : 0 < (2 : ℕ) ^ pad := by positivity
  let last : Fin (2 ^ pad) := ⟨2 ^ pad - 1, by omega⟩
  have hm : Finset.univ.filter bad ⊆ {last} := by
    intro c hc
    exact Finset.mem_singleton.2 (Fin.ext (hbad c (Finset.mem_filter.1 hc).2))
  have hc : (Finset.univ.filter bad).card ≤ 1 :=
    (Finset.card_le_card hm).trans_eq (Finset.card_singleton last)
  push_cast
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

/-- The coset addition of [Gidney2019Encoded], Definition 3.1, has value-or-leakage
deviation at most `2 ^ (-pad)` for every input residue. -/
theorem coset_addition_deviation_le {N g k : ℕ} (hg : g < N) (hk : k < N) (pad : ℕ) :
    let W := 2 ^ (pad + Nat.clog 2 N)
    ((Finset.univ.filter (fun c : Fin (2 ^ pad) =>
      cosetAddWord N W g k c.val % N ≠ (g + k) % N ∨
        2 ^ pad * N ≤ cosetAddWord N W g k c.val)).card : ℝ) / (2 ^ pad : ℕ) ≤
      1 / (2 : ℝ) ^ pad := by
  let W := 2 ^ (pad + Nat.clog 2 N)
  have hW : 2 ^ pad * N ≤ W := by
    rw [show W = 2 ^ pad * 2 ^ Nat.clog 2 N by simp [W, pow_add]]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) N)
  apply max_padding_fault_fraction
  intro c h
  by_contra hmax
  have hgood := coset_add_word_correct_below_max hg hk hW c (by omega)
  exact h.elim (fun h => h hgood.1) (fun h => (not_le_of_gt hgood.2) h)

/-- The oblivious carry-runway addition of [Gidney2019Encoded], Definition 4.1,
has deviation at most `2 ^ (-pad)` for every logical word and signed offset.
The two register radices correspond to the low and high positions. -/
theorem runway_addition_deviation_le {B : ℤ} (hB : 0 < B) (H g k : ℤ) (pad : ℕ) :
    ((Finset.univ.filter (fun c : Fin (2 ^ pad) =>
      runwayDecode B H (runwayAddWords B H (2 ^ pad) k (runwayEncode B H g c.val)) ≠
        (g + k) % (B * H))).card : ℝ) / (2 ^ pad : ℕ) ≤ 1 / (2 : ℝ) ^ pad := by
  apply max_padding_fault_fraction
  intro c h
  by_contra hmax
  exact h (runway_add_words_correct_below_max hB g k c (by omega))

end Qatlib.Papers.RSAFactoring19
