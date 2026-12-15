/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.AbelianSampling.ContinuedFractionRecoveryCorrected
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

/-!
# Continued fraction recovery on the permutation phase grid

[Kitaev1995], Theorem 1, recovers a rational phase of denominator at most
`2^n` from a measured numerator on the grid of denominator `2^(2*n+1)`.
The executable list scan uses the corrected Euclidean quotient prefixes.
The phase zero test treats both sides of the wrap at one.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.HspRecovery.AbelianSampling

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The denominator of the measured phase grid in Theorem 1. -/
def permutationPhaseGridSize (n : ℕ) : ℕ := 2 ^ (2 * n + 1)

/-- The measurement grid has positive denominator. -/
theorem permutation_phase_grid_size_pos (n : ℕ) : 0 < permutationPhaseGridSize n := by
  unfold permutationPhaseGridSize
  positivity

/-- The finite continued fraction candidates tested by the source algorithm.
The quotients come from the actual measured numerator and denominator. -/
def permutationPhaseCandidates (n y : ℕ) : List ℚ :=
  let qs := euclidQuotients (permutationPhaseGridSize n) y
  (List.range (qs.length + 1)).map fun k => cfValue (0 :: qs.take k)

/-- A positive candidate is canonical, has bounded denominator, and lies in
the permitted measurement window. -/
def PermutationPhaseAccept (n y : ℕ) (r : ℚ) : Prop :=
  0 < r ∧ r < 1 ∧ r.den ≤ 2^n ∧
    |(y : ℚ) / permutationPhaseGridSize n - r| ≤ 1 / (permutationPhaseGridSize n : ℚ)

instance (n y : ℕ) (r : ℚ) : Decidable (PermutationPhaseAccept n y r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Recovers the rational phase from a grid index. The endpoint test
identifies phase zero, and the remaining indices use the finite Euclidean
continued fraction scan. -/
def permutationPhaseCfDecode (n y : ℕ) : Option ℚ :=
  if y ≤ 1 ∨ permutationPhaseGridSize n ≤ y + 1 then some 0
  else (permutationPhaseCandidates n y).find? fun r => decide (PermutationPhaseAccept n y r)

/-- A strict positive phase below one is represented by its positive
coprime natural numerator and denominator. -/
private theorem positive_rational_representation (r : ℚ) (hr : 0 < r) (hr1 : r < 1) :
    let p := r.num.natAbs
    0 < p ∧ p < r.den ∧ Nat.Coprime r.den p ∧ (p : ℚ) / r.den = r := by
  dsimp only
  have hnum : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr.le)
  have hnumQ : (r.num.natAbs : ℚ) = (r.num : ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hnum
  have he : (r.num.natAbs : ℚ) / r.den = r := by rw [hnumQ, Rat.num_div_den]
  have hrden : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  have hp : 0 < r.num.natAbs := by
    by_contra hn
    have hz : r.num.natAbs = 0 := Nat.eq_zero_of_not_pos hn
    rw [hz, Nat.cast_zero, zero_div] at he
    linarith
  have hlt : (r.num.natAbs : ℚ) < r.den :=
    (div_lt_one hrden).mp (he.trans_lt hr1)
  exact ⟨hp, by exact_mod_cast hlt, r.reduced.symm, he⟩

/-- Every measured quotient prefix occurs in the finite candidate list.
Taking a prefix beyond the end gives the full list. -/
private theorem permutation_phase_prefix_mem (n y k : ℕ) :
    cfValue (0 :: (euclidQuotients (permutationPhaseGridSize n) y).take k) ∈
      permutationPhaseCandidates n y := by
  let qs := euclidQuotients (permutationPhaseGridSize n) y
  change cfValue (0 :: qs.take k) ∈
    (List.range (qs.length + 1)).map (fun j => cfValue (0 :: qs.take j))
  apply List.mem_map.mpr
  refine ⟨min k qs.length, List.mem_range.mpr (by omega), ?_⟩
  by_cases hk : k ≤ qs.length
  · rw [min_eq_left hk]
  · rw [min_eq_right (by omega), List.take_of_length_le le_rfl,
      List.take_of_length_le (by omega)]

/-- The bounded-denominator tests in the source window can accept at most
one positive rational. -/
theorem permutation_phase_positive_candidate_unique (n y : ℕ) (hn : 0 < n)
    (hy : 0 < y) (hyM : y < permutationPhaseGridSize n)
    (r u : ℚ) (hr : PermutationPhaseAccept n y r) (hu : PermutationPhaseAccept n y u) :
    r = u := by
  obtain ⟨hr0, hr1, hrd, hrw⟩ := hr
  obtain ⟨hu0, hu1, hud, huw⟩ := hu
  obtain ⟨hp, hpr, _, he⟩ := positive_rational_representation r hr0 hr1
  obtain ⟨hq, hqu, _, hf⟩ := positive_rational_representation u hu0 hu1
  rw [← he, ← hf]
  exact kitaev_measurement_identifies_phase (n := n) (p' := y) (q' := permutationPhaseGridSize n)
    hn hp hpr hrd hq hqu hud hy hyM rfl (by simpa only [he] using hrw)
      (by simpa only [hf] using huw)

/-- The executable continued fraction scan returns the unique accepted
positive rational when the measured index is away from both zero endpoints. -/
theorem permutation_phase_cf_positive_correct (n y : ℕ) (hn : 0 < n)
    (hy : 1 < y) (hyM : y + 1 < permutationPhaseGridSize n)
    (r : ℚ) (hr : PermutationPhaseAccept n y r) :
    permutationPhaseCfDecode n y = some r := by
  obtain ⟨hp, hpr, hcop, he⟩ := positive_rational_representation r hr.1 hr.2.1
  have hh := (kitaev_euclid_quotients_corrected (n := n) (p' := y)
    hr.2.2.1 hp hpr hcop (q' := permutationPhaseGridSize n) rfl
    (by omega) (by omega) (by simpa only [he] using hr.2.2.2)).2.2
  have hmem : r ∈ permutationPhaseCandidates n y := by
    rcases hh with hh | hh
    · rw [← he, ← hh]
      exact permutation_phase_prefix_mem _ _ _
    · rw [← he, ← hh]
      exact permutation_phase_prefix_mem _ _ _
  rw [permutationPhaseCfDecode, ite_eq_right (by omega)]
  let accept := fun u : ℚ => decide (PermutationPhaseAccept n y u)
  let cs := permutationPhaseCandidates n y
  change cs.find? accept = some r
  cases hfind : cs.find? accept with
  | none =>
    have ha := List.find?_eq_none.mp hfind r hmem
    exact False.elim (ha (decide_eq_true hr))
  | some u =>
    have hea : accept u = true := List.find?_some hfind
    have hu : PermutationPhaseAccept n y u := of_decide_eq_true hea
    exact congrArg some (permutation_phase_positive_candidate_unique _ _ hn (by omega) (by omega)
      _ _ hu hr)

/-- The tolerance on the source grid is smaller than half the distance
from zero to the nearest positive bounded-denominator phase. -/
private theorem permutation_phase_half_gap (n : ℕ) (hn : 0 < n) :
    (2 : ℚ) / permutationPhaseGridSize n < 1 / (2 : ℚ)^n := by
  have hp : (0 : ℚ) < (2 : ℚ)^n := by positivity
  have hp1 : (1 : ℚ) < (2 : ℚ)^n := one_lt_pow₀ (by norm_num) (by omega)
  have hM : ((permutationPhaseGridSize n : ℕ) : ℚ) = 2 * (2 : ℚ)^n * (2 : ℚ)^n := by
    unfold permutationPhaseGridSize
    push_cast
    rw [show 2 * n + 1 = n + n + 1 by omega, pow_succ, pow_add]
    ring
  rw [hM, div_lt_div_iff₀ (by positivity) hp]
  nlinarith only [mul_pos hp (sub_pos.mpr hp1)]

/-- The phase window is interpreted on the circle. At positive phases the
normalized grid index lies strictly away from the zero endpoints and meets
the ordinary absolute-value test. -/
private theorem positive_wrapped_grid_window (n y : ℕ) (hn : 0 < n)
    (hyM : y < permutationPhaseGridSize n)
    (r : ℚ) (hr : 0 < r) (hr1 : r < 1) (hrd : r.den ≤ 2^n)
    (hw : ∃ m : ℤ, |(y : ℚ) / permutationPhaseGridSize n - r + m| ≤
      1 / (permutationPhaseGridSize n : ℚ)) :
    1 < y ∧ y + 1 < permutationPhaseGridSize n ∧ PermutationPhaseAccept n y r := by
  let M := permutationPhaseGridSize n
  let x : ℚ := (y : ℚ) / M
  let δ : ℚ := 1 / (M : ℚ)
  have hM : (0 : ℚ) < M := by exact_mod_cast permutation_phase_grid_size_pos n
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x < 1 := (div_lt_one hM).mpr (by exact_mod_cast hyM)
  have hδ : (2 : ℚ) * δ < 1 / (2 : ℚ)^n := by
    simpa only [δ, M, mul_one_div] using permutation_phase_half_gap n hn
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨hp, hpr, _, he⟩ := positive_rational_representation r hr hr1
  have hden : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  have hdenB : (r.den : ℚ) ≤ (2 : ℚ)^n := by exact_mod_cast hrd
  have hlo : (1 : ℚ) / (2 : ℚ)^n ≤ r := calc
    _ ≤ (1 : ℚ) / r.den := div_le_div_of_nonneg_left (by norm_num) hden hdenB
    _ ≤ (r.num.natAbs : ℚ) / r.den :=
      (div_le_div_iff_of_pos_right hden).2 (by exact_mod_cast hp)
    _ = r := he
  have hh : (r.num.natAbs : ℚ) + 1 ≤ r.den := by
    exact_mod_cast (show r.num.natAbs + 1 ≤ r.den by omega)
  have hhi : r ≤ 1 - (1 : ℚ) / (2 : ℚ)^n := by
    have hsub := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 1) hden hdenB
    have h := (div_le_div_iff_of_pos_right hden).2 hh
    rw [add_div, he] at h
    rw [div_self hden.ne'] at h
    linarith
  obtain ⟨m, hm⟩ := hw
  change |x - r + (m : ℚ)| ≤ δ at hm
  have ha := abs_le.mp hm
  have hm0 : m = 0 := by
    by_cases hm1 : m ≥ 1
    · have h : (1 : ℚ) ≤ m := by exact_mod_cast hm1
      linarith only [ha.2, hx0, hhi, hδ0, hδ, h]
    · by_cases hm2 : m ≤ -1
      · have h : (m : ℚ) ≤ -1 := by exact_mod_cast hm2
        linarith only [ha.1, hx1, hlo, hδ0, hδ, h]
      · omega
  have hw' : |x - r| ≤ δ := by simpa [hm0] using hm
  have hy0 : 1 < y := by
    by_contra h
    have hxy : x ≤ δ := (div_le_div_iff_of_pos_right hM).mpr (by exact_mod_cast (not_lt.mp h))
    linarith only [(abs_le.mp hw').1, hxy, hlo, hδ]
  have hy1 : y + 1 < permutationPhaseGridSize n := by
    by_contra h
    have hcast : (M : ℚ) ≤ (y : ℚ) + 1 := by exact_mod_cast (not_lt.mp h)
    have hxy : 1 ≤ x + δ := by
      dsimp only [x, δ]
      rw [← add_div, le_div_iff₀ hM, one_mul]
      exact hcast
    linarith only [(abs_le.mp hw').2, hxy, hhi, hδ]
  exact ⟨hy0, hy1, hr, hr1, hrd, hw'⟩

/-- The two endpoint cells recover phase zero whenever the measured grid
point lies within one mesh step of zero on the circle. -/
private theorem zero_wrapped_grid_window (n y : ℕ) (hn : 0 < n)
    (hyM : y < permutationPhaseGridSize n)
    (hw : ∃ m : ℤ, |(y : ℚ) / permutationPhaseGridSize n + m| ≤
      1 / (permutationPhaseGridSize n : ℚ)) :
    y ≤ 1 ∨ permutationPhaseGridSize n ≤ y + 1 := by
  let M := permutationPhaseGridSize n
  let x : ℚ := (y : ℚ) / M
  let δ : ℚ := 1 / (M : ℚ)
  have hM : (0 : ℚ) < M := by exact_mod_cast permutation_phase_grid_size_pos n
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x < 1 := (div_lt_one hM).mpr (by exact_mod_cast hyM)
  have hB : (1 : ℚ) ≤ (2 : ℚ)^n := one_le_pow₀ (by norm_num)
  have hδ : δ < 1 := by
    have hh : (2 : ℚ) * δ < 1 / (2 : ℚ)^n := by
      simpa only [δ, M, mul_one_div] using permutation_phase_half_gap n hn
    have hl : (1 : ℚ) / (2 : ℚ)^n ≤ 1 := (div_le_one (by positivity)).mpr hB
    linarith only [hh, hl]
  obtain ⟨m, hm⟩ := hw
  change |x + (m : ℚ)| ≤ δ at hm
  have ha := abs_le.mp hm
  have hm0 : m = 0 ∨ m = -1 := by
    by_cases hm1 : m ≥ 1
    · have h : (1 : ℚ) ≤ m := by exact_mod_cast hm1
      linarith only [ha.2, hx0, hδ, h]
    · by_cases hm2 : m ≤ -2
      · have h : (m : ℚ) ≤ -2 := by exact_mod_cast hm2
        linarith only [ha.1, hx1, hδ, h]
      · omega
  rcases hm0 with rfl | rfl
  · left
    have h : x ≤ δ := by simpa using ha.2
    have hy : (y : ℚ) ≤ 1 := (div_le_div_iff_of_pos_right hM).mp h
    exact_mod_cast hy
  · right
    have h : 1 ≤ x + δ := by norm_num at ha; linarith only [ha.1]
    dsimp only [x, δ] at h
    rw [← add_div, le_div_iff₀ hM, one_mul] at h
    exact_mod_cast h

/-- The executable decoder recovers every canonical bounded-denominator
phase from a grid point within one mesh step in the wrapped metric,
including phase zero. -/
theorem permutation_phase_cf_decode_correct (n y : ℕ) (hn : 0 < n)
    (hyM : y < permutationPhaseGridSize n)
    (r : ℚ) (hr : 0 ≤ r) (hr1 : r < 1) (hrd : r.den ≤ 2^n)
    (hw : ∃ m : ℤ, |(y : ℚ) / permutationPhaseGridSize n - r + m| ≤
      1 / (permutationPhaseGridSize n : ℚ)) :
    permutationPhaseCfDecode n y = some r := by
  rcases eq_or_lt_of_le hr with hzero | hpos
  · have hw0 : ∃ m : ℤ, |(y : ℚ) / permutationPhaseGridSize n + m| ≤
        1 / (permutationPhaseGridSize n : ℚ) := by simpa only [← hzero, sub_zero] using hw
    have he := zero_wrapped_grid_window n y hn hyM hw0
    simp only [permutationPhaseCfDecode, he, ite_true, ← hzero]
  · obtain ⟨hy0, hy1, ha⟩ := positive_wrapped_grid_window n y hn hyM r hpos hr1 hrd hw
    exact permutation_phase_cf_positive_correct n y hn hy0 hy1 r ha

/-- Two successive remainder steps reduce the positive second argument
below half its previous value. -/
private theorem two_euclid_remainders_halve (a b : ℕ) (hb : 0 < b)
    (hr : 0 < a % b) : 2 * (b % (a % b)) < b := by
  have hlt := Nat.mod_lt a hb
  have hlt' := Nat.mod_lt b hr
  by_cases h : 2 * (a % b) ≤ b
  · omega
  · have hq : b / (a % b) = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have he := Nat.div_add_mod b (a % b)
    rw [hq] at he
    omega

/-- The actual Euclidean quotient list takes at most two divisions per
input bit bound. -/
private theorem euclid_quotient_length_pow (t a b : ℕ) (hb : b < 2^t) :
    (euclidQuotients a b).length ≤ 2*t := by
  induction t generalizing a b with
  | zero =>
    have h : b = 0 := by simpa using hb
    simp [h, euclidQuotients]
  | succ t ih =>
    by_cases hb0 : b = 0
    · simp [hb0, euclidQuotients]
    have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
    rw [euclidQuotients_eq a b hbpos]
    by_cases hr0 : a % b = 0
    · simp [hr0, euclidQuotients]; omega
    have hr : 0 < a % b := Nat.pos_of_ne_zero hr0
    rw [euclidQuotients_eq b (a % b) hr]
    have hhalf := two_euclid_remainders_halve a b hbpos hr
    have hpow : b % (a % b) < 2^t := by
      rw [pow_succ] at hb
      omega
    have hi := ih (a % b) _ hpow
    simp only [List.length_cons]
    omega

/-- The scan tests at most `4*n+3` continued fraction candidates for the
source measurement grid. The bound counts the actual list computed by
`permutationPhaseCandidates`. -/
theorem permutation_phase_candidate_count (n y : ℕ)
    (hy : y < permutationPhaseGridSize n) :
    (permutationPhaseCandidates n y).length ≤ 4*n+3 := by
  have he := euclid_quotient_length_pow (2*n+1) (permutationPhaseGridSize n) y hy
  simp only [permutationPhaseCandidates, List.length_map, List.length_range]
  omega

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
