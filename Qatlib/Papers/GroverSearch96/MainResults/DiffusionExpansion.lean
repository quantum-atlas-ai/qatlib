/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverSearch96.MainResults.Counterexamples
public import Qatlib.Papers.GroverSearch96.MainResults.GainConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The ordinary contribution to the diffusion norm

The second expansion in the proof of Corollary 2.2 of [Grover1996] has an extra
factor of `N - 1` in the coefficient of the distinguished amplitude squared.
The conservation identity itself is valid. A four-address example separates
the expansion from the conclusion.
-/

set_option autoImplicit false

namespace Qatlib.Papers.GroverSearch96.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.SearchStopping.KnownCount

/-- Squaring the ordinary amplitude from Theorem 2 and summing its `N - 1`
copies gives a coefficient of `4(N - 1)/N²` on `k²`. -/
theorem ordinary_mass_expansion (N : ℕ) (hN : 0 < N) (k l : ℝ) :
    ((N : ℝ) - 1) * ordinaryAfter N k l ^ 2 =
      4 * ((N : ℝ) - 1) / N ^ 2 * k ^ 2 +
      ((N : ℝ) - 2) ^ 2 / N ^ 2 * (N - 1) * l ^ 2 +
      4 * ((N : ℝ) - 2) * (N - 1) / N ^ 2 * k * l := by
  unfold ordinaryAfter
  field_simp
  ring

/-- For a normalized marked basis vector, actual four-state diffusion puts `3/4`
of the mass on the other three addresses. The printed expansion gives `9/4`,
while the total after diffusion is still one. -/
theorem ordinary_mass_four_state_witness (w : Reg 2) :
    Normalized (MarkedVector {w} (1 : ℂ) 0) ∧
    ApplyGate (Diffusion (Reg 2)) (MarkedVector {w} (1 : ℂ) 0) =
      MarkedVector {w} (-1 / 2 : ℂ) (1 / 2 : ℂ) ∧
    (4 - 1 : ℝ) * ordinaryAfter 4 1 0 ^ 2 = 3 / 4 ∧
    4 * (4 - 1 : ℝ) ^ 2 / 4 ^ 2 * 1 ^ 2 = 9 / 4 ∧
    twoAmplitudeMass 4 (distinguishedAfter 4 1 0) (ordinaryAfter 4 1 0) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using (normalized_singleton_real_iff 2 w 1 0).mpr (by norm_num [twoAmplitudeMass])
  · have h := theorem2_markedRegister 2 w 1 0
    norm_num [distinguishedAfter, ordinaryAfter] at h ⊢
    exact h
  · norm_num [ordinaryAfter]
  · norm_num
  · exact (corollary2_2_markedRegister 2 1 0).trans (by norm_num [twoAmplitudeMass])

/-- For a negative distinguished input and positive ordinary input, this is the
exact threshold for *both* diffusion outputs to be positive. In particular the
sufficient condition of Corollary 2.1 must be handled with care on small registers. -/
theorem diffusion_positive_iff (N : ℕ) (hN : 2 ≤ N) (k l : ℝ) (hk : k < 0) (hl : 0 < l) :
    0 < distinguishedAfter N k l ∧ 0 < ordinaryAfter N k l ↔
      |k / l| < ((N : ℝ) - 2) / 2 := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  have hd : 0 < distinguishedAfter N k l := by
    unfold distinguishedAfter
    have h : 2 / (N : ℝ) - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hp).mpr hNr)
    have h1 : 0 < (N : ℝ) - 1 := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg_of_nonpos_of_nonpos h hk.le) (by positivity)
  rw [and_iff_right hd, abs_of_neg (div_neg_of_neg_of_pos hk hl), ← neg_div,
    div_lt_div_iff₀ hl (by norm_num), ordinaryAfter]
  field_simp
  constructor <;> intro h <;> linarith

/-- At four addresses the gain assertion of Theorem 3 is still strict, while the
ordinary output stays positive only below the smaller threshold `k = 1/2`. -/
theorem four_state_gain_and_sign (w : Reg 2) (k l : ℝ) (hk0 : 0 < k)
    (hk : k < 1 / Real.sqrt 2) (hl : 0 < l)
    (hnorm : Normalized (MarkedVector {w} (k : ℂ) (l : ℂ))) :
    1 / 4 < distinguishedAfter 4 (-k) l - k ∧
      (0 < ordinaryAfter 4 (-k) l ↔ k < 1 / 2) := by
  have hm := (normalized_singleton_real_iff 2 w k l).mp hnorm
  norm_num [twoAmplitudeMass] at hm
  have hk2 : k ^ 2 < 1 / 2 := by
    apply ((sq_lt_sq₀ hk0.le (by positivity)).mpr hk).trans_eq
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hk' : k < 71 / 100 := by nlinarith
  have hl' : 81 / 200 < l := by nlinarith
  norm_num [distinguishedAfter, ordinaryAfter]
  refine ⟨by linarith, ?_⟩
  constructor <;> intro h <;> nlinarith

/-- The strict quantitative gain bound, separated from the sign assertion,
holds for all registers of at least two qubits. -/
theorem marked_gain_from_two_qubits (n : ℕ) (hn : 2 ≤ n) (w : Reg n)
    (k l : ℝ) (hk0 : 0 < k) (hk : k < 1 / Real.sqrt 2) (hl : 0 < l)
    (hnorm : Normalized (MarkedVector {w} (k : ℂ) (l : ℂ))) :
    1 / (2 * Real.sqrt (2 ^ n : ℝ)) < distinguishedAfter (2 ^ n) (-k) l - k := by
  rcases hn.eq_or_lt with rfl | h
  · simpa only [show (2 : ℕ) ^ 2 = 4 by decide, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * 2 = 4 by norm_num] using (four_state_gain_and_sign w k l hk0 hk hl hnorm).1
  · exact (theorem3_markedRegister n h w k l hk0 hk hl hnorm).1

end Qatlib.Papers.GroverSearch96.MainResults
