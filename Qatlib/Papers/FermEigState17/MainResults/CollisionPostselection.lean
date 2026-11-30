/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FermEigState17.MainResults.RestartRejection.SourceRestartRejection
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Collision postselection for fermionic antisymmetrization

Section II and Appendix B of arXiv:1711.10460v2 postselect the uniform seed on collision-free
tuples. We compute the Born mass, prove the Eq. (B5) birthday bound and the
strict two-attempt expectation, and connect the predicate to adjacent checks
on sorted tuples.
-/

set_option autoImplicit false

open scoped BigOperators
open Qatlib.Papers.FermEigState17.MainResults.RestartRejection (expectedTrials)

noncomputable section

namespace Qatlib.Papers.FermEigState17.MainResults.CollisionPostselection

/-- Common amplitude of each basis string in a uniform seed. -/
def uniformAmplitude (alphabet particles : ℕ) : ℂ :=
  ((Real.sqrt ((alphabet : ℝ) ^ particles))⁻¹ : ℝ)

private theorem uniform_born_weight (alphabet particles : ℕ) :
    ‖uniformAmplitude alphabet particles‖ ^ 2 = ((alphabet : ℝ) ^ particles)⁻¹ := by
  rw [uniformAmplitude, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg,
    inv_pow, Real.sq_sqrt (by positivity)]
  exact inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- The seed is normalized over all physical basis strings. -/
theorem seed_normalized (alphabet particles : ℕ) (ha : 0 < alphabet) :
    ∑ _ : Fin particles → Fin alphabet, ‖uniformAmplitude alphabet particles‖ ^ 2 = 1 := by
  have h : (alphabet : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  simp [uniform_born_weight, h]

/-- The Born mass of the collision-free projector, indexed by the injective basis strings. -/
def acceptance (alphabet particles : ℕ) : ℝ :=
  ∑ _ : Fin particles ↪ Fin alphabet, ‖uniformAmplitude alphabet particles‖ ^ 2

/-- Exactly a falling factorial of the basis strings survive the collision measurement. -/
theorem acceptance_eq (alphabet particles : ℕ) :
    acceptance alphabet particles = (alphabet.descFactorial particles : ℝ) / (alphabet : ℝ) ^ particles := by
  simp [acceptance, uniform_born_weight, Fintype.card_embedding_eq, div_eq_mul_inv]

/-- The quantity in Eq. (B4) is the squared norm of the accepted component. -/
theorem acceptance_eq_choose (m k : ℕ) :
    acceptance m k = (k.factorial : ℝ) * (m.choose k : ℝ) / (m : ℝ) ^ k := by
  rw [acceptance_eq, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

/-- Postselection cannot increase the total Born mass. -/
theorem acceptance_le_one (m k : ℕ) (hm : 0 < m) : acceptance m k ≤ 1 := by
  rw [acceptance_eq, div_le_iff₀ (by positivity), one_mul, ← Nat.cast_pow]
  exact_mod_cast Nat.descFactorial_le_pow m k

/-- Eq. (B5), written as a lower bound on the surviving Born mass. -/
theorem acceptance_lower_bound (m k : ℕ) (hm : 0 < m) (hk : k ≤ m) :
    1 - (k : ℝ) * ((k : ℝ) - 1) / (2 * (m : ℝ)) ≤ acceptance m k := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  induction k with
  | zero => simp [acceptance_eq]
  | succ k ih =>
    have hkm : k ≤ m := by omega
    have hrec : acceptance m (k + 1) = (1 - (k : ℝ) / (m : ℝ)) * acceptance m k := by
      rw [acceptance_eq, acceptance_eq, Nat.descFactorial_succ, Nat.cast_mul,
        Nat.cast_sub hkm, pow_succ]
      field_simp
    have hu := acceptance_le_one m k hm
    have hnon : (0 : ℝ) ≤ (k : ℝ) / (m : ℝ) := by positivity
    calc
      _ = (1 - (k : ℝ) * ((k : ℝ) - 1) / (2 * (m : ℝ))) - (k : ℝ) / (m : ℝ) := by
        push_cast
        field_simp; ring
      _ ≤ acceptance m k - (k : ℝ) / (m : ℝ) := sub_le_sub_right (ih hkm) _
      _ ≤ acceptance m (k + 1) := by
        rw [hrec]
        have := mul_le_of_le_one_right hnon hu
        linarith

/-- A positive alphabet of size at least the square of the particle count gives success strictly
greater than one half, including the zero- and one-particle cases. -/
theorem half_lt_acceptance (m k : ℕ) (hm : 0 < m) (hsize : k ^ 2 ≤ m) :
    1 / 2 < acceptance m k := by
  have hk : k ≤ m := (by nlinarith : k ≤ k ^ 2).trans hsize
  apply lt_of_lt_of_le _ (acceptance_lower_bound m k hm hk)
  have hlt : (k : ℝ) * ((k : ℝ) - 1) < m := by
    have hsizeR : (k : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hsize
    by_cases hz : k = 0
    · subst k
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      simpa using hmR
    · have hpos : 0 < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hz)
      nlinarith
  have hm2 : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hb : (k : ℝ) * ((k : ℝ) - 1) / (2 * (m : ℝ)) < 1 / 2 := by
    apply (div_lt_iff₀ hm2).2
    linarith
  linarith

/-- Independent collision-check retries have expected count strictly below two. -/
theorem expected_attempts_lt_two (m k : ℕ) (hm : 0 < m) (hsize : k ^ 2 ≤ m) :
    expectedTrials (acceptance m k) < 2 := by
  have hl := half_lt_acceptance m k hm hsize
  have hu := acceptance_le_one m k hm
  have hp : 0 < acceptance m k := by linarith
  have he : expectedTrials (acceptance m k) = (acceptance m k)⁻¹ := by
    rcases lt_or_eq_of_le hu with h | h
    · exact Qatlib.Papers.FermEigState17.MainResults.RestartRejection.expectedTrials_eq_inv _ hp h
    · rw [h, expectedTrials, sub_self,
        tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) < 1)]
      norm_num
  rw [he, inv_eq_one_div, div_lt_iff₀ hp]
  linarith

/-- A sorted seed is collision-free exactly when no adjacent values agree. -/
theorem sorted_adjacent_iff {m k : ℕ} (a : Fin k → Fin m) (hs : Monotone a) :
    (∀ i j : Fin k, i.val + 1 = j.val → a i ≠ a j) ↔ Function.Injective a := by
  constructor
  · intro hn i j heq
    have hnlt (i j : Fin k) (hlt : i < j) (he : a i = a j) : False := by
      have hnext : i.val + 1 ≤ j.val := by exact hlt
      let next : Fin k := ⟨i.val + 1, hnext.trans_lt j.isLt⟩
      have h₁ : i ≤ next := Nat.le_succ i.val
      have h₂ : next ≤ j := hnext
      exact hn i next rfl (le_antisymm (hs h₁) ((hs h₂).trans_eq he.symm))
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hnlt i j h heq
    · exact hnlt j i h heq.symm
  · intro hi i j hj h
    have heq := congrArg Fin.val (hi h)
    omega

end Qatlib.Papers.FermEigState17.MainResults.CollisionPostselection
