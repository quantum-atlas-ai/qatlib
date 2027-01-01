/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.Interleave
public import Qatlib.Papers.BndErrSearch03.MainResults.FirstRound

@[expose] public section

/-!
# True and false positive weights of the recursive circuits

The weights here come from the full Born readout of Aₖ in
[HoyerMoscaDeWolf2003, pp. 5–6]. A zero-based index counts the
improvements after the initial uniform query. The initial lower
bound is an inequality and may vary among solutions.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Finset

variable {X I W : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {V : Verifier X I W} {x : X} {f : I → Bool}

/-- After k improvements this is A at round k+1 in the paper. -/
def round (V : Verifier X I W) (i₀ : I) : ℕ → Experiment V (I × Bool)
  | 0 => firstRound V i₀
  | k+1 => (round V i₀ k).advance k

/-- Squared mass of a marked index and a positive flag after k improvements. -/
def good (V : Verifier X I W) (x : X) (f : I → Bool) (i₀ : I) (k : ℕ) : ℝ :=
  (round V i₀ k).flagged x f

/-- Squared mass of a false positive, including all checker workspace. -/
def bad (V : Verifier X I W) (x : X) (f : I → Bool) (i₀ : I) (k : ℕ) : ℝ :=
  (round V i₀ k).flagged x (fun i => !(f i))

variable (h : V.Reliable x f) (i₀ : I)

include h

/-- The true initial mass lies between nine tenths and all of the
marked fraction. The false initial mass is at most one tenth. -/
theorem initial_bounds :
    9 / 10 * fraction f ≤ good V x f i₀ 0 ∧ good V x f i₀ 0 ≤ fraction f ∧
      bad V x f i₀ 0 ≤ 1 / 10 := by
  have : Nonempty I := ⟨i₀⟩
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [good, bad, round, Experiment.flagged, first_joint, fraction, count_eq]
  rw [first_joint V i₀ x (fun i => !(f i)), ← mul_div_assoc, mul_sum]
  refine ⟨div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) hn.le,
    div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) hn.le,
    (div_le_iff₀ hn).mpr ?_⟩
  · by_cases hj : f j
    · simpa [hj] using h.true_yes hj
    simp [hj]
  · by_cases hj : f j
    · simpa [hj, Verifier.yes] using mass_le_one (V.column_norm x j) V.answer
    simp [hj]
  calc
    _ ≤ ∑ _ : I, (1 / 10 : ℝ) := by
      refine sum_le_sum fun j _ => ?_
      cases hj : f j
      · simpa using h.false_yes hj
      norm_num
    _ = _ := by simp [mul_comm]

/-- Each improvement multiplies the marked weight by at most nine.
The false-positive weight contracts by a factor at most 9/64. -/
theorem upper_step (k : ℕ) :
    good V x f i₀ (k+1) ≤ 9 * good V x f i₀ k ∧
    bad V x f i₀ (k+1) ≤ 9 / 64 * bad V x f i₀ k := by
  let P := round V i₀ k
  have hb : ∀ i, 0 ≤ V.accept x i (k+6) ∧ V.accept x i (k+6) ≤ 1 :=
    fun i => ⟨mass_nonneg _ _, mass_le_one (V.record_norm x i _) _⟩
  have he : tolerance (k+6) ≤ 1 / 64 := by
    rw [tolerance, pow_add]
    nlinarith [show (1/2 : ℝ) ^ k ≤ 1 from (tolerance_bounds k).2]
  constructor
  · have hu := (P.advance_bounds x f k (fun i _ => hb i)).2
    rw [mul_one] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (P.gain_le x) (P.nonneg _ _))
  have hf (i : I) (hi : (!f i) = true) :
      0 ≤ V.accept x i (k+6) ∧ V.accept x i (k+6) ≤ 1 / 64 :=
    ⟨(hb i).1, (h.accept_false (by simpa using hi : f i = false) _).trans he⟩
  have hu := (P.advance_bounds x (fun i => !(f i)) k hf).2
  refine hu.trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [P.gain_le x]) (P.nonneg _ _)

/-- Geometric envelopes at every round for both positive masses.
These remain true even beyond the useful stopping round. -/
theorem upper_bounds (k : ℕ) :
    good V x f i₀ k ≤ 9 ^ k * fraction f ∧
    bad V x f i₀ k ≤ 1 / 10 * (9 / 64) ^ k := by
  induction k with
  | zero => simpa using (initial_bounds h i₀).2
  | succ k ih =>
    have hu := upper_step h i₀ k
    constructor
    · refine hu.1.trans ((mul_le_mul_of_nonneg_left ih.1 (by norm_num : (0:ℝ) ≤ 9)).trans_eq ?_)
      rw [pow_succ']
      ring
    refine hu.2.trans ((mul_le_mul_of_nonneg_left ih.2 (by norm_num : (0:ℝ) ≤ 9/64)).trans_eq ?_)
    rw [pow_succ]
    ring

/-- Lower recurrence for the true marked weight derived from the conditional
majority guarantee and the exact signed amplitude gain. -/
theorem lower_step (k : ℕ) :
    (3 - 4 * (good V x f i₀ k + bad V x f i₀ k)) ^ 2 *
      good V x f i₀ k * (1 - tolerance (k + 6)) ≤ good V x f i₀ (k+1) := by
  let P := round V i₀ k
  have ha (i : I) (hi : f i) :
      1 - tolerance (k+6) ≤ V.accept x i (k+6) ∧ V.accept x i (k+6) ≤ 1 :=
    ⟨h.accept_true hi _, mass_le_one (V.record_norm x i _) _⟩
  unfold good bad
  rw [Experiment.split_flag]
  exact (P.advance_bounds x f k ha).1

end Qatlib.Papers.BndErrSearch03.MainResults.Search
