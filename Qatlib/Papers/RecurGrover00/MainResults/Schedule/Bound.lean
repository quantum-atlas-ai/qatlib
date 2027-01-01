/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Schedule.Time

@[expose] public section

/-!
# A quantitative discrete implementation of Eq. (4.18)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Schedule

open Word Modes Profile
open Real (pi sqrt sin cos)
variable {d : ℝ}

/-- The measured value is optimal if and only if its phase is a cosine
minimum, unless the entire profile is constant. -/
theorem peak_iff (A D φ d t : ℝ) :
    A-D*cos (2*(d*t+φ)) = A+D ↔ D = 0 ∨ cos (2*(d*t+φ)) = -1 := by
  have hh : A-D*cos (2*(d*t+φ)) - (A+D) = -(D*(cos (2*(d*t+φ))+1)) := by ring
  rw [← sub_eq_zero,hh,neg_eq_zero,mul_eq_zero,add_eq_zero_iff_eq_neg]

/-- The source maximization is valid on the continuous interpolation. -/
theorem real_peak (hd : 0 < d) (A D φ : ℝ) (hD : 0 ≤ D) :
    (∀ t : ℝ, A-D*cos (2*(d*t+φ)) ≤ A+D) ∧
    A-D*cos (2*(d*time d φ+φ)) = A+D := by
  obtain ⟨hp,he⟩ := optimal_iteration_maximizes A D (principal φ) d (time d φ)
    hD (peak_time hd φ).2.2
  simp only [equivalent] at hp he
  exact ⟨hp,he⟩

/-- At the nearest integer the cosine loss is bounded uniformly in the
unknown input means. This includes shifts of the peak by a period. -/
theorem nearest (hd : 0 < d) (hu : d ≤ pi) (A D φ : ℝ) (hD : 0 ≤ D) :
    A+D-D*(1-cos d) ≤ A-D*cos (2*(d*steps d φ+φ)) := by
  let e := (steps d φ:ℝ)-time d φ
  have he : |2*(d*e)| ≤ d := by
    rw [abs_mul,abs_mul,abs_of_pos hd,abs_of_pos (by norm_num : 0 < (2:ℝ))]
    linarith only [mul_le_mul_of_nonneg_left (rounding hd φ).1 hd.le]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hu he
  rw [Real.cos_abs] at hc
  rw [← equivalent d φ,show 2*(d*(steps d φ:ℝ)+principal φ) = 2*(d*e)+pi by
    unfold e; linarith only [(peak_time hd φ).2.2],Real.cos_add_pi]
  linarith only [mul_le_mul_of_nonneg_left hc hD]

/-- Rational descriptions of the target admit the preceding library's
explicit loss estimate with a verified physical premise. -/
theorem rational {M L : Type} [Fintype M] [Fintype L] [DecidableEq M] [DecidableEq L]
    (β γ : ℝ) (η a : Qatlib.Foundations.PureStateMath.QState (StateIndex M L))
    (A D φ ε : ℝ) (q : ℚ) (hd : 0 < d) (hD : 0 ≤ D) (hq : 0 ≤ q)
    (he : |(q:ℝ)-time d φ| ≤ ε)
    (h : ∀ n : ℕ, generalizedSuccess β γ η a n = A-D*cos (2*(d*n+φ))) :
    A+D - 2*D*d^2*(1/2+ε)^2 ≤ generalizedSuccess β γ η a (roundedReadout q) := by
  rw [readout,success,Component.marked,(Component.weights _).1]
  apply rounded_peak_readout β γ η a A D (principal φ) d (time d φ) ε q _ hD
    (peak_time hd φ).2.2 hq he
  intro n
  rw [equivalent,← h,readout,success,Component.marked,(Component.weights _).1]
  rfl

end Qatlib.Papers.RecurGrover00.MainResults.Schedule
