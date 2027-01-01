/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.DenseInstance

@[expose] public section

/-!
# The signs of amplified branches

The angle law in [HoyerMoscaDeWolf2003, pp. 4–6] fixes the phase
of the flag-zero vector. A nonnegative coefficient requires changing
that vector if the cosine becomes negative. A bound on the norm of
the false-positive branch requires the absolute gain.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Finset

variable {X I W : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {V : Verifier X I W} {x : X} {f : I → Bool}

open BoundedErrorSearchAmplification

/-- The false-positive norm is bounded using the absolute value of the
gain. This version holds on the entire interval of flag probabilities,
including endpoints and the region after overshoot. -/
theorem false_norm_step (h : V.Reliable x f) (i₀ : I) (k : ℕ) :
    Real.sqrt (bad V x f i₀ (k+1)) ≤
      |3 - 4 * (round V i₀ k).prob x Prod.snd| * Real.sqrt (bad V x f i₀ k) *
        Real.sqrt (tolerance (k+6)) := by
  let P := round V i₀ k
  have hu := (P.advance_bounds x (fun i => !(f i)) k (l := 0) (u := tolerance (k+6))
    (fun i hi => ⟨mass_nonneg _ _, h.accept_false (by simpa using hi : f i = false) _⟩)).2
  have hn : 0 ≤ P.flagged x (fun i => !(f i)) := by
    unfold Experiment.flagged
    apply Experiment.nonneg
  have hs := Real.sqrt_le_sqrt hu
  rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) hn), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs] at hs
  rw [bad, round]
  exact hs

namespace Dense

/-- The first-round angle of the reliable five-address instance. -/
def angle : ℝ := Real.arcsin (Real.sqrt ((firstRound checker 0).prob () Prod.snd))

/-- This is an admissible angle in the paper's stated range. -/
theorem angle_range : 0 ≤ angle ∧ angle ≤ Real.pi / 2 :=
  ⟨Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _), Real.arcsin_le_pi_div_two _⟩

/-- The squared sine gives the actual first-round flag probability. -/
theorem angle_weight : Real.sin angle ^ 2 = (firstRound checker 0).prob () Prod.snd := by
  have hp := (firstRound checker 0).nonneg () Prod.snd
  have hu := (firstRound checker 0).le_one () Prod.snd
  rw [angle, Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((firstRound checker 0).prob () Prod.snd)])
    (Real.sqrt_le_one.mpr hu), Real.sq_sqrt hp]

/-- Replacing the signed cosine by the principal square root while keeping
the same flag-zero vector would change the sign of this coefficient. -/
theorem zero_branch_sign :
    Real.cos (3 * angle) < 0 ∧
      Real.cos (3 * angle) ≠ Real.sqrt (1 - Real.sin (3 * angle) ^ 2) := by
  have hc : 0 < Real.cos angle := by
    rw [angle, Real.cos_arcsin, flag_probability, Real.sq_sqrt (by norm_num)]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hs : Real.cos angle ^ 2 = 9 / 50 := by
    linarith [Real.sin_sq_add_cos_sq angle, angle_weight, flag_probability]
  have hn : Real.cos (3 * angle) < 0 := by
    rw [Real.cos_three_mul, pow_succ _ 2, hs]
    linarith
  exact ⟨hn, (lt_of_lt_of_le hn (Real.sqrt_nonneg _)).ne⟩

/-- In this admissible input the signed gain is negative. -/
theorem signed_gain : ampGain angle = -7 / 25 := by
  have hs : Real.sin angle ≠ 0 := by
    intro he
    have hm := angle_weight
    rw [he, flag_probability] at hm
    norm_num at hm
  rw [ampGain_eq _ hs, angle_weight, flag_probability]
  norm_num

/-- The signed expression in the unrestricted false-positive inequality
is strictly below the next nonnegative norm on this reliable instance. -/
theorem false_norm_sign :
    Real.sqrt (bad checker () labels 0 0) * ampGain angle * Real.sqrt (tolerance 6) <
      Real.sqrt (bad checker () labels 0 1) := by
  rw [false_mass, signed_gain, tolerance]
  exact lt_of_lt_of_le
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by norm_num))
      (by positivity)) (Real.sqrt_nonneg _)

end Dense

end Qatlib.Papers.BndErrSearch03.MainResults.Search
