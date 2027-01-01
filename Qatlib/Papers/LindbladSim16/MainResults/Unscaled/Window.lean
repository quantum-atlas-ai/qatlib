/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Unscaled.Precision

@[expose] public section

/-!
# Uniform small-error and large-ratio quantifiers
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Unscaled

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound


variable {n g : ℕ} {A : Type} [Fintype A] [DecidableEq A]

open Filter

/-- The accuracy tends to zero uniformly over the physical time
window, while the logarithm of t/ε exceeds every fixed threshold. -/
theorem window {η : ℝ} (hη : 0 < η) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 1 ≤ t → t ≤ n+2 →
      0 < tolerance n t ∧ tolerance n t < η ∧ B < Real.log (t/tolerance n t) := by
  filter_upwards [eventually_ge_atTop 1,polynomial (3/η) 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (2*B))]
    with n hn hp hb
  intro t ht hu
  have ht' := zero_lt_one.trans_le ht
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨tolerance_pos n ht',?_,?_⟩
  · rw [pow_one,div_mul_eq_mul_div,div_lt_iff₀ hη] at hp
    rw [tolerance,accuracy,←mul_div_assoc,div_lt_iff₀ (by positivity),pow_succ]
    linarith only [hu,hn',hp,show 0 ≤ η*2^n by positivity]
  · rw [logarithm n ht']
    change 2*B ≤ (n:ℝ) at hb
    have ha := mul_lt_mul_of_pos_left Real.log_two_gt_d9
      (show (0:ℝ) < n+8 by positivity)
    linarith only [ha,hb,hn']

end Qatlib.Papers.LindbladSim16.MainResults.Unscaled
