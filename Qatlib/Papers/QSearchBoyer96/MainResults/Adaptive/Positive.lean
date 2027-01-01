/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Phase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lower neighbours of a nonintegral frequency have positive Born mass
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout


/-- A lower neighbour at strictly less than a bin is in the lifted event. -/
theorem neighbour {x : ℝ} {z : Fin P} (hP : 0 < P)
    (hl : z.val < (P:ℝ)*x) (hu : (P:ℝ)*x < z.val + 1) :
    z ∈ close P x := by
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(z.val:ℤ),?_,?_⟩
  · rw [Int.cast_natCast,abs_lt]
    constructor <;> field_simp <;> linarith
  · rw [Int.cast_natCast,aeEstimate,← mul_div_assoc]

/-- A lower neighbour of a strictly off-grid phase has positive mass.
Only the positive peak is needed for this lower bound. -/
theorem positive (hN : 0 < N) (S : Finset (Fin N)) (hP : 2 ≤ P)
    (hz : 0 < S.card) (he : S.card < N) (z : Fin P)
    (hl : z.val < (P:ℝ)*phase N S.card)
    (hu : (P:ℝ)*phase N S.card < z.val + 1) :
    0 < (law hN S hP).prob z := by
  let x := phase N S.card
  let δ := (P:ℝ)*x - z.val
  have ha : 0 < δ := sub_pos.mpr hl
  have hb : δ < 1 := sub_lt_iff_lt_add'.mpr hu
  have hp : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hs : 0 < Real.sin (pi * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (mul_lt_of_lt_one_right Real.pi_pos hb)
  have hi := qpeKernel_neighbour_lower P x z (by omega) z.val 0 δ δ
    (by rw [Int.cast_natCast];unfold δ;ring)
    (by rw [Int.cast_zero,zero_add];unfold δ;field_simp) ha.ne'
  have hj : 0 < ‖qpeKernel P x z‖^2 := lt_of_lt_of_le (by positivity) hi
  rw [mixture hN S hP hz he]
  exact div_pos (add_pos_of_pos_of_nonneg hj (sq_nonneg _)) (by norm_num)

end Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive
