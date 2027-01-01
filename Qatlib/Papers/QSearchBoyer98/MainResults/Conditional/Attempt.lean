/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Data
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure and expected cost of an actual verified search attempt
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Conditional

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}



open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.SearchStopping.UnknownCount
open Real (sin cos)
variable {I : Type*} [Fintype I] [DecidableEq I] {A : Finset I} {p : Parameters}

/-- The verifier rejects precisely the unmarked part of the rotation. -/
theorem reject_eq (hn : 0 < Fintype.card I) (hp : Models p A) (j : ℕ) :
    CheckedRejectMass A j = reject p j := by
  obtain ⟨hl,hu⟩ := principal p
  have hs := Real.sin_pos_of_pos_of_lt_pi hl (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo (x := p.angle/2)
    ⟨by linarith [Real.pi_pos],hu⟩
  rw [(search_checked_attempt hn A j).2.2.1,
    search_grover_success hn A _ hp.1 hs.ne' hc.ne',reject]
  have he := Real.cos_two_mul_eq_one_sub ((2*(j:ℝ)+1)*(p.angle/2))
  rw [show 2*((2*(j:ℝ)+1)*(p.angle/2)) = (2*(j:ℝ)+1)*p.angle by ring] at he
  linarith only [he]

theorem failure_eq (hn : 0 < Fintype.card I) (hp : Models p A) (m : ℕ) :
    CheckedFailure A m = mass p m / m := by
  unfold CheckedFailure mass
  simp_rw [reject_eq hn hp]

theorem failure_pos (hn : 0 < Fintype.card I) (hp : Models p A) (i : ℕ) :
    0 < CheckedFailure A (samples I i) := by
  rw [failure_eq hn hp]
  have hm := samples_pos hn i
  exact div_pos (mass_pos p hm) (by positivity)

/-- The normalized moment is the conditional contribution of a trial
on the branch where the verifier returned no address. -/
theorem rejected_charge (hn : 0 < Fintype.card I) (hp : Models p A) (i : ℕ) :
    let m := samples I i
    scale p * (∑ j : Fin m, AttemptMass A m (j,none)*(j.val:ℝ)) =
      CheckedFailure A m * sunk p (actual I p i) := by
  dsimp only
  rw [sunk,actual_size,failure_eq hn hp]
  simp only [AttemptMass,div_mul_eq_mul_div]
  rw [← Finset.sum_div,Fin.sum_univ_eq_sum_range
    (fun j => CheckedRejectMass A j * (j:ℝ)) (samples I i)]
  simp_rw [reject_eq hn hp,mul_comm (reject p _) (_:ℝ)]
  have hm := samples_pos hn i
  have he := mass_pos p hm
  unfold moment
  field_simp

/-- The recurrence uses the unconditioned charge at the beginning of
each reached round and the checked miss probability for the next one. -/
theorem trial (hn : 0 < Fintype.card I) (hp : Models p A) (i : ℕ) :
    fee p (actual I p i) = scale p * MeanQueries I (samples I i) ∧
    miss p (actual I p i) = CheckedFailure A (samples I i) := by
  have hs : 0 < sin (2*(p.angle/2)) := by
    rw [show 2*(p.angle/2) = p.angle by ring]
    exact scale_pos p
  obtain ⟨hf,hg,_⟩ := search_randomized_angle hn A (p.angle/2) hp.1 hs _ (samples_pos hn i)
  have h := search_checked_random_attempt hn A _ (samples_pos hn i)
  rw [fee,miss,rounded,arc,actual_size,h.2.1,h.1,hf,hg,scale,
    show 2*(p.angle/2) = p.angle by ring,
    show 4*(samples I i:ℝ)*(p.angle/2) = 2*((samples I i:ℝ)*p.angle) by ring]
  constructor <;> ring

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
