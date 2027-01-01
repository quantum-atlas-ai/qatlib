/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Joint.Law
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Account for both the sign variation and the final measurement in (55)–(57)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Joint

variable {n : ℕ}

open Real (pi)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Incidence

variable (T : Finset (Triple n)) (γ : ℝ)

/-- The second moment about any reference splits into variance and
the squared displacement of the mean. -/
theorem about {X : Type} [Fintype X] (P : FinDist X) (f : X → ℝ) (t : ℝ) :
    P.expect (fun x => (f x - t)^2) =
      P.variance f + (P.expect f - t)^2 := by
  let μ := P.expect f
  have he (x : X) :
      P.prob x * (f x - t)^2 =
        P.prob x * (f x - μ)^2 + (P.prob x * (f x - μ)) * (2*(μ-t)) +
          P.prob x * (μ-t)^2 := by ring
  rw [FinDist.expect]
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.sum_mul,P.sum_one,P.sum_sub_mean,zero_mul,add_zero,one_mul]
  rfl

/-- The variance in equation (56) is one summand of the total variance.
Even a fixed signed instance can produce different measured scores. -/
theorem total_variance :
    (law T γ).variance (score T) =
      (∑ ε : T → Bool, assignWeight T *
        (Physical.draw (Physical.clauses (ofAssign T ε)) (pi/4) (-γ)).variance
          (Physical.clauses (ofAssign T ε)).cost) + varExp T (-γ) (pi/4) := by
  rw [FinDist.variance,condition,mean,varExp,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ε _ => ?_
  have hs : (fun x => score T (ε,x)) = (Physical.clauses (ofAssign T ε)).cost :=
    funext fun x => (Physical.cost _ x).symm
  have he := about (Physical.draw (Physical.clauses (ofAssign T ε)) (pi/4) (-γ))
    (fun x => score T (ε,x)) (T.card / (2:ℝ) + meanExp T (-γ) (pi/4))
  rw [conditional_mean,add_sub_add_left_eq_sub] at he
  rw [he,hs,mul_add]

/-- Explicit coefficient for the variance per equation in a joint shot. -/
def spread (D : ℕ) : ℝ :=
  (((3*(D+1))^3 : ℕ) : ℝ) + (6*(D:ℝ)+3)*(D+1)/4

/-- For fixed D the combined variance is linear in the number of equations. -/
theorem variance {D : ℕ} (hb : bounded T D) :
    (law T γ).variance (score T) ≤ T.card * spread D := by
  rw [total_variance]
  have h : (∑ ε : T → Bool, assignWeight T *
        (Physical.draw (Physical.clauses (ofAssign T ε)) (pi/4) (-γ)).variance
          (Physical.clauses (ofAssign T ε)).cost) ≤
      T.card * (((3*(D+1))^3 : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _ε : T → Bool, assignWeight T *
          (T.card * (((3*(D+1))^3 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun ε _ => mul_le_mul_of_nonneg_left ?_
          (by unfold assignWeight; positivity)
        simpa only [ofAssign_numEquations] using
          Physical.shot_variance _ ((Signs.bounded_assign ε _).mpr hb) (pi/4) (-γ)
      _ = _ := by rw [← Finset.sum_mul,assignWeight_sum,one_mul]
  refine (add_le_add h (Signs.variance hb γ)).trans_eq ?_
  unfold spread
  ring

end Qatlib.Papers.QAOABddOcc14.MainResults.Joint
