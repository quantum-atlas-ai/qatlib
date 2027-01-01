/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.ComplementMean
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Rough
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Boosting the optional exact-count proposal without a half-density assumption
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Appendix

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open AmplitudeReadoutRefined
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open BHMTTh17

variable {N M k : ℕ}

/-- One pair of preliminary measurements from Exact_Count. -/
def roughLaw (hN : 0 < N) (S : Finset (Fin N)) : FinDist (Rough N) :=
  pairLaw hN S (rough_grid hN).1

theorem rough_success (hN : 0 < N) (S : Finset (Fin N)) :
    5/6 ≤ chance (roughLaw hN S)
      (fun z => exactCountRough N S.card ≤ (rough N z:ℝ)) := by
  have h := window hN S (rough_grid hN).1 (k:=7) (by decide)
  norm_num at h
  have ha := both_lower _ _ (by norm_num) (by norm_num) h h
  refine (le_trans (by norm_num : (5:ℝ)/6 ≤ (11/12)*(11/12)) ha).trans (subevent _ ?_)
  intro z hz
  exact rough_adequate hN (by positivity) (within S) z hz.1 hz.2

theorem rough_mean (hN : 0 < N) (S : Finset (Fin N)) :
    (roughLaw hN S).expect (fun z => (rough N z:ℝ)) ≤
      1000 * exactCountRough N S.card := by
  let ok := fun x y : Fin (exactCountM₀ N) => rough_valid N (x,y)
  have hh := (bhmt_theorem17_exact_count N hN S (rough_grid hN).1 ok).2
  apply le_trans _ hh
  unfold roughLaw pairLaw FinDist.expect exactCountCostMass
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [FinDist.independentPair_prob]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ((counting hN S _).nonneg x)
    ((counting hN S _).nonneg y))
  exact Nat.cast_le.mpr (Nat.le_add_left _ _)

/-- Two independent proposals. Taking their maximum guards against an
underestimate in one pair. The branch uses four rough Count calls. -/
abbrev Rescue (N : ℕ) := Rough N × Rough N

/-- Joint law of the four pilot labels, used only when the fallback is requested. -/
def rescueLaw (hN : 0 < N) (S : Finset (Fin N)) : FinDist (Rescue N) :=
  (roughLaw hN S).independentPair (roughLaw hN S)

/-- Integer used for M₂ in step 4, if that step is reached. -/
def rescue (N : ℕ) (z : Rescue N) : ℕ := max (rough N z.1) (rough N z.2)

theorem rescue_valid (N : ℕ) (z : Rescue N) : 2 ≤ rescue N z :=
  (rough_valid N z.1).trans (le_max_left _ _)

theorem rescue_success (hN : 0 < N) (S : Finset (Fin N)) :
    19/20 ≤ chance (rescueLaw hN S)
      (fun z => exactCountRough N S.card ≤ (rescue N z:ℝ)) := by
  let E := fun z : Rough N => exactCountRough N S.card ≤ (rough N z:ℝ)
  have h₁ : 5/6 ≤ chance (roughLaw hN S) E := rough_success hN S
  have h₂ : chance (roughLaw hN S) E ≤ 1 := by
    rw [← sub_nonneg, ← exclude]
    exact positive_chance _ _
  have he := one_of_two (roughLaw hN S) E
  have h : (19:ℝ)/20 ≤ 1 - (1 - chance (roughLaw hN S) E)^2 := by
    nlinarith only [h₁,h₂]
  apply le_trans (h.trans_eq he.symm)
  apply subevent
  intro z hz
  rw [rescue, Nat.cast_max, le_max_iff]
  exact hz

theorem rescue_mean (hN : 0 < N) (S : Finset (Fin N)) :
    (rescueLaw hN S).expect (fun z => (rescue N z:ℝ)) ≤
      2000 * exactCountRough N S.card := by
  let f := fun x : Rough N => (rough N x:ℝ)
  have h : (rescueLaw hN S).expect (fun z => (rescue N z:ℝ)) ≤
      (rescueLaw hN S).expect (fun z => f z.1 + f z.2) := by
    apply average_bound
    intro z
    simp only [rescue, f, Nat.cast_max]
    exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
  unfold rescueLaw at h
  rw [combine, left_average, right_average] at h
  dsimp only [f] at h
  exact h.trans (by linarith only [rough_mean hN S])

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
