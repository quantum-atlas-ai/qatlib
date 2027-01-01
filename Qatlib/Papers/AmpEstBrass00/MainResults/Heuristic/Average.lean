/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Heuristic.Trials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Averaging over the entire input distribution
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Heuristic

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.WalkSearch.QuantumAccess
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open BHMTQSearch HeuristicQSearchReceipt ActualRestartExpectation
open scoped ENNReal Topology
open Filter

variable {Y : Type} [Fintype Y] [DecidableEq Y] {n : ℕ}


theorem classical_identity (hn : 0 < n) (D : PMF (Y → Bool)) (G : (Y → Bool) → Fin n → Y)
    (h : classicalTime hn D G ≠ ⊤) :
    (classicalTime hn D G).toReal = ∑ F : Y → Bool, (D F).toReal * ratio F G := by
  have hf (F : Y → Bool) (_ : F ∈ univ) : D F * trials hn F G ≠ ⊤ := by
    apply ne_top_of_le_ne_top h
    exact single_le_sum (f:=fun i => D i * trials hn i G) (fun _ _ => zero_le) (mem_univ F)
  rw [classicalTime,ENNReal.toReal_sum hf]
  refine sum_congr rfl fun F _ => ?_
  rw [ENNReal.toReal_mul]
  by_cases hs : F ∈ D.support
  · rw [hit_trials hn F G (finite_support_hits hn D G h F hs),ENNReal.toReal_ofReal]
    unfold ratio
    positivity
  · rw [PMF.mem_support_iff] at hs
    simp [not_not.mp hs]

omit [Fintype Y] [DecidableEq Y] in
theorem ratio_nonneg (F : Y → Bool) (G : (Y → Bool) → Fin n → Y) :
    0 ≤ ratio F G := by unfold ratio; positivity

theorem average_root (hn : 0 < n) (D : PMF (Y → Bool)) (G : (Y → Bool) → Fin n → Y)
    (h : classicalTime hn D G ≠ ⊤) :
    (∑ F : Y → Bool, (D F).toReal * sqrt (ratio F G)) ≤
      sqrt (classicalTime hn D G).toReal := by
  have hs : ∑ F, (D F).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun F _ => D.apply_ne_top F),
      (hasSum_fintype D).unique (PMF.hasSum_coe_one D), ENNReal.toReal_one]
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (Y → Bool))
    (r := fun F => (D F).toReal * sqrt (ratio F G))
    (f := fun F => (D F).toReal) (g := fun F => (D F).toReal * ratio F G)
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun F _ => mul_nonneg ENNReal.toReal_nonneg (ratio_nonneg F G))
    (fun F _ => le_of_eq (by rw [mul_pow,Real.sq_sqrt (ratio_nonneg F G)]; ring))
  rw [hs,one_mul,← classical_identity hn D G h] at hc
  exact le_of_sq_le_sq (hc.trans_eq (Real.sq_sqrt ENNReal.toReal_nonneg).symm)
    (Real.sqrt_nonneg _)

/-- An instance-wise access bound implies a distributional bound in terms
of the mean number of *actual* classical trials. -/
theorem average_cost (hn : 0 < n) (D : PMF (Y → Bool)) (G : (Y → Bool) → Fin n → Y)
    (h : classicalTime hn D G ≠ ⊤) (q : (Y → Bool) → ℝ≥0∞)
    {C : ℝ} (hc : 0 ≤ C)
    (hq : ∀ F, 0 < (goodSeeds F G).card → q F ≤ ENNReal.ofReal (C * sqrt (ratio F G))) :
    (∑ F, D F * q F) ≤ ENNReal.ofReal (C * sqrt (classicalTime hn D G).toReal) := by
  have hb (F : Y → Bool) :
      D F * q F ≤ ENNReal.ofReal (C * ((D F).toReal * sqrt (ratio F G))) := by
    by_cases hf : F ∈ D.support
    · apply le_trans (mul_le_mul' le_rfl (hq F (finite_support_hits hn D G h F hf)))
      rw [mul_left_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (D.apply_ne_top F)]
    · rw [PMF.mem_support_iff] at hf
      simp [not_not.mp hf]
  apply le_trans (sum_le_sum (fun i _ => hb i))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),← mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (average_root hn D G h) hc)

end Qatlib.Papers.AmpEstBrass00.MainResults.Heuristic
