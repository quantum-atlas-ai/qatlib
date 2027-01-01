/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.ActualRestartExpectation
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.HeuristicQSearchReceipt
public import Qatlib.Papers.AmpEstBrass00.OffGridQPE.SourceSearchCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Expected time of the uniform classical heuristic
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


/-- One fresh seed. Its size need not agree with the cardinality of the input space. -/
def uniformSeed (hn : 0 < n) : PMF (Fin n) :=
  PMF.ofFintype (fun _ => (1:ℝ≥0∞) / n) (by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact ENNReal.div_self (by exact_mod_cast hn.ne') (by simp))

/-- One trial evaluates the chosen heuristic and checks the actual predicate. -/
def classicalTrial (hn : 0 < n) (F : Y → Bool) (G : (Y → Bool) → Fin n → Y) :=
  (uniformSeed hn).map (fun r => F (G F r))

omit [Fintype Y] [DecidableEq Y] in
theorem hit_rate (hn : 0 < n) (F : Y → Bool) (G : (Y → Bool) → Fin n → Y) :
    classicalTrial hn F G true = ((goodSeeds F G).card:ℝ≥0∞) / n := by
  rw [classicalTrial,PMF.map_apply,tsum_fintype]
  simp only [uniformSeed,PMF.ofFintype_apply,eq_comm (a:=true)]
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  rfl

def trials (hn : 0 < n) (F : Y → Bool) (G : (Y → Bool) → Fin n → Y) :=
  meanRounds (classicalTrial hn F G)

/-- Expected classical running time in units of one seed and verification.
A zero-mass instance with no successful seed contributes zero. -/
def classicalTime (hn : 0 < n) (D : PMF (Y → Bool)) (G : (Y → Bool) → Fin n → Y) :=
  ∑ F : Y → Bool, D F * trials hn F G

omit [Fintype Y] [DecidableEq Y] in
theorem no_seed (hn : 0 < n) (F : Y → Bool) (G : (Y → Bool) → Fin n → Y)
    (hz : (goodSeeds F G).card = 0) : trials hn F G = ⊤ := by
  apply zero_success_infinite_rounds
  simp [hit_rate,hz]

theorem finite_support_hits (hn : 0 < n) (D : PMF (Y → Bool))
    (G : (Y → Bool) → Fin n → Y) (h : classicalTime hn D G ≠ ⊤)
    (F : Y → Bool) (hf : F ∈ D.support) : 0 < (goodSeeds F G).card := by
  by_contra! he
  have hl : D F * trials hn F G ≤ classicalTime hn D G :=
    single_le_sum (f:=fun i => D i * trials hn i G) (fun _ _ => zero_le) (mem_univ F)
  rw [no_seed hn F G (Nat.eq_zero_of_le_zero he),
    ENNReal.mul_top ((PMF.mem_support_iff D F).mp hf)] at hl
  exact h (top_unique hl)

/-- Reciprocal seed density. It is used only on the support where the
classical search terminates. -/
def ratio (F : Y → Bool) (G : (Y → Bool) → Fin n → Y) :=
  (n:ℝ) / (goodSeeds F G).card

omit [Fintype Y] [DecidableEq Y] in
theorem hit_trials (hn : 0 < n) (F : Y → Bool) (G : (Y → Bool) → Fin n → Y)
    (hg : 0 < (goodSeeds F G).card) :
    trials hn F G = ENNReal.ofReal (ratio F G) := by
  have hp : 0 < classicalTrial hn F G true := by
    rw [hit_rate]
    exact ENNReal.div_pos (by exact_mod_cast hg.ne') (by simp)
  rw [trials,meanRounds_eq _ hp,hit_rate,one_div,
    ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by exact_mod_cast hn.ne'))]
  simp [ratio,ENNReal.ofReal_div_of_pos (by exact_mod_cast hg : 0 < ((goodSeeds F G).card:ℝ))]

end Qatlib.Papers.AmpEstBrass00.MainResults.Heuristic
