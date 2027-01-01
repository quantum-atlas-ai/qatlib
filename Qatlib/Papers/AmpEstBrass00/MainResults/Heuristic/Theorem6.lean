/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Heuristic.Expectation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Theorem 6 for an unbounded search over a finite seed set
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


/-- Output distribution after a finite prefix of source QSearch. The
input and the number of seeds can have different sizes. -/
def prefixLaw (hn : 0 < n) (F : Y → Bool) (G : (Y → Bool) → Fin n → Y) (k : ℕ) :=
  consumer .source F G (QFTMatrix n) (qftMatrix_unitary hn) ⟨0,hn⟩ k 0

/-- Probability still searching, averaged over all inputs. -/
def pending (hn : 0 < n) (D : PMF (Y → Bool)) (G : (Y → Bool) → Fin n → Y) (k : ℕ) :=
  ∑ F, D F * event (prefixLaw hn F G k) (fun tr => tr.output = none)

theorem terminates (hn : 0 < n) (D : PMF (Y → Bool)) (G : (Y → Bool) → Fin n → Y)
    (h : classicalTime hn D G ≠ ⊤) :
    Tendsto (pending hn D G) atTop (𝓝 0) := by
  have ht (F : Y → Bool) : Tendsto
      (fun k => D F * event (prefixLaw hn F G k) (fun tr => tr.output = none))
      atTop (𝓝 0) := by
    by_cases hf : F ∈ D.support
    · have hp := marked_seed_mass hn F G (finite_support_hits hn D G h F hf)
      have hv := consumer_terminates .source F G (QFTMatrix n) (qftMatrix_unitary hn)
        ⟨0,hn⟩ hp
      simpa only [mul_zero,prefixLaw] using!
        (ENNReal.Tendsto.const_mul hv (Or.inr (D.apply_ne_top F)))
    · rw [PMF.mem_support_iff] at hf
      simp [not_not.mp hf]
  simpa only [sum_const_zero,pending] using!
    (tendsto_finsetSum univ fun F _ => ht F)

theorem correct (hn : 0 < n) (F : Y → Bool) (G : (Y → Bool) → Fin n → Y)
    (k : ℕ) (r : Receipt (Fin n) Y) (hr : r ∈ (prefixLaw hn F G k).support) :
    r.output = r.raw.1.map (G F) ∧ (∀ y, r.output = some y → F y = true) := by
  exact ⟨receipt_origin .source F G _ _ _ k 0 r hr,
    consumer_sound .source F G _ _ _ k 0 r hr⟩

/-- Theorem 6 with an explicit unit of time. The six prices are for the
two preparation directions, marking, validation and both directions of
the reversible heuristic. We charge for producing the final image too.
No expected time bound is assumed for a truncated search. -/
theorem theorem6 (hn : 0 < n) (D : PMF (Y → Bool)) (G : (Y → Bool) → Fin n → Y)
    (w : Prices) (T : ℝ) (hT : classicalTime hn D G ≤ ENNReal.ofReal T) :
    Tendsto (pending hn D G) atTop (𝓝 0) ∧
    (∀ F k r, r ∈ (prefixLaw hn F G k).support → ∀ y, r.output = some y → F y = true) ∧
    quantumTime hn D G w ≤ ENNReal.ofReal (401 * priceSum w * sqrt T) := by
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT
  refine ⟨terminates hn D G ht,fun F k r hr => (correct hn F G k r hr).2,?_⟩
  apply le_trans (heuristic_time hn D G w ht)
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (Real.sqrt_le_sqrt (ENNReal.toReal_mono ENNReal.ofReal_ne_top hT))
  rcases le_total 0 T with hp|hn'
  · rw [ENNReal.toReal_ofReal hp]
  · simp [ENNReal.ofReal_eq_zero.mpr hn', Real.sqrt_eq_zero_of_nonpos hn']

end Qatlib.Papers.AmpEstBrass00.MainResults.Heuristic
