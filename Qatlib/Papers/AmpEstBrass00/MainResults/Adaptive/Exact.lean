/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive.Pair
public import Qatlib.Papers.AmpEstBrass00.MainResults.Exact.Theorem17
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact_Count with actual bit queries and feedback
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Foundations.QueryWordCore.Circuit
open BHMTTh17 AmplitudeReadoutRefined

variable {N M k : ℕ}


/-- Two evaluations of Count at the pilot grid, followed by one at a
grid determined by the actual pair of outcomes. -/
def exactCount (hN : 0 < N) (d : (m : ℕ) → Fin m → ℤ) :=
  pair false (rough_grid hN).1 fun z => decode d _ (rough_valid N z)

theorem exact_event (hN : 0 < N) (S : Finset (Fin N)) (d : (m : ℕ) → Fin m → ℤ) :
    probability hN S (fun a => a = S.card) (exactCount hN d) =
      (roughLaw hN S).expect (Exact.conditional hN S d) := by
  rw [probability,exactCount,pair_eval,zero_mul,zero_add]
  refine sum_congr rfl fun z _ => ?_
  exact congrArg (fun x => (roughLaw hN S).prob z * x)
    (terminal hN S (fun a => a = S.card) d _ (rough_valid N z))

theorem exact_price (hN : 0 < N) (S : Finset (Fin N)) (d : (m : ℕ) → Fin m → ℤ) :
    meanQueries hN S (exactCount hN d) =
      (roughLaw hN S).expect (fun z => (Exact.bill N z:ℝ)) := by
  rw [meanQueries,exactCount,pair_eval,one_mul]
  unfold Exact.bill
  simp only [Nat.cast_add]
  rw [combine (roughLaw hN S) (fun _ => ((2*exactCountM₀ N:ℕ):ℝ)) _,fixed_average]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  exact congrArg (fun x => (roughLaw hN S).prob z * x)
    (measured hN S d _ (rough_valid N z))

/-- Success, resource scale and working-register budget belong to the
same adaptive implementation for all positive input lengths. -/
theorem exact_counter (hN : 0 < N) (S : Finset (Fin N))
    {d : (m : ℕ) → Fin m → ℤ} (hd : permissible N d) :
    let L := exactCountRough N S.card
    2/3 < probability hN S (fun a => a = S.card) (exactCount hN d) ∧
    5/6 * L ≤ meanQueries hN S (exactCount hN d) ∧
    meanQueries hN S (exactCount hN d) ≤ 1000 * L ∧
    (∀ z : Rough N, exactCountSpaceBits N (rough N z) ≤ 4 * stateBits (N+1) + 5) := by
  intro L
  rw [exact_event,exact_price]
  exact ⟨Exact.exact_success hN S hd,Exact.lower hN S,Exact.upper hN S,Exact.space hN⟩

end Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
