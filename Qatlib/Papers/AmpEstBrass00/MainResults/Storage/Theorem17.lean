/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Storage.Simulation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Theorem 17 with one register chosen independently of the oracle
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Storage

open scoped Classical
open Real (sqrt pi)

open Real (sin)
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open AmplitudeReadoutRefined BHMTTh17
open Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
open Qatlib.Papers.AmpEstBrass00.MainResults.Access
open Qatlib.Foundations.PureStateMath
variable {M : ℕ}


/-- One encoding works simultaneously for every marked set. It accounts
for the retained labels and the live word at every adaptive node. Fixed
control and Fourier matrices are free in the query model. -/
theorem logarithmic_exact_count {N : ℕ} (hN : 0 < N)
    {d : (m : ℕ) → Fin m → ℤ} (hd : permissible N d) :
    let r := exactCount hN d
    outputsFit N r ∧ ∃ e : Live N r ↪ Reg (4 * stateBits (N+1)+32),
      ∀ S : Finset (Fin N),
        let L := exactCountRough N S.card
        let cost := run hN S 1 (fun _ => 0) r e
        2/3 < run hN S 0 (fun v => if v = (S.card:ℤ) then 1 else 0) r e ∧
        5/6 * L ≤ cost ∧ cost ≤ 1000 * L := by
  intro r
  obtain ⟨hr,⟨e⟩⟩ := logarithmic hN hd
  refine ⟨hr,e,?_⟩
  intro S L cost
  have h := exact_counter hN S hd
  unfold cost
  rw [simulation,simulation]
  refine ⟨?_,h.2.1,h.2.2.1⟩
  have he : probability hN S (fun a => a = (S.card:ℤ)) r =
      Adaptive.eval hN S 0 (fun v => if v = (S.card:ℤ) then 1 else 0) r := by
    unfold probability
    congr 1
    funext v
    by_cases hv : v = (S.card:ℤ) <;> simp [hv]
  rw [← he]
  exact h.1

end Qatlib.Papers.AmpEstBrass00.MainResults.Storage
