/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Storage.Budget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A simultaneous encoding for all Exact_Count histories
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


variable {N : ℕ} {d : (m : ℕ) → Fin m → ℤ}

/-- Every permitted integer decoder returns a value between zero and N. -/
theorem result_range (hd : permissible N d) (m : ℕ) (z : Fin m) :
    0 ≤ d m z ∧ d m z ≤ N := by
  obtain ⟨hl,hu⟩ := count_range N z
  obtain ⟨hp,hq⟩ := abs_le.mp (hd m z)
  have ha : (-1:ℤ) < d m z := by
    exact_mod_cast (by linarith : (-1:ℝ) < (d m z:ℝ))
  have hb : d m z < (N:ℤ)+1 := by
    exact_mod_cast (by linarith : (d m z:ℝ) < (N:ℝ)+1)
  omega

theorem last_step (hd : permissible N d) (z : Rough N) :
    fits N (room N 1) (decode d _ (rough_valid N z)) := by
  apply store_step _ _ _ (room_step N 0 (final_limit N z))
  intro i
  exact store_result (room_large N 0) _ (result_range hd _ i).1 (result_range hd _ i).2

theorem exact_tree (hN : 0 < N) (hd : permissible N d) :
    fits N (room N 3) (exactCount hN d) := by
  unfold exactCount pair
  apply store_step _ _ _ (room_step N 2 (pilot_limit hN))
  intro i
  apply store_step _ _ _ (room_step N 1 (pilot_limit hN))
  intro j
  exact last_step hd (i,j)

/-- The measured decision tree has one logarithmic register large enough
for the disjoint union of all its active basis states, retained outcome
labels and output slots. A reachable configuration never needs a real
estimate as additional live data. -/
theorem logarithmic (hN : 0 < N) (hd : permissible N d) :
    outputsFit N (exactCount hN d) ∧
    Nonempty (Live N (exactCount hN d) ↪ Reg (4*stateBits (N+1)+32)) := by
  obtain ⟨hr,⟨e⟩⟩ := exact_tree hN hd
  have hc : Fintype.card (Fin (room N 3)) ≤ Fintype.card (Reg (4*stateBits (N+1)+32)) := by
    rw [Fintype.card_fin]
    exact code_size N
  obtain ⟨f⟩ := Function.Embedding.nonempty_iff_card_le.mpr hc
  exact ⟨hr,⟨e.trans f⟩⟩

end Qatlib.Papers.AmpEstBrass00.MainResults.Storage
