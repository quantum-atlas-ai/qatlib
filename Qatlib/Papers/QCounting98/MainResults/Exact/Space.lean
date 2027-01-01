/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Exact.Tree
public import Qatlib.Papers.AmpEstBrass00.MainResults.Storage.Simulation

@[expose] public section

/-!
# One logarithmic register simultaneously stores all active states and retained outcomes
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Exact

open Real (pi sqrt)
open Finset
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.AmplitudeReadoutRefined
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open scoped Classical

variable {N : ℕ}

open Qatlib.Papers.AmpEstBrass00.MainResults
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

open Qatlib.Papers.AmpEstBrass00.MainResults.Storage

private theorem stage_space (N k : ℕ) {m : ℕ} (hm : m ≤ 321 * N) :
    m * (2 * N + room (6 * N) k) ≤ room (6 * N) (k + 1) := by
  have hh := room_step (6 * N) k (show m ≤ 64 * (6 * N + 1) by omega)
  exact (Nat.mul_le_mul_left _ (show 2 * N + room (6 * N) k ≤
    2 * (6 * N) + room (6 * N) k by omega)).trans hh

/-- Capacity for a complete tree includes the live query register, all stored rough
labels and the finite readout. The bound holds even at zero-probability nodes. -/
theorem tree_space (hN : 0 < N) : fits N (room (6 * N) 3) (tree hN) := by
  unfold tree pair
  apply store_step _ _ _ (stage_space N 2 (roughGrid_le_linear hN))
  intro a
  apply store_step _ _ _ (stage_space N 1 (roughGrid_le_linear hN))
  intro b
  have hg : observedFinalGrid (N := N) (a, b) ≤ 321 * N :=
    (observedFinalGrid_le_linear hN (a, b)).trans (Nat.mul_le_mul_right N (by decide))
  unfold decode
  apply store_step _ _ _ (stage_space N 0 hg)
  intro y
  obtain ⟨hl, hu⟩ := result_range (nearest_ok N) _ y
  exact store_result ((show N + 1 ≤ 6 * N + 1 by omega).trans (room_large (6 * N) 0)) _ hl hu

/-- The number of binary wires grows logarithmically with the known database size. -/
def wires (N : ℕ) : ℕ := 4 * (Nat.log 2 (N+1) + 1) + 44

/-- The full live configuration space embeds in the indicated binary register. -/
theorem code_capacity (N : ℕ) : room (6 * N) 3 ≤ Fintype.card (Reg (wires N)) := by
  rw [card_reg]
  have hx : N + 1 ≤ 2 ^ (Nat.log 2 (N+1) + 1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N+1)).le
  calc
    room (6 * N) 3 ≤ (2^11 * 2^(Nat.log 2 (N+1)+1)) ^ 4 := by
      refine Nat.pow_le_pow_left ?_ 4
      omega
    _ = 2 ^ wires N := by
      rw [← pow_add, ← pow_mul]
      unfold wires
      congr 1
      omega

/-- One embedding works on every input, so the code of the measurement history
contains no advice about the solution count. -/
theorem binary_space (hN : 0 < N) :
    outputsFit N (tree hN) ∧ Nonempty (Live N (tree hN) ↪ Reg (wires N)) := by
  obtain ⟨hr, ⟨f⟩⟩ := tree_space hN
  have hh : Fintype.card (Fin (room (6 * N) 3)) ≤ Fintype.card (Reg (wires N)) := by
    rw [Fintype.card_fin]
    exact code_capacity N
  obtain ⟨g⟩ := Function.Embedding.nonempty_iff_card_le.mpr hh
  exact ⟨hr, ⟨f.trans g⟩⟩

end Qatlib.Papers.QCounting98.MainResults.Exact
