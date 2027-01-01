/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Search.Corollary
public import Qatlib.Papers.QCounting98.MainResults.Frequency.Angle
public import Qatlib.Papers.QCounting98.MainResults.Heuristic.Seeds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A fixed Grover window for the strike-out procedure on page 11
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Strike

open Real (pi sqrt)
open scoped ENNReal
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Search
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTQSearch
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.HeuristicQSearchReceipt
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

/-- On the promised half of the database, a window of size at least
`√N` suffices for every positive number of remaining marked addresses. -/
theorem wide {N t M : ℕ} (hp : 0 < t) (ht : 2*t ≤ N) (hm : sqrt N ≤ M) :
    let θ := pi * phase N t
    0 < θ ∧ θ < pi/2 ∧ (t : ℝ) / N = Real.sin θ ^ 2 ∧
      1 ≤ ((M+1 : ℕ) : ℝ) * Real.sin (2*θ) := by
  have hn : 0 < N := by omega
  obtain ⟨_, hu, hs⟩ := phase_range hn ht
  intro θ
  have hl : 0 < θ := mul_pos Real.pi_pos (phase_pos hp ht)
  have hh : θ ≤ pi/4 := by
    unfold θ
    linarith [mul_le_mul_of_nonneg_left hu Real.pi_pos.le]
  refine ⟨hl, by linarith [Real.pi_pos], (phase_probability hn ht).symm, ?_⟩
  have hr : Real.sin θ ≤ Real.sin (2*θ) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hb : 1 ≤ sqrt t := Real.one_le_sqrt.mpr (by exact_mod_cast hp)
  have he : sqrt N * Real.sin θ = sqrt t := by
    rw [hs, Real.sqrt_div (by positivity), mul_div_cancel₀ _ (by positivity)]
  rw [← he] at hb
  exact hb.trans (mul_le_mul (hm.trans (by simp)) hr
    (by rw [hs]; positivity) (by positivity))

/-- Two growth steps per address bit give an explicit sufficiently wide
window. The first direct test and all fallback depths are charged. -/
theorem window (n : ℕ) : sqrt ((2^n : ℕ) : ℝ) ≤ qSearchWindow (2*n) := by
  apply le_trans _ (sourceWindow_ge _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, show 2*n*2 = 4*n by omega, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) n

/-- Each trial is the actual two-part search round. On a nonempty
remaining instance the total failure probability is at most 3/4. -/
theorem single (F : X → Bool) {l : ℕ}
    (hm : sqrt (Fintype.card X) ≤ qSearchWindow l)
    (hp : 0 < (sourceMarked F).card) (ht : 2 * (sourceMarked F).card ≤ Fintype.card X) :
    event (sourceQSearchRound (uniformGate X) (uniform_unitary X) (seed X) (sourceMarked F) l)
      (fun out => out.1 = none) ≤ ENNReal.ofReal (3 / 4) := by
  obtain ⟨hl, hh, ha, hw⟩ := wide hp ht hm
  exact sourceFailMass_le_three_quarters _ _ _ _ _ _ hl hh
    ((uniform_probability F).trans ha) hw

end Qatlib.Papers.QCounting98.MainResults.Strike
