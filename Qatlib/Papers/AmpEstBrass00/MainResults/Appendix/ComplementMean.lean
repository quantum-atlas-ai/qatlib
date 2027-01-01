/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Complement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-readout lower success and the corrected expected complement scale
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

variable {N M k : ℕ}

/-- Independent samples from the complementary counting oracle. -/
def pairLaw (hN : 0 < N) (R : Finset (Fin N)) (hM : 2 ≤ M) : FinDist (Fin M × Fin M) :=
  (counting hN R hM).independentPair (counting hN R hM)

theorem second_success (hN : 0 < N) (R : Finset (Fin N)) {ε : ℝ}
    (hε : 0 < ε) (hu : ε ≤ 1) :
    19/20 ≤ chance (pairLaw hN R (complement_two hε hu))
      (fun z => ratio ε N R.card ≤ second ε N z) := by
  refine (two_samples hN R (complement_two hε hu)).trans (subevent _ ?_)
  exact fun z hz => second_lower hε hN (by positivity) (within R) z hz.1 hz.2

theorem second_ceiling (ε : ℝ) (N : ℕ) (z : Fin M × Fin M) :
    second ε N z ≤
      2 * min (ratio ε N (estimate N z.1)) (ratio ε N (estimate N z.2)) + 2 := by
  unfold second nextApproxCountL2 ratio
  have ha : 0 ≤ min (sqrt (estimate N z.1 / (ε*N))) (sqrt (estimate N z.2 / (ε*N))) :=
    le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine le_trans (Nat.ceil_lt_add_one (by positivity)).le ?_
  exact le_of_eq (by ring)

theorem both_missed (hN : 0 < N) (R : Finset (Fin N)) {ε : ℝ}
    (hε : 0 < ε) (z : Fin (complementGrid ε) × Fin (complementGrid ε)) (j : ℕ)
    (h : 2 * ratio ε N R.card + 6 + 2 * (j:ℝ) < second ε N z) :
    (¬close N _ (j+2) R.card z.1) ∧ ¬close N _ (j+2) R.card z.2 := by
  have hs := lt_of_lt_of_le h (second_ceiling _ _ _)
  constructor
  · intro hg
    have hi := scaled_upper hN hε (by positivity) (within R) hg
    have he := min_le_left (ratio ε N (estimate N z.1)) (ratio ε N (estimate N z.2))
    push_cast at hi
    linarith only [hi,he,hs]
  · intro hg
    have hi := scaled_upper hN hε (by positivity) (within R) hg
    have he := min_le_right (ratio ε N (estimate N z.1)) (ratio ε N (estimate N z.2))
    push_cast at hi
    linarith only [hi,he,hs]

/-- The two independent calls give an inverse-square tail for L₂. -/
theorem second_tail (hN : 0 < N) (R : Finset (Fin N)) {ε : ℝ}
    (hε : 0 < ε) (hu : ε ≤ 1) (j : ℕ) :
    chance (pairLaw hN R (complement_two hε hu))
      (fun z => 2 * ratio ε N R.card + 6 + 2 * (j:ℝ) < second ε N z) ≤
        (1/(2*((j:ℝ)+1)))^2 := by
  have e := window_complement hN R (complement_two hε hu) (k:=j+2) (by omega)
  push_cast at e
  rw [show (j:ℝ)+2-1 = j+1 by ring] at e
  apply le_trans (subevent _ (fun z h => both_missed hN R hε z j h))
  unfold pairLaw
  let bad := fun z => ¬close N (complementGrid ε) (j+2) R.card z
  rw [independent_event _ _ bad bad, sq]
  exact mul_le_mul e e (positive_chance _ _) (by positivity)

/-- The additive constant is necessary even when all inputs are marked.
The bound is uniform in the population and tolerance. -/
theorem second_mean (hN : 0 < N) (R : Finset (Fin N)) {ε : ℝ}
    (hε : 0 < ε) (hu : ε ≤ 1) :
    (pairLaw hN R (complement_two hε hu)).expect (second ε N) ≤
      2 * ratio ε N R.card + 8 := by
  have hx : 0 ≤ 2 * ratio ε N R.card + 6 := by unfold ratio; positivity
  have h := finite_layers _ _ hx (second_tail hN R hε hu)
  linarith only [h]

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
