/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Budget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact endpoint readout under the full adaptive law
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

variable {ε : ℝ} {d : (m : ℕ) → Fin m → ℤ}

/-- Probability of equality with the integer answer, without relative slack. -/
def exactAnswer (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (d : (m : ℕ) → Fin m → ℤ) (b : Bool) : ℝ :=
  (law hN S e u).expect (fun r =>
    chance (counting hN S (resolution_two e u b r))
      (fun z => d (resolution b r) z = S.card))

theorem certain_on_support {X : Type} [Fintype X] (p : FinDist X) (E : X → Prop)
    (h : ∀ x, 0 < p.prob x → E x) : chance p E = 1 := by
  rw [chance, ← p.sum_one]
  apply sum_subset (subset_univ _)
  intro i hi hout
  have hr : ¬0 < p.prob i := fun hp => hout (mem_filter.mpr ⟨hi,h i hp⟩)
  exact le_antisymm (le_of_not_gt hr) (p.nonneg i)

theorem fixed_on_support {X : Type} [Fintype X] (p : FinDist X) {f : X → ℝ} {c : ℝ}
    (h : ∀ x, 0 < p.prob x → f x = c) : p.expect f = c := by
  conv_rhs => rw [← fixed_average p c]
  refine sum_congr rfl fun x _ => ?_
  rcases (p.nonneg x).eq_or_lt with hx|hx
  · simp only [← hx,zero_mul]
  · rw [h x hx]

theorem exact_empty (hN : 0 < N) (e : 0 < ε) (u : ε ≤ 1)
    (hd : permissible N d) (b : Bool) :
    exactAnswer hN ∅ e u d b = 1 := by
  refine fixed_on_support _ (fun r _ => certain_on_support _ _ ?_)
  intro z hz
  apply force_exact hd
  rw [card_empty,Nat.cast_zero]
  exact estimate_zero _ (empty_label hN (resolution_two e u b r) z hz)

theorem exact_full (hN : 0 < N) (e : 0 < ε) (u : ε ≤ 1)
    (hd : permissible N d) :
    exactAnswer hN univ e u d true = 1 := by
  refine fixed_on_support _ (fun r _ => certain_on_support _ _ ?_)
  intro z hz
  apply force_exact hd
  rw [estimate,full_even hN (resolution_two e u true r) (grid_even r) z hz,
    mul_one,card_univ,Fintype.card_fin]

theorem full_law (hN : 0 < N) (e : 0 < ε) (u : ε ≤ 1)
    (d : (m : ℕ) → Fin m → ℤ) (b : Bool) :
    exactAnswer hN univ e u d b =
      (law hN univ e u).expect (fun r => fullRead hN d (resolution b r)) := by
  unfold exactAnswer
  congr 1
  funext r
  rw [fullRead, dite_eq_left (resolution_two e u b r),card_univ,Fintype.card_fin]
  apply sum_congr _ (fun _ _ => rfl)
  ext z
  simp

theorem prefix_positive (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (r : Record N ε) (h : 0 < (law hN S e u).prob r) :
    0 < preliminary hN S (complement_two e u) r.1 r.2.1.1 r.2.1.2 := by
  have he : (law hN S e u).prob r =
      preliminary hN S (complement_two e u) r.1 r.2.1.1 r.2.1.2 *
        (rescueLaw hN S).prob r.2.2 := by
    simp only [law,FinDist.independentPair,doubling,pairLaw,counting,preliminary,mul_assoc]
  rw [he] at h
  exact pos_of_mul_pos_left h ((rescueLaw hN S).nonneg _)

/-- The counterexample also holds when the fallback is drawn from the
specified rough-count law and included in the history space. -/
theorem ceiling_failure (hn : 51984 ≤ N) (hd : permissible N d) :
    exactAnswer (N:=N) (ε:=1/4) (by omega) univ (by norm_num) (by norm_num) d false ≤
      1 - 1/(7163:ℝ)^2 := by
  have hp : 0 < N := by omega
  rw [full_law]
  apply le_trans _ (odd_deficit hp (M:=7163) (by decide) (by decide) hd)
  apply le_of_eq
  refine fixed_on_support _ (fun r hr => ?_)
  have hs : selected r = 228 := skip hn probe_valid
    (prefix_positive hp univ (by norm_num) (by norm_num) r hr) _
  rw [resolution,hs,resolutions.1]

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
