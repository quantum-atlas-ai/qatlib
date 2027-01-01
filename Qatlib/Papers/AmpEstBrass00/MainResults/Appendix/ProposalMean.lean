/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Demand
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.ComplementMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Averaging the first proposal without replacing observations by ideal counts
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

variable {ε : ℝ}

theorem nonnegative_mean {X : Type} [Fintype X] (p : FinDist X) {f : X → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ p.expect f :=
  sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (h x)

theorem first_average (hN : 0 < N) (S : Finset (Fin N)) :
    (doubling hN S).expect (fun ω => (nextApproxCountL1 ω:ℝ)) ≤
      2000 * pilotScale N S.card := by
  have hh := nonnegative_mean (doubling hN S) (f:=fun ω => (spent N ω:ℝ)) (fun _ => by positivity)
  exact (le_add_of_nonneg_left hh).trans (pilot_mean hN S)

theorem spent_average (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1) :
    (law hN S e u).expect (fun r => (spent N r.1:ℝ)) ≤
      2000 * pilotScale N S.card := by
  have hh := nonnegative_mean (doubling hN S)
    (f:=fun ω => (nextApproxCountL1 ω:ℝ)) (fun _ => by positivity)
  rw [law, left_average _ _ (fun ω => (spent N ω:ℝ))]
  exact (le_add_of_nonneg_right hh).trans (pilot_mean hN S)

/-- Independence gives the product of the two measured scale means,
including the exact ceiling used for the complement. -/
theorem proposal_identity (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1) :
    (law hN S e u).expect proposal =
      1 / sqrt ε * (doubling hN S).expect (fun ω => (nextApproxCountL1 ω:ℝ)) *
      (1 + (pairLaw hN Sᶜ (complement_two e u)).expect (second ε N)) := by
  let f := fun ω : History N => 1 / sqrt ε * (nextApproxCountL1 ω:ℝ)
  let g := fun z : Pair ε => 1 + second ε N z
  unfold law
  change FinDist.expect _ (fun r : Record N ε => f r.1 * g r.2.1) = _
  rw [average_product _ _ f (fun w : Pair ε × Rescue N => g w.1), left_average _ _ g]
  unfold f g
  rw [scale_average, combine, fixed_average]

theorem proposal_mean (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (ht : 0 < S.card) :
    (law hN S e u).expect proposal ≤
      18000 * demand N S.card (ε*S.card) := by
  have hc : S.card ≤ N := by simpa using S.card_le_univ
  have h₂ := second_mean hN Sᶜ e u
  have hs : 0 ≤ (pairLaw hN Sᶜ (complement_two e u)).expect (second ε N) :=
    nonnegative_mean _ fun z => zero_le_one.trans (factor_pos _ _ z)
  have h₁ := first_average hN S
  have h₃ : 0 ≤ pilotScale N S.card := by unfold pilotScale; split <;> positivity
  have h₄ : 1 + (pairLaw hN Sᶜ (complement_two e u)).expect (second ε N) ≤
      9 * (1 + ratio ε N Sᶜ.card) := by
    have h : 0 ≤ ratio ε N Sᶜ.card := Real.sqrt_nonneg _
    linarith only [h,h₂]
  rw [proposal_identity, ← proposal_scale hN ht hc e, ← other S]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ 1 / sqrt ε)) h₄ (by positivity) (by positivity))
  exact le_of_eq (by ring)

theorem fallback_mean (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1) :
    (law hN S e u).expect (fun r => (rescue N r.2.2:ℝ)) ≤
      2000 * BHMTTh17.exactCountRough N S.card := by
  let f := fun z : Rescue N => (rescue N z : ℝ)
  rw [law, right_average _ _ (fun z : Pair ε × Rescue N => f z.2), right_average _ _ f]
  exact rescue_mean hN S

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
