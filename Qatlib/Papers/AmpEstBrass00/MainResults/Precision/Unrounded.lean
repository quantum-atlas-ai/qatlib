/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Precision.Typical
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Success
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The pre-rounding implication at the end of Appendix A
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Precision

open scoped Classical
open Real (sqrt pi)

open Real (sin)
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open AmplitudeReadoutRefined BHMTTh17

variable {M : ℕ}


open Finset hiding pi

variable {S : Finset (Fin 1024)}

theorem positive : 0 < eps := by norm_num [eps]

/-- Conditional probability of meeting the narrower, real-valued error
criterion on page 31, before the last integer rounding. -/
def unrounded (S : Finset (Fin 1024)) (b : Bool) (r : Record 1024 eps) :=
  chance (counting (by decide) S (resolution_two positive admissible.2 b r))
    (fun z => |estimate 1024 z - S.card| ≤ eps * S.card / 3)

/-- Real-valued success averaged over the entire preliminary history. -/
def raw_success (S : Finset (Fin 1024)) (b : Bool) :=
  (law (by decide) S positive admissible.2).expect (unrounded S b)

theorem conditional_zero (ht : S.card = 1) (r : Record 1024 eps) (hr : typical r)
    (b : Bool) : unrounded S b r = 0 := by
  have he : ∀ z : Fin (resolution b r),
      ¬ |estimate 1024 z - S.card| ≤ eps * S.card / 3 := by
    intro z
    rw [ht,Nat.cast_one,mul_one]
    exact (misses r hr b z).not_ge
  simp only [unrounded,chance,he,Finset.filter_false,Finset.sum_empty]

theorem unconditional (ht : S.card = 1) (b : Bool) :
    raw_success S b < 1/25 := by
  let p := law (by decide) S positive admissible.2
  have h : raw_success S b ≤ chance p (fun r => ¬ typical r) := by
    rw [← of_indicator]
    apply average_bound
    intro r
    by_cases hr : typical r
    · simp [hr,conditional_zero ht r hr b]
    · simp only [hr,not_false_eq_true,ite_true]
      unfold unrounded
      have one {X : Type} [Fintype X] (q : FinDist X) (P : X → Prop) :
          chance q P ≤ 1 := by
        rw [← sub_nonneg,← exclude]
        exact positive_chance q _
      exact one _ _
  rw [exclude] at h
  have hh : (99/100:ℝ)^4 ≤ chance p typical := stage_probability ht
  linarith only [hh,h]

/-- The real-valued implication is false even on clocks above the
exact-count threshold. The integer relative-error guarantee holds. -/
theorem precision_counterexample (ht : S.card = 1) (b : Bool)
    {d : (m : ℕ) → Fin m → ℤ} (hd : permissible 1024 d) :
    1 / (3*(1024:ℝ)) < eps ∧ eps ≤ 1 ∧
    19/20 < chance (law (by decide) S positive admissible.2) (fun r =>
      exactCountRough 1024 S.card < selected r ∧ unrounded S b r = 0) ∧
    raw_success S b < 1/25 ∧ 1/25 < 8/pi^2 ∧
    2/3 < success (by decide) S positive admissible.2 d b := by
  refine ⟨admissible.1,admissible.2,?_,unconditional ht b,?_,
    accuracy (by decide) S positive admissible.2 hd b⟩
  · apply lt_of_lt_of_le (by norm_num : (19/20:ℝ) < (99/100:ℝ)^4)
    apply (stage_probability ht).trans
    apply subevent
    intro r hr
    refine ⟨?_,conditional_zero ht r hr b⟩
    rw [(choose_clock r hr).2,ht,exactCountRough]
    norm_num
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · rw [lt_div_iff₀ (by positivity : 0 < pi^2)]
    nlinarith [Real.pi_pos,Real.pi_lt_four]

end Qatlib.Papers.AmpEstBrass00.MainResults.Precision
