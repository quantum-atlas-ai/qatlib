/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Empty
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Rescue
public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Endpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The measured preliminary choices in Approx_Count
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

/-- A pair of counts of the complement at the resolution on page 30. -/
abbrev Pair (ε : ℝ) := Fin (complementGrid ε) × Fin (complementGrid ε)

/-- Finite records used for the choice of the final counter.
Unused measurements are marginalized and incur no charge. -/
abbrev Record (N : ℕ) (ε : ℝ) := History N × Pair ε × Rescue N

variable {ε : ℝ}

/-- Distribution of preliminary measurements. -/
def law (hN : 0 < N) (S : Finset (Fin N)) (hε : 0 < ε) (hu : ε ≤ 1) :
    FinDist (Record N ε) :=
  (doubling hN S).independentPair
    ((pairLaw hN Sᶜ (complement_two hε hu)).independentPair (rescueLaw hN S))

/-- Literal real-valued first proposal in step 3. -/
def proposal (r : Record N ε) := rawScale ε r.1 r.2.1.1 r.2.1.2

/-- Resolution parameter after steps 4 and 5. -/
def selected (r : Record N ε) : ℝ := selectScale N (proposal r) (rescue N r.2.2)

/-- Size of the final Count, with the parity correction optional. -/
def resolution (repair : Bool) (r : Record N ε) := grid repair (selected r)

/-- Simultaneous lower bounds on the three measured scales. -/
def reliable (S : Finset (Fin N)) (r : Record N ε) : Prop :=
  pilotScale N S.card ≤ (nextApproxCountL1 r.1:ℝ) ∧
  ratio ε N Sᶜ.card ≤ second ε N r.2.1 ∧
  exactCountRough N S.card ≤ (rescue N r.2.2:ℝ)

theorem success_mass (hN : 0 < N) (S : Finset (Fin N)) (hε : 0 < ε) (hu : ε ≤ 1) :
    (19/20:ℝ)^3 ≤ chance (law hN S hε hu) (reliable S) := by
  have h₁ := pilot_success hN S
  have h₂ := second_success hN Sᶜ hε hu
  have h₃ := rescue_success hN S
  have hr : 0 ≤ (19/20:ℝ) := by norm_num
  have h := both_lower _ _ hr (mul_nonneg hr hr) h₁ (both_lower _ _ hr hr h₂ h₃)
  rw [show (19/20:ℝ)^3 = (19/20)*(19/20*(19/20)) by ring]
  exact h

theorem first_formula (r : Record N ε) :
    proposal r = 1 / sqrt ε * (nextApproxCountL1 r.1:ℝ) * (1 + second ε N r.2.1) := rfl

theorem factor_pos (ε : ℝ) (N : ℕ) (z : Pair ε) : 1 ≤ second ε N z := by
  unfold second
  exact_mod_cast nextApproxCountL2_ge_one ε N (estimate N z.1) (estimate N z.2)

theorem proposal_one (hε : 0 < ε) (hu : ε ≤ 1) (r : Record N ε) : 1 ≤ proposal r := by
  rw [first_formula]
  have hi : 1 ≤ 1 / sqrt ε :=
    (one_le_div (Real.sqrt_pos.mpr hε)).mpr (Real.sqrt_le_one.mpr hu)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hi (by exact_mod_cast first_pos _ _))
    (by linarith only [factor_pos ε N r.2.1])

theorem selected_one (hε : 0 < ε) (hu : ε ≤ 1) (r : Record N ε) : 1 ≤ selected r := by
  have he : (2:ℝ) ≤ rescue N r.2.2 := by exact_mod_cast rescue_valid N r.2.2
  unfold selected selectScale
  split
  · exact le_min (proposal_one hε hu r) (by linarith only [he])
  · exact proposal_one hε hu r

end Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
