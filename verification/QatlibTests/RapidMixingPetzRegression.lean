/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpinChainMix26.RapidMixing.RapidMixingPetzRefined

@[expose] public section

open Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.SpinChainMix26.RapidMixing
open Qatlib.Papers.SpinChainMix26.RapidMixing.RapidMixingPetzCoreDefs
open Qatlib.Papers.SpinChainMix26.RapidMixing.NEXT

/-! Strict regression consumers for the rapid-mixing Petz-refined construction.
This file is a *strict consumer*: it re-derives the published facts from the
construction modules on nontrivial inputs, exercises the degenerate branches,
and prints the axioms of every endpoint.  Import wiring alone is not
mathematical completion evidence. -/
set_option autoImplicit false

namespace Tests.RapidMixingPetzRegression

open Matrix
open scoped Classical BigOperators ComplexOrder

/-- **A nontrivial influence profile**: `η(r) = 2^{-r}`, corresponding to an
open chain of finite interaction range. -/
noncomputable def decayProfile : InfluenceProfile where
  eta r := (1 / 2 : ℝ) ^ r
  nonneg _ := by positivity

/-- **The degenerate influence profile**: `η ≡ 0`, i.e. no external influence. -/
noncomputable def zeroProfile : InfluenceProfile where
  eta _ := 0
  nonneg _ := by positivity

/-! ## Consumers: the block length and the site update rates of the periodic chain -/

/-- **The block length is strictly larger than `a_η`**. -/
theorem s4_ell_star_gt_a_eta : (aEta decayProfile : ℝ) < (ellStar decayProfile : ℕ) :=
  ellStar_gt_aEta decayProfile

/-- **The block length of the degenerate profile is still positive**. -/
theorem s4_zero_profile_ell_star_pos : 0 < ellStar zeroProfile :=
  ellStar_pos zeroProfile

/-- **The gap at the block length is positive**. -/
theorem s4_ell_star_gamma_pos : 0 < gammaOf decayProfile (ellStar decayProfile) :=
  ellStar_gamma_pos decayProfile

/-- **Endpoint**: the block length depends only on the fixed model, and at that
length the site update rate of the periodic chain is 1. -/
theorem positive_decay_threshold :
    (aEta decayProfile : ℝ) < (ellStar decayProfile : ℕ) ∧
      0 < ellStar decayProfile ∧
      0 < gammaOf decayProfile (ellStar decayProfile) ∧
      (gammaOf decayProfile (ellStar decayProfile)
        = 1 - aEta decayProfile / (ellStar decayProfile : ℝ)) ∧
      (aEta decayProfile = 2 * ∑' r : ℕ, decayProfile.eta (r + 1)) ∧
      (∀ n : ℕ, ellStar decayProfile < n → ∀ i : ℕ, i < n →
        siteUpdateRate n (ellStar decayProfile) i = 1) :=
  clause3_endpoint decayProfile

/-- **A concrete periodic-chain site update rate** (`n = 8`, `ℓ = 3`). -/
theorem s4_site_update_rate_one :
    siteUpdateRate 8 3 5 = 1 :=
  siteUpdateRate_eq_one (n := 8) (ℓ := 3) (by omega) (by omega) (by omega) 5

/-! ## Consumers: the simulation cost ledger -/

/-- **The cost ledger, counted entry by entry**. -/
theorem petz_resource_ledger (blocks angleGates classicalBits : ℕ) :
    (petzCostLedger blocks angleGates classicalBits).blockUpdates = blocks ∧
      (petzCostLedger blocks angleGates classicalBits).statePreparations = blocks ∧
      (petzCostLedger blocks angleGates classicalBits).inversePreparations = blocks ∧
      (petzCostLedger blocks angleGates classicalBits).angleGates
        = blocks * angleGates ∧
      (petzCostLedger blocks angleGates classicalBits).classicalBits
        = blocks * classicalBits :=
  clause4_endpoint blocks angleGates classicalBits

/-- **Degenerate branch**: zero block updates consume no resources. -/
theorem s4_cost_ledger_zero :
    (petzCostLedger 0 3 5).blockUpdates = 0 ∧
      (petzCostLedger 0 3 5).angleGates = 0 ∧
      (petzCostLedger 0 3 5).classicalBits = 0 :=
  ⟨rfl, rfl, rfl⟩

/-! ## Consumers: the channel and the preparation -/

/-- **The heat bath is a fixed point on the Gibbs state** (a two-site instance
of local dimension 2 with `H = 0`). -/
theorem s4_heat_bath_stationary {n ℓ d : ℕ} (c : PetzCut n ℓ) (σ : Operator (d ^ n))
    (hσ : σ.PosSemidef)
    (hσA : (PartialTrace (Matrix.reindex (c.matrixEquiv (d := d)) (c.matrixEquiv (d := d)) σ)).PosDef) :
    petzHeatBath c σ σ = σ :=
  petzHeatBath_stationary c σ hσ hσA

/-- **The marginal mass of the washed sites is reset**. -/
theorem s4_marginal_reset {n ℓ d : ℕ} (c : PetzCut n ℓ) (k : ℝ) (hk : 0 < k) (hd : 0 < d)
    (σ : Operator (d ^ n)) (i : Fin n) (out : Fin d) :
    siteMarginalMass (petzHeatBath c (((k : ℝ) : ℂ) • (1 : Operator (d ^ n))) σ) i out
      = if (∃ j : Fin ℓ, c.siteSplit i = Sum.inr j) then
          (1 / (d : ℝ)) * (Matrix.trace σ).re
        else siteMarginalMass σ i out :=
  siteMarginalMass_petzHeatBath_smul_one c k hk hd σ i out

/-! ## Consumers: open boundaries -/

/-- **Endpoint**: the site update rates of the open chain and the same
positive gap. -/
theorem open_site_rates_and_positive_gap (n : ℕ) :
    (∀ i : ℕ, 1 ≤ i → i ≤ n → openSiteUpdateRate n (ellStar decayProfile) i = 1) ∧
      (0 < gammaOf decayProfile (ellStar decayProfile)) ∧
      (gammaOf decayProfile (ellStar decayProfile)
        = 1 - aEta decayProfile / (ellStar decayProfile : ℝ)) ∧
      (aEta decayProfile = 2 * ∑' r : ℕ, decayProfile.eta (r + 1)) :=
  clause6_endpoint decayProfile n

/-! ## Consumers: the matching lower bound -/

/-- **Endpoint**: the lower-bound constant depends only on the block length and
the local dimension. -/
theorem lower_bound_at_three_sites :
    lowerBoundConst (ellStar decayProfile) 3
        = (1 / 2 : ℝ) * Real.log (16 * (ellStar decayProfile : ℝ) / (3 * (1 - 1 / 3) ^ 2)) ∧
      (1 ≤ ellStar decayProfile) ∧
      (0 < gammaOf decayProfile (ellStar decayProfile)) :=
  clause7_endpoint decayProfile 3

/-- **The lower-bound constant is independent of `n` and `ε`** (it depends only
on `ℓ`, `d`). -/
theorem s4_lower_bound_const_independent (ℓ d : ℕ) :
    lowerBoundConst ℓ d = (1 / 2 : ℝ) * Real.log (16 * (ℓ : ℝ) / (3 * (1 - 1 / (d : ℝ)) ^ 2)) :=
  rfl

#print axioms Qatlib.Papers.SpinChainMix26.RapidMixing.NEXT.clause3_endpoint
#print axioms Qatlib.Papers.SpinChainMix26.RapidMixing.NEXT.clause4_endpoint
#print axioms Qatlib.Papers.SpinChainMix26.RapidMixing.NEXT.clause5_endpoint
#print axioms Qatlib.Papers.SpinChainMix26.RapidMixing.NEXT.clause6_endpoint
#print axioms Qatlib.Papers.SpinChainMix26.RapidMixing.NEXT.clause7_endpoint

end Tests.RapidMixingPetzRegression
