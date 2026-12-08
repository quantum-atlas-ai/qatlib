/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.BuresRank16.MainResults.RankChange

set_option autoImplicit false
set_option warningAsError true

open Filter Qatlib.Papers.BuresRank16.MainResults
open Qatlib.Foundations.PureStateMath (IsDensityOperator)
open Qatlib.Concepts.MixedFidelity.FidelityMetric (Froot)
open scoped Topology

example (t : ℝ) : IsDensityOperator (purityDensity t) :=
  purity_density_isDensity t

example : (purityDensity 0).rank = 1 ∧ spectralQFI 0 = 0 :=
  ⟨purity_density_zero_rank, spectral_qfi_zero⟩

example : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), (purityDensity t).rank = 2 :=
  purity_density_eventually_rank_two

example (t : ℝ) : Froot (purityDensity 0) (purityDensity t) = |Real.cos t| :=
  root_fidelity_zero t

example : IsSLD 0 0 ∧ sldInformation 0 0 = 0 :=
  ⟨zero_is_sld, zero_sld_information⟩

example (L : Qatlib.Foundations.PureStateMath.Operator 2) (h : IsSLD 0 L) :
    sldInformation 0 L = 0 :=
  sld_information_zero h

example : Tendsto buresQuotient (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
  bures_quotient_tendsto

example : spectralQFI 0 = 0 ∧
    Tendsto (fun t : ℝ => 4 * buresQuotient t) (𝓝[≠] (0 : ℝ)) (𝓝 (4 : ℝ)) :=
  rank_change_endpoint
