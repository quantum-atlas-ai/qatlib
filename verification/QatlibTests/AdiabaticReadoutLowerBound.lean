/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LocAdiabSrch01.MainResults.ReadoutLowerBound

/-!
# Adiabatic runtime consumer

Instantiates the readout lower bound with the negative marked projector in the source.
-/

set_option warningAsError true

open scoped InnerProductSpace

namespace QatlibTests.AdiabaticReadoutLowerBound

open Qatlib.Concepts.QueryComplexity.ContinuousAdv
open Qatlib.Papers.LocAdiabSrch01.MainResults

/-- The signed source search term `-s |m⟩⟨m|` admits the runtime bound from Born readout. -/
theorem negative_search_term {ι V : Type} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : OrthonormalBasis ι ℂ V) (s : ℝ → ℝ) (HD : ℝ → V → V)
    (hHD : ∀ t x y, ⟪HD t x, y⟫_ℂ = ⟪x, HD t y⟫_ℂ)
    (ψ : ι → ℝ → V) (ψ0 : V)
    (hψ : ∀ m t, HasDerivAt (ψ m)
      ((-Complex.I) • (rankOneAction b (-s t) m (ψ m t) + HD t (ψ m t))) t)
    (hnorm : ∀ m t, ‖ψ m t‖ = 1)
    (hs : ∀ t, 0 ≤ s t) (hs1 : ∀ t, s t ≤ 1) (hinit : ∀ m, ψ m 0 = ψ0)
    {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hread : ∀ m, 1 - δ ≤ ‖⟪b m, ψ m T⟫_ℂ‖ ^ 2) :
    (1 - 4 * δ) * ((Fintype.card ι : ℝ) - 1) / (4 * Real.sqrt (Fintype.card ι)) ≤ T :=
  runtime_lower_bound_of_readout b (fun t => -s t) HD hHD ψ ψ0 hψ hnorm
    (fun t => by simpa only [abs_neg, abs_of_nonneg (hs t)] using hs1 t) hinit hT hδ hread

end QatlibTests.AdiabaticReadoutLowerBound
