/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.AnnealingDNN15.MainResults.StrictChainModel
public import Qatlib.Papers.AnnealingDNN15.MainResults.PhysicalSchedule

/-! Independent consumers of the strict Gibbs moment, physical checkerboard
links and reported sampling schedule. -/

@[expose] public section
noncomputable section

namespace QatlibTests.AnnealingRbm

open Qatlib.Papers.AnnealingDNN15.MainResults.RbmEnergy
open Qatlib.Papers.AnnealingDNN15.MainResults.EmbeddedIsing
open Qatlib.Papers.AnnealingDNN15.MainResults
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

/-- The standalone consumer uses the exact accepted-sector formula for the
physical visible and hidden bit product in Eq. (22). -/
theorem accepted_moment {n m l : ℕ} (layout : SpinLayout n m l) (b : Fin n → ℝ) (c : Fin m → ℝ)
    (W : Fin n → Fin m → ℝ) (β J : ℝ) (hβ : 0 < β)
    (hv : ∀ i, ∑ r, layout.visibleSite i r = visibleField b W i)
    (hh : ∀ j, ∑ r, layout.hiddenSite j r = hiddenField c W j) (i : Fin n) (j : Fin m) :
    let A := {z : ChainSample n m l // ChainAligned z}
    @restrictedGibbsExpect A β (fun z => embeddedEnergy layout W β J z.val)
      (@Finset.univ A (Fintype.ofFinite A))
      (fun z => bitVal (z.val.1 i 0) * bitVal (z.val.2 j 0)) =
      modelExpectation 1 (rbmConfigEnergy b c W) (fun x => bitVal (x.1 i) * bitVal (x.2 j)) :=
  strict_visible_hidden_moment layout b c W β J hβ hv hh i j

/-- Both kinds of physical link have opposite gauge masks in the first two
cells along their respective chains. -/
theorem first_cell_links (lane : Fin 4) :
    checkerFlip (side := 2) (0, 0, Sum.inl lane) ≠ checkerFlip (side := 2) (1, 0, Sum.inl lane) ∧
      checkerFlip (side := 2) (0, 0, Sum.inr lane) ≠ checkerFlip (side := 2) (0, 1, Sum.inr lane) :=
  ⟨opposite_vertical_chain_masks 0 1 0 lane (by decide),
   opposite_horizontal_chain_masks 0 0 1 lane (by decide)⟩

/-- Twenty CG-MNIST pretraining rounds on four gauges make 8,000 raw readouts. -/
theorem pretraining_raw_samples (keep : Fin 20 × SampleGauge × Fin 100 → Bool) :
    (Finset.univ.filter (fun z => keep z = true)).card +
      (Finset.univ.filter (fun z => keep z ≠ true)).card = 8000 := by
  simpa using retained_and_rejected_samples 20 keep

end QatlibTests.AnnealingRbm
