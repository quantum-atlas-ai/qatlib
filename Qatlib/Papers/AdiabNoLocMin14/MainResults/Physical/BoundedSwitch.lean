/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.ScaleLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The size-only smooth runtime in the bounded-energy regime

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


namespace Runtime

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
open scoped Matrix.Norms.L2Operator
variable {T ε g M : ℝ}

namespace Smooth

open Qatlib.Papers.SwitchAdiab12.MainResults.Interpolation

/-- The constant depends only on the fixed degree and potential-range bound. -/
def coefficient (M : ℝ) := factor*(432*M^4)^2*3^12

/-- Corrected form of (88). A single size threshold and a single coefficient work
uniformly for every admissible graph with the stated degree and range caps.
The tolerance is an error in the final measurement probability. -/
theorem bounded (M : ℝ) (hm : 1 ≤ M) (he : 0 < ε) :
    0 < coefficient M ∧ ∃ n₀ : ℕ,
      ∀ {U : Type} [Fintype U] [DecidableEq U] [Nontrivial U]
        (H : SimpleGraph U) [DecidableRel H.Adj] (D : U → ℝ) (v : U),
        H.Connected → AtLeast D v 1 → (H.maxDegree:ℝ) ≤ M → width D ≤ M →
        (∀ r ∈ Ico (0:ℝ) 1, PeakedAt H D r) → n₀ ≤ Fintype.card U →
        ∀ T : ℝ, coefficient M*(Fintype.card U:ℝ)^4*Real.log (Fintype.card U)^(12:ℕ) ≤ T →
          1-ε ≤ success H D profile T v := by
  have hp := factor_pos
  have hu : 0 < M := by linarith
  obtain ⟨r,hr⟩ := cutoff he
  obtain ⟨n₀,hn⟩ := exists_nat_gt (max (432*M^4) r)
  refine ⟨by unfold coefficient; positivity,n₀,?_⟩
  intro U _ _ _ H _ D v hc hx hd hw hs hsize T ht
  obtain ⟨h1,h2,h3⟩ := size_bounds hc hx hd hw
  have hv : max (432*M^4) r ≤ (Fintype.card U:ℝ) :=
    hn.le.trans (by exact_mod_cast hsize)
  have hN : 1 ≤ (Fintype.card U:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := U)).le
  have hprice := uniform_price hN ((le_max_left _ _).trans hv) h1 h2 h3
  have herr := hr _ (((le_max_right _ _).trans hv).trans h2)
  exact (sub_le_sub_left herr.le _).trans (corrected hc hx hs (hprice.trans ht))

end Smooth

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
