/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.FixedPair
public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.EdgeLimit
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Averaging over all choices of the marked bond

The sum of identical two-vertex expressions produces the exact
factor n(n−1)/2 for the energy insertion.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


open Definitions Message

variable {p : ℕ}

variable (β γ : Fin p → ℝ) (g r : ℝ → ℂ)

/-- The readout on the two middle spins of a pair. -/
def rootSpin (a b : Bits p) := zz (a (middle p)) (b (middle p))

theorem rootSpin_comm (a b : Bits p) : rootSpin a b = rootSpin b a := zz_comm _ _

theorem pair_reduction {n : ℕ} (e : Bond (n+2)) :
    pairSum (interaction γ g) (interaction γ r) rootSpin (f β) e =
      marked β γ (n+2) g r := by
  rw [common_value (interaction_comm γ g) (interaction_comm γ r) rootSpin_comm _ e,
    first_value,marked,Nat.add_sub_cancel]
  have he : histories p p = Finset.univ :=
    Finset.filter_true_of_mem fun a _ => depth_bound a
  simp only [Z,he]
  rfl

/-- Sum the averaged marked edge terms with the energy per spin normalization. -/
theorem total_reduction {n : ℕ} (hn : 2 ≤ n) :
    (∑ e : Bond n, pairSum (interaction γ g) (interaction γ r) rootSpin (f β) e) /
        (n:ℂ)^2 = energyDensity β γ n g r := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm] at hl
  subst n
  simp only [pair_reduction,Finset.sum_const,Finset.card_univ,bond_count,
    nsmul_eq_mul,energyDensity]
  ring

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
