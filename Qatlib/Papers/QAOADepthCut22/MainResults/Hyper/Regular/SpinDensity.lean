/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.Overlap
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.JointScore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Translating the signed energy convention of the coupled gap

Reference [31] uses a signed sum per site. The sign at one clause
here absorbs the leading minus and all its literal signs. The
satisfaction fraction of Eq. (8.1) includes a constant half, so
a multiplicative energy cutoff applies only after centering.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular

open Sampling

variable {V E : Type} [Fintype V] [Fintype E] {k D : ℕ}

/-- Signed interaction energy per site before the circuit scaling
by the square root of D. -/
def spinDensity (H : E → Finset V) (J : E → Bool) (x : V → Bool) :=
  (∑ e, signedSpin H J e x) / Fintype.card V

/-- Multiply a coefficient in Eq. (8.4) by this factor to express
the same threshold in the energy-per-site convention. -/
def densityScale (k D : ℕ) := 2 * (((D:ℝ)+1)/((k:ℝ)+1)) * scale k D

/-- Both changes of scale preserve the direction of an inequality. -/
theorem densityScale_pos (k : ℕ) (hD : 0 < D) : 0 < densityScale k D := by
  unfold densityScale scale
  positivity

variable [DecidableEq V] {H : E → Finset V}

private theorem incidence_count (hu : uniform H k) (hd : regular H D) :
    (Fintype.card E : ℝ) = (((D:ℝ)+1)/((k:ℝ)+1)) * Fintype.card V := by
  have h : (∑ e, (H e).card) = ∑ v, (starAt H v).card := by
    calc
      _ = ∑ e, ∑ v : V, if v ∈ H e then 1 else 0 := by simp
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [starAt,Finset.sum_boole,Nat.cast_id]
  simp only [hu _,hd _,Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  have h' : (Fintype.card E : ℝ) * ((k:ℝ)+1) = (Fintype.card V : ℝ) * ((D:ℝ)+1) := by
    exact_mod_cast h
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity),h',mul_comm]

variable [Nonempty V] (J : E → Bool)

/-- Removing the constant part of the score gives exactly the
signed energy threshold in units per vertex. -/
theorem high_density (hu : uniform H k) (hd : regular H D) (B : ℝ) (x : V → Bool) :
    x ∈ high H J (target k D B) ↔ B * densityScale k D ≤ spinDensity H J x := by
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mem_high,spinDensity,le_div_iff₀ hn,score,← Finset.sum_div,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,incidence_count hu hd]
  unfold densityScale target
  constructor <;> intro h <;> linarith

/-- Energy threshold θ, expressed in the clause-count convention. -/
theorem high_energy (hu : uniform H k) (hd : regular H D) (hD : 0 < D)
    (θ : ℝ) (x : V → Bool) :
    x ∈ high H J (target k D (θ / densityScale k D)) ↔ θ ≤ spinDensity H J x := by
  rw [high_density J hu hd,div_mul_cancel₀ _ (densityScale_pos k hD).ne']

/-- The type of two-replica upper bound used for the independent
endpoint in reference [31] suffices for the low-overlap premise. -/
theorem endpoint_of_pair_bound {H' : E → Finset V} (J' : E → Bool)
    (hu : uniform H k) (hd : regular H D) (hu' : uniform H' k) (hd' : regular H' D)
    (hD : 0 < D) {a θ : ℝ}
    (h : ∀ x y, a ≤ overlap x y → spinDensity H J x + spinDensity H' J' y < 2 * θ) :
    ∀ x ∈ high H J (target k D (θ / densityScale k D)),
    ∀ y ∈ high H' J' (target k D (θ / densityScale k D)), overlap x y ≤ a := by
  intro x hx y hy
  apply le_of_not_gt
  intro hxy
  have hs := h x y hxy.le
  apply hs.not_ge
  rw [two_mul]
  exact add_le_add ((high_energy J hu hd hD θ x).mp hx) ((high_energy J' hu' hd' hD θ y).mp hy)

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular
