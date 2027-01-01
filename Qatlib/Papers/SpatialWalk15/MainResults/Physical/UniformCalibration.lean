/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RegularBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Search on the uniform regular sample with the rate quantified after the mark

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Boundary
open Regular Forest

variable {V : Type} [Fintype V] [DecidableEq V] {G A : SimpleGraph V} {S T U : Finset V}
variable {i u v w x y : V} {k r n m j s l t L : ℕ} {a b c d h p q ε δ : ℝ}
variable {f g y₀ : V → ℝ}


/-- A calibrated procedure for each choice of the single marked vertex. -/
def Tuning (G : SimpleGraph V) (b C : ℝ) :=
  ∀ i, ∃ γ t : ℝ, 0 < γ ∧ Real.sqrt (Fintype.card V) ≤ t ∧
    t ≤ C*Real.sqrt (Fintype.card V) ∧ b ≤ hit G i γ t

/-- Positive uniform-in-mark probability bound after individual calibration.
The constants depend only on the fixed degree. -/
theorem tuning_law (hk : 3 ≤ k) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧
      ∀ f : ℕ → ℕ, Tendsto f atTop atTop → (∀ᶠ m in atTop, Legal k (f m)) →
        Tendsto (fun m => (draw (Fin (f m)) k).real
          {G | ConnectedBand G k (limitRatio k) ∧ Tuning G b C}) atTop (𝓝 1) := by
  obtain ⟨hl,hu⟩ := ratio_range (show 0 < k by omega)
  obtain ⟨b,C,hb,hC,ht⟩ := connected_success hl hu
  refine ⟨b,C,hb,hC,?_⟩
  intro f hf hlegal
  apply probability_one (P := fun _ G => ConnectedBand G k (limitRatio k) ∧ Tuning G b C)
    _ hf hlegal
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (band_law hk)
  filter_upwards [ht] with n hn
  apply draw_mono
  intro G _ hG h
  apply hG
  refine ⟨h,?_⟩
  simpa only [Tuning,Fintype.card_fin] using hn G k h

/-- On the same uniformly sampled graphs, the calibrated statement
holds and the stated bare rate fails. Failure allows any common
starting state and any common square-root clock with fixed prefactor. -/
theorem fixed_degree (hk : 3 ≤ k) (ha : 0 < a) (he : 0 < ε) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧
      ∀ f : ℕ → ℕ, Tendsto f atTop atTop → (∀ᶠ m in atTop, Legal k (f m)) →
        Tendsto (fun m => (draw (Fin (f m)) k).real
          {G | ConnectedBand G k (limitRatio k) ∧ Tuning G b C ∧
            ¬ ByReciprocal G k a ε}) atTop (𝓝 1) := by
  obtain ⟨b,C,hb,hC,ht⟩ := tuning_law hk
  refine ⟨b,C,hb,hC,?_⟩
  intro f hf hl
  have hh := ht f hf hl
  have hu := (reciprocal_failure (k := k) (by omega) ha he).comp hf
  have h₁ := hh.sub hu
  rw [sub_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ hh ?_ ?_
  · filter_upwards [hl] with m hm
    let _ : IsProbabilityMeasure (draw (Fin (f m)) k) := normalized hm
    let S := {G : SimpleGraph (Fin (f m)) | ConnectedBand G k (limitRatio k) ∧ Tuning G b C}
    let D := {G : SimpleGraph (Fin (f m)) | ByReciprocal G k a ε}
    let U := {G : SimpleGraph (Fin (f m)) | ConnectedBand G k (limitRatio k) ∧ Tuning G b C ∧
      ¬ ByReciprocal G k a ε}
    have hs : S ⊆ U ∪ D := by
      rintro G ⟨hg,ht'⟩
      by_cases h : ByReciprocal G k a ε
      · exact Or.inr h
      exact Or.inl ⟨hg,ht',h⟩
    exact sub_le_iff_le_add.mpr ((measureReal_mono hs).trans (measureReal_union_le U D))
  filter_upwards [hl] with m hm
  let _ : IsProbabilityMeasure (draw (Fin (f m)) k) := normalized hm
  exact measureReal_mono fun _ h => ⟨h.1,h.2.1⟩

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
