/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Transfer.LayerCharge
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Resonance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# One forward and backward cost certificate at the critical trial time

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
We examine the reverse preparation proposed in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Transfer

open Finset Filter Resolvent Matrix
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n]

open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open Qatlib.Concepts.AmplitudeCore.AmplifyCore.ExactAmplification
open Qatlib.Concepts.AmplitudeCore.AmplifyCore.zoo_amplitude_amplification_known_a_exact
open scoped InnerProductSpace

/-- Both exact transfers and the equality of their fully expanded
charges, for a common design and all known target sites. -/
def BothWays (n d : ℕ) [NeZero n] (γ t : ℝ) : Prop :=
  let L := (walkDesign n d γ t).2
  layerCharge n d t (backward L) = layerCharge n d t L ∧
    ∀ w : V n d, ExactReadout γ w t ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ reverseState γ w t = z • (uniformSeed n d,0)

/-- Guaranteed search at arbitrary momentum scale g also gives
exact inverse preparation with the same side-dependent cost. -/
theorem two_way {B D γ g : ℝ} (hn : 4 ≤ n) (hd : 2 ≤ d) (hγ : 0 < γ)
    (hb : 0 ≤ B) (hD : 0 < D) (hg : 1 ≤ g) (h : Guarantee n d γ g B D) :
    ∃ t : ℝ, 0 < t ∧ BothWays n d γ t ∧
      layerCharge n d t (walkDesign n d γ t).2 ≤
        (coherentFactor B D + 6*d*callFactor B D)*Real.sqrt ((n:ℝ)^d)*g := by
  obtain ⟨t,ht,_,_,ha,hc,hu⟩ := h.amplify hb hD hg
  have hp (w : V n d) : 0 < success γ w t :=
    sq_pos_of_pos ((inv_pos.mpr (scale_pos n d)).trans_le (signal_floor γ w hγ t))
  have hs := sparse_lattice_size hn (show 0 < d by omega)
  refine ⟨t,ht,⟨layerCharge_backward _ _ _ _,?_⟩,?_⟩
  · exact fun w => ⟨ha w,exact_reverse w (hp w) (success_strict γ w t hs)⟩
  · exact layer_upper hd (callFactor_pos hb hD) hg (hp 0) hc hu

/-- An explicit volume-independent constant at the finite critical
coupling in every dimension above four. -/
theorem high_two_way (hd : 4 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∃ γ t : ℝ, γ = ThetaSums.latSum1 n d ∧ 0 < t ∧ BothWays n d γ t ∧
        layerCharge n d t (walkDesign n d γ t).2 ≤ C*Real.sqrt ((n:ℝ)^d) := by
  obtain ⟨N,h⟩ := high_dimension d hd
  have hD := zero_lt_one.trans_le (bound_ge d)
  have hp := callFactor_pos (le_refl (0:ℝ)) hD
  have hc : 0 < coherentFactor 0 (bound d) := by unfold coherentFactor; positivity
  refine ⟨coherentFactor 0 (bound d) + 6*d*callFactor 0 (bound d),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 4] with n hn hx
  intro inst
  obtain ⟨hγ,hg⟩ := h n hn
  obtain ⟨t,ht,hb,hu⟩ := two_way hx (by omega) hγ (le_refl _) hD (le_refl _) hg
  rw [mul_one] at hu
  exact ⟨_,t,rfl,ht,hb,hu⟩

/-- At the dimension-four finite center, accounting for local
implementation of the reflection preserves the coherent O(√N ln N)
charge in both directions. -/
theorem four_two_way :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∃ γ t : ℝ, γ = ThetaSums.latSum1 n 4 ∧ 0 < t ∧ BothWays n 4 γ t ∧
        layerCharge n 4 t (walkDesign n 4 γ t).2 ≤
          C*Real.sqrt ((n:ℝ)^4)*Real.log ((n:ℝ)^4) := by
  obtain ⟨N,h⟩ := marginal_finite_center 0 le_rfl
  have hD := zero_lt_one.trans_le (bound_ge 4)
  have hp := callFactor_pos (le_refl (0:ℝ)) hD
  have hc : 0 < coherentFactor 0 (bound 4) := by unfold coherentFactor; positivity
  have hlim : Tendsto (fun n : ℕ => Real.log ((n:ℝ)^4)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  refine ⟨coherentFactor 0 (bound 4) + 6*(↑(4:ℕ):ℝ)*callFactor 0 (bound 4),
    by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 4,
    hlim.eventually (eventually_ge_atTop 1)] with n hn hx hl
  intro inst
  have hg := h n hn (ThetaSums.latSum1 n 4) (by simp [Near])
  rw [zero_mul] at hg
  have hγ := latSum1_pos (show 1 < n by omega) (by decide : 0 < 4)
  obtain ⟨t,ht,hb,hu⟩ := two_way hx (by decide) hγ (le_refl _) hD hl hg
  exact ⟨_,t,rfl,ht,hb,hu⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Transfer
