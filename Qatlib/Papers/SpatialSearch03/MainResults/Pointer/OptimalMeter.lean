/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Pointer.Necessity
public import Qatlib.Papers.SpatialSearch03.MainResults.Pointer.JointGuarantee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Sharp ancillary dimension in a coherent realization of the pointer channel

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
We realize the proposed measurements in section V with the digital pointer of
[arXiv:quant-ph/0204013](https://arxiv.org/abs/quant-ph/0204013), equations (5) through (11).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Pointer

open Finset Filter Resolvent Matrix
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate Kronecker

variable {d n : ℕ} [NeZero n]

open Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
  (inner_smul_state inner_smul_left_state inner_conj_state inner_add_state inner_sub_state
    inner_mulVec_adjoint hamiltonianEvolution_conjTranspose hamiltonianEvolution_eigenvector
    spectral_weights_sum rankOneProjector rankOneProjector_mulVec)
open Qatlib.Foundations.PureStateMath.PolymorphicPartialTrace

/-- The achieved output can be purified in two ancillary dimensions
and no purification in a smaller nonempty register exists. -/
def NeedsQubit (γ : ℝ) (w : V n d) (τ : ℝ) : Prop :=
  let ρ := reduced γ w τ (Uniform (V n d))
  (∃ v : QState (V n d × Bool), Normalized v ∧ partialTraceRight (rankOneProjector v) = ρ) ∧
  ∀ (A : Type) [Fintype A] [Nonempty A] (u : QState (V n d × A)),
    partialTraceRight (rankOneProjector u) = ρ → 2 ≤ Fintype.card A

/-- The lower bound is attained by the actual digital pointer. -/
theorem needs_qubit (γ : ℝ) (w : V n d) (τ : ℝ)
    (h : ((n:ℝ)^d)⁻¹ < outcome γ w τ w) : NeedsQubit γ w τ := by
  refine ⟨⟨coupled γ w τ (Uniform (V n d)),?_,rfl⟩,?_⟩
  · exact coupled_normalized γ w τ (normalized_uniform
      (by rw [volume];exact pow_pos (NeZero.pos n) _))
  · intro A inst ne u he
    exact pointer_necessary γ w τ h u he

/-- The nontrivial auxiliary dimension is needed on the successful
lattice family itself. This compares pure-state dilations reproducing
the entire reduced output, beyond its position probabilities alone. -/
theorem optimal_pointer (hd : 4 < d) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∃ γ τ : ℝ, γ = ThetaSums.latSum1 n d ∧ 0 < γ ∧ 0 < τ ∧
        τ ≤ C*Real.sqrt ((n:ℝ)^d) ∧ ∀ w : V n d,
          p ≤ outcome γ w τ w ∧ p ≤ idealOutcome γ w w ∧ NeedsQubit γ w τ := by
  obtain ⟨p,C,hp,hc,hh⟩ := measurement_search hd
  have hd' : 0 < d := by omega
  have hlim : Tendsto (fun n : ℕ => ((n:ℝ)^d)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop hd'.ne').comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  refine ⟨p,C,hp,hc,?_⟩
  filter_upwards [hh,hlim.eventually (gt_mem_nhds hp)] with n hn hnp
  intro inst
  obtain ⟨γ,τ,hg,hγ,ht,hu,_,hs⟩ := hn
  refine ⟨γ,τ,hg,hγ,ht,hu,?_⟩
  intro w
  obtain ⟨h1,h2,_⟩ := hs w
  exact ⟨h1,h2,needs_qubit γ w τ (hnp.trans_le h1)⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Pointer
