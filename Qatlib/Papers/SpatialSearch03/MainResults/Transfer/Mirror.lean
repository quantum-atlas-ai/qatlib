/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Transfer.Layers
public import Qatlib.Papers.SpatialSearch03.MainResults.Transfer.BackWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Local implementation of the amplified seed reflection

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

/-- The amplified reflection can use a sequence of local gates with
a precise depth bound, independent of the unknown mark. -/
theorem uniform_layers (n d : ℕ) [NeZero n] :
    ∃ L : List (EdgeLayer n d), L.length = 2*(d*(n-1))+1 ∧
      ∀ v, applyLayers L v = -v + ((2:ℂ)*Inner (Uniform (V n d)) v) • Uniform (V n d) := by
  obtain ⟨K,hk,_,hu⟩ := prepare_local (0 : V n d)
  refine ⟨K.reverse ++ [localSign 0] ++ K,by simp [hk];omega,?_⟩
  intro v
  rw [applyLayers_append,applyLayers_append]
  change applyLayers K ((localSign 0).gate *ᵥ applyLayers K.reverse v) = _
  rw [localSign_apply,layers_linear,hu]
  have hv := layers_inverse K.reverse v
  rw [List.reverse_reverse] at hv
  have hx := layers_inner K (Ket 0) v
  rw [hu,marked_inner] at hx
  rw [hv,← hx]

/-- Action of instruction four using only the disclosed local layers
on the unflagged register and a phase on the flagged register. -/
theorem reflection_layers (n d : ℕ) [NeZero n] :
    ∃ L : List (EdgeLayer n d), L.length = 2*(d*(n-1))+1 ∧
      ∀ (γ t r : ℝ) (w : V n d) (v : SearchSpace n d × SearchSpace n d),
        ExactAmplification.step (prepareWalk γ w t) (uniformSeed n d) (markedProjection w) r 4 v =
          (WithLp.toLp 2 (applyLayers L v.1.ofLp),-v.2) := by
  obtain ⟨L,hl,he⟩ := uniform_layers n d
  refine ⟨L,hl,?_⟩
  intro γ t r w v
  rw [he]
  apply Prod.ext
  · change -v.1 + ((2:ℂ)*inner ℂ (uniformSeed n d) v.1) • uniformSeed n d = _
    rw [searchSpace_inner]
    rfl
  · rfl

end Qatlib.Papers.SpatialSearch03.MainResults.Transfer
