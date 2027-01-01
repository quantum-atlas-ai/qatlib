/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LocalPreparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Local reversible preparation and the reflection about the uniform seed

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

open Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
  (inner_mulVec_adjoint)

/-- Each local layer used for preparation is its own inverse. -/
theorem edge_inverse (L : EdgeLayer n d) (v : QState (V n d)) :
    L.gate *ᵥ (L.gate *ᵥ v) = v := by
  have he : L.gateᴴ * L.gate = 1 := mem_unitaryGroup_iff'.mp L.unitary
  rw [L.hermitian] at he
  rw [mulVec_mulVec,he,one_mulVec]

/-- Reversing a list of the original nearest-neighbor layers inverts
the corresponding product on every vector. -/
theorem layers_inverse (L : List (EdgeLayer n d)) (v : QState (V n d)) :
    applyLayers L.reverse (applyLayers L v) = v := by
  induction L generalizing v with
  | nil => rfl
  | cons h L ih =>
    rw [List.reverse_cons,applyLayers_append]
    change h.gate *ᵥ applyLayers L.reverse (applyLayers L (h.gate *ᵥ v)) = _
    rw [ih,edge_inverse]

/-- The adjoint of the same schedule is obtained in reverse order. -/
theorem layers_inner (L : List (EdgeLayer n d)) (u v : QState (V n d)) :
    Inner (applyLayers L u) v = Inner u (applyLayers L.reverse v) := by
  induction L generalizing u with
  | nil => rfl
  | cons h L ih =>
    rw [List.reverse_cons,applyLayers_append]
    change Inner (applyLayers L (h.gate *ᵥ u)) v =
      Inner u (h.gate *ᵥ applyLayers L.reverse v)
    rw [ih,inner_mulVec_adjoint,h.hermitian]

/-- Linearity of the preparation layers in the combination needed
for the reflection. -/
theorem layers_linear (L : List (EdgeLayer n d)) (u v : QState (V n d)) (a : ℂ) :
    applyLayers L (-u + a • v) = -applyLayers L u + a • applyLayers L v := by
  induction L generalizing u v with
  | nil => rfl
  | cons h L ih =>
    change applyLayers L (h.gate *ᵥ (-u+a • v)) = _
    rw [mulVec_add,mulVec_neg,mulVec_smul,ih]
    rfl

/-- The single diagonal layer reflecting about a known site. -/
def localSign (z : V n d) : EdgeLayer n d where
  mate := id
  stay := fun i => if i = z then 1 else -1
  move := fun _ => 0
  flip := fun _ => rfl
  adjacent := fun _ => Or.inl rfl
  common := fun _ => rfl
  cancel := fun _ => zero_mul _
  unit := fun i => by split <;> norm_num

/-- The sign layer fixes its distinguished site and negates all others. -/
theorem localSign_apply (z : V n d) (v : QState (V n d)) :
    (localSign z).gate *ᵥ v = -v + ((2:ℂ)*v z) • Ket z := by
  funext x
  rw [EdgeLayer.action]
  by_cases h : x = z
  · subst x
    simp [localSign]
    ring
  · simp [localSign,h,Qatlib.Foundations.PureStateMath.Ket]

end Qatlib.Papers.SpatialSearch03.MainResults.Transfer
