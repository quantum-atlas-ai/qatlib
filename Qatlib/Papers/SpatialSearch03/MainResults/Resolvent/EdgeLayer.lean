/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Stencil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Parallel unitary updates on disjoint nearest-neighbor edges

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


/-- One spatial layer. Each vertex is fixed or paired with a cyclic nearest
neighbor. Pairs are disjoint by involutivity. -/
structure EdgeLayer (n d : ℕ) [NeZero n] where
  mate : V n d → V n d
  stay : V n d → ℝ
  move : V n d → ℝ
  flip : Function.Involutive mate
  adjacent : ∀ x, mate x = x ∨
    ∃ i : Fin d, mate x = x + step n i ∨ mate x = x - step n i
  common : ∀ x, move (mate x) = move x
  cancel : ∀ x, move x * (stay x + stay (mate x)) = 0
  unit : ∀ x, stay x ^ 2 + move x ^ 2 = 1

namespace EdgeLayer
variable (L : EdgeLayer n d)

/-- The same N-dimensional state space is used during preparation. -/
def gate : Matrix (V n d) (V n d) ℂ :=
  .of fun x y => (if x = y then (L.stay x : ℂ) else 0) +
    (if L.mate x = y then (L.move x : ℂ) else 0)

theorem action (ψ : QState (V n d)) (x : V n d) :
    (L.gate *ᵥ ψ) x = L.stay x * ψ x + L.move x * ψ (L.mate x) := by
  simp [gate,mulVec,dotProduct,add_mul,ite_mul,sum_add_distrib]

theorem hermitian : L.gateᴴ = L.gate := by
  ext x y
  rw [conjTranspose_apply,gate,of_apply,of_apply]
  simp only [star_add,apply_ite star,Complex.star_def,Complex.conj_ofReal,map_zero]
  congr 1
  · by_cases h : x = y
    · subst y;rfl
    · simp [h,Ne.symm h]
  · have h : L.mate y = x ↔ L.mate x = y := by
      constructor
      · rintro rfl;exact L.flip y
      · rintro rfl;exact L.flip x
    by_cases he : L.mate x = y
    · subst y
      simp [L.flip x,L.common x]
    · simp [he,mt h.mp he]

theorem unitary : L.gate ∈ unitaryGroup (V n d) ℂ := by
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose,L.hermitian]
  apply Matrix.mulVec_injective
  funext ψ x
  rw [← mulVec_mulVec,L.action,L.action,L.action,L.flip x,L.common,one_mulVec]
  have hu : (L.stay x:ℂ)^2 + (L.move x:ℂ)^2 = 1 := by exact_mod_cast L.unit x
  have hc : (L.move x:ℂ) * ((L.stay x:ℂ) + L.stay (L.mate x)) = 0 := by
    exact_mod_cast L.cancel x
  linear_combination ψ x * hu + ψ (L.mate x) * hc

/-- No nonzero gate entry connects nonadjacent, distinct sites. -/
theorem local_support {x y : V n d} (he : L.gate x y ≠ 0) :
    y = x ∨ ∃ i : Fin d, y = x + step n i ∨ y = x - step n i := by
  by_cases h : x = y
  · exact .inl h.symm
  have hm : L.mate x = y := by
    by_contra ht
    exact he (by simp [gate,h,ht])
  rw [← hm]
  exact L.adjacent x

end EdgeLayer

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
