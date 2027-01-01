/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Orbit
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Reverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The full-domain sum satisfies the weak infinitesimal relation
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
variable {w u : Test δ} {a b : ℝ}
variable {U V : ℝ → Gate Ambient}
variable {z x₁ x₂ y₁ y₂ v₁ v₂ : Ambient} {A : Operator (Test δ)}

/-- The actual graph of a group generator, as a strong
derivative on the ambient space. -/
def Velocity (U : ℝ → Gate Ambient) (z v : Ambient) :=
  HasDerivAt (fun t => U t z) v 0

/-- The adjoint relation of the sum on all common test packets. -/
def WeakSum (δ : ℝ) (z v : Ambient) :=
  ∀ w : Test δ, inner ℂ (includeTest δ (fieldOp δ w)) z + inner ℂ (includeTest δ w) v = 0

/-- Differentiating the pairing against each common-domain
test is valid for every input in a physical generator domain. -/
theorem weak_pair (h : Realizes A U) (hv : Velocity U z v₁) (w : Test δ) :
    inner ℂ (includeTest δ (A w)) z + inner ℂ (includeTest δ w) v₁ = 0 := by
  have hx := (h.2.2.2 w).inner ℂ hv
  simp only [h.2.1,LinearIsometryEquiv.inner_map_map] at hx
  rw [add_comm]
  exact hx.unique (hasDerivAt_const 0 _)

/-- The algebraic sum on the intersection of the full domains
satisfies the weak relation on the common test packets. -/
theorem intersection_weak (hd : 0 < δ)
    (h₁ : Velocity right z v₁) (h₂ : Velocity (left hd) z v₂) : WeakSum δ z (v₁+v₂) := by
  intro w
  have hf := weak_pair (right_realizes δ) h₁ w
  have hg := weak_pair (left_realizes hd) h₂ w
  rw [← sum δ,LinearMap.add_apply,map_add,inner_add_left,inner_add_right]
  rw [add_add_add_comm,hf,hg,add_zero]

/-- Moving the unitary target to the test vector reverses time. -/
theorem target_move (w : Test δ) (t : ℝ) (z : Ambient) :
    inner ℂ (includeTest δ w) (target t z) =
      inner ℂ (includeTest δ (orbit w (-t))) z := by
  have ht := target_realizes δ
  rw [← (target (-t)).inner_map_map (includeTest δ w) (target t z),← ht.2.2.1,
    neg_add_cancel,ht.2.1]
  change inner ℂ (target (-t) (w.val : Ambient)) z = _
  rw [target_test]
  rfl

/-- Strong differentiation of the test vector at reverse time. -/
theorem test_velocity (w : Test δ) (t : ℝ) :
    HasDerivAt (fun s => includeTest δ (orbit w (-s)))
      (-includeTest δ (fieldOp δ (orbit w (-t)))) t := by
  let F := scalarFlow id contDiff_id
  have hh := F.velocity w.val (-t)
  rw [← F.commutes] at hh
  have hs := hh.scomp t (hasDerivAt_id' t).neg
  simp only [neg_smul,one_smul] at hs
  have he := (Completion.toComplL : Packet →L[ℝ] Ambient).hasFDerivAt.comp_hasDerivAt _ hs
  rw [map_neg] at he
  exact he

/-- A weak generator pair differentiates every scalar matrix
coefficient of the target along the entire time axis. -/
theorem weak_motion (h : WeakSum δ z v₁) (w : Test δ) (t : ℝ) :
    HasDerivAt (fun s => inner ℂ (includeTest δ w) (target s z))
      (inner ℂ (includeTest δ w) (target t v₁)) t := by
  have he := (test_velocity w t).inner ℂ (hasDerivAt_const t z)
  rw [inner_zero_right,zero_add,inner_neg_left,eq_neg_of_add_eq_zero_left (h _),neg_neg] at he
  simpa only [target_move] using! he

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
