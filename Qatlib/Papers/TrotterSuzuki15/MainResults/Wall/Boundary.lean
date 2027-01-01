/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Window
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A physical pulse exits the common algebraic domain
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
open scoped Real
variable {u : Test δ} {a b : ℝ} {z : Ambient}

/-- One concrete reset location to the right of the positive peak. -/
theorem reset_point (hd : 0 < δ) : detector δ (Real.sqrt (1+δ)) = 0 := by
  apply reset.mpr
  refine ⟨1,?_⟩
  rw [cell,bowl,Real.sq_sqrt (by positivity),Int.cast_one]
  field_simp
  ring

/-- The unshifted packet has nonzero value at its center. -/
theorem nonzero_center (hd : 0 < δ) : localPacket hd 1 ≠ 0 := by
  rw [localPacket,translation_eval,add_neg_cancel,compress,real_eval,pull_apply,mul_zero,
    input,real_eval,seed_one,mul_one]
  have hn := seed_positive
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (Complex.ofReal_ne_zero.mpr (by positivity))

/-- The common domain is stable under the Lie operations,
yet the forward unitary can move a test packet across a reset.
This identifies precisely why the invariant-flow theorem cannot
be applied to this particular domain. -/
theorem leaves (hd : 0 < δ) (hb : δ ≤ 1) :
    ∃ (s : ℝ) (w : Test δ), right s (includeTest δ w) ∉ Set.range (includeTest δ) := by
  let x := Real.sqrt (1+δ)
  refine ⟨1-x,start hd hb,?_⟩
  rintro ⟨v,hv⟩
  change (v.val : Ambient) = extend (translation (1-x)) (localPacket hd : Ambient) at hv
  rw [extend_coe] at hv
  have he := Completion.coe_injective Packet hv
  have hz := (v.property x (reset_point hd)).self_of_nhds
  rw [he,translation_eval,show x+(1-x) = 1 by ring] at hz
  exact nonzero_center hd hz

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
