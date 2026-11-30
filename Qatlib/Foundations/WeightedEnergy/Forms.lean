/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted Laplacian forms

The orientation of an indexed edge only chooses the sign of its voltage drop. Each
edge contributes its weight times the product of the two drops to the Laplacian's
bilinear form, as in [ApersDeWolf23], Section 2.2. The associated energy is its
diagonal, and a cut evaluates that energy on a shore indicator.
-/

open scoped BigOperators

namespace Qatlib.Foundations.WeightedEnergy.Forms

/-- Weighted undirected edges with an arbitrary orientation and nonnegative conductances. -/
structure Network (V E : Type*) where
  tail : E → V
  head : E → V
  weight : E → ℝ
  nonneg : ∀ e, 0 ≤ weight e

variable {V E : Type*} [Fintype E]

/-- The oriented drop of a potential across an edge. -/
noncomputable def Network.drop (G : Network V E) (x : V → ℝ) (e : E) : ℝ :=
  x (G.tail e) - x (G.head e)

/-- The bilinear form of the incidence-factorized Laplacian. -/
noncomputable def Network.form (G : Network V E) (x y : V → ℝ) : ℝ :=
  ∑ e, G.weight e * (G.drop x e * G.drop y e)

/-- The quadratic form of the weighted Laplacian. -/
noncomputable def Network.energy (G : Network V E) (x : V → ℝ) : ℝ := G.form x x

/-- The edge-sum quadratic form is positive semidefinite. -/
theorem Network.energy_nonneg (G : Network V E) (x : V → ℝ) : 0 ≤ G.energy x :=
  Finset.sum_nonneg fun e _ => mul_nonneg (G.nonneg e) (mul_self_nonneg (G.drop x e))

/-- The Laplacian seminorm, which may vanish on nonzero potentials. -/
noncomputable def Network.energyNorm (G : Network V E) (x : V → ℝ) : ℝ :=
  Real.sqrt (G.energy x)

/-- The energy is the square of the Laplacian seminorm. -/
theorem Network.energyNorm_sq (G : Network V E) (x : V → ℝ) :
    G.energyNorm x ^ 2 = G.energy x := Real.sq_sqrt (G.energy_nonneg x)

/-- The Laplacian seminorm is nonnegative. -/
theorem Network.energyNorm_nonneg (G : Network V E) (x : V → ℝ) : 0 ≤ G.energyNorm x :=
  Real.sqrt_nonneg _

/-- The Laplacian form is symmetric because the two voltage drops commute. -/
theorem Network.form_comm (G : Network V E) (x y : V → ℝ) :
    G.form x y = G.form y x :=
  Finset.sum_congr rfl fun e _ => by rw [mul_comm (G.drop x e)]

/-- Subtraction in the first potential is subtraction of the forms. -/
theorem Network.form_sub_left (G : Network V E) (x y z : V → ℝ) :
    G.form (x - y) z = G.form x z - G.form y z := by
  unfold Network.form
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Network.drop, Pi.sub_apply]
  ring

/-- Scaling the two potentials multiplies the form by the product of the scalars. -/
theorem Network.form_scale (G : Network V E) (a b : ℝ) (x y : V → ℝ) :
    G.form (fun v => a * x v) (fun v => b * y v) = (a * b) * G.form x y := by
  unfold Network.form
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Network.drop]
  ring

/-- The energy scales quadratically with the potential. -/
theorem Network.energy_scale (G : Network V E) (a : ℝ) (x : V → ℝ) :
    G.energy (fun v => a * x v) = a ^ 2 * G.energy x := by
  simp only [Network.energy, Network.form_scale, pow_two]

/-- Polarization through the sum and difference of two potentials. -/
theorem Network.energy_polarize (G : Network V E) (x y : V → ℝ) :
    G.energy (x + y) - G.energy (x - y) = 4 * G.form x y := by
  unfold Network.energy Network.form
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Network.drop, Pi.add_apply, Pi.sub_apply]
  ring

/-- The sum and difference of two potentials satisfy the parallelogram identity. -/
theorem Network.energy_parallelogram (G : Network V E) (x y : V → ℝ) :
    G.energy (x + y) + G.energy (x - y) = 2 * G.energy x + 2 * G.energy y := by
  unfold Network.energy Network.form
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Network.drop, Pi.add_apply, Pi.sub_apply]
  ring

/-- A zero-energy potential pairs to zero with every potential. -/
theorem Network.form_eq_zero_of_energy_eq_zero (G : Network V E) (x y : V → ℝ)
    (h : G.energy x = 0) : G.form x y = 0 := by
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun e (_ : e ∈ Finset.univ) => mul_nonneg (G.nonneg e) (mul_self_nonneg (G.drop x e)))).mp h
  unfold Network.form
  apply Finset.sum_eq_zero
  intro e hm
  rcases mul_eq_zero.mp (he e hm) with hw | hd
  · simp [hw]
  · have hx : G.drop x e = 0 := (mul_eq_zero.mp hd).elim id id
    simp [hx]

/-- The original cut weight counts every crossing edge once. -/
noncomputable def Network.cutWeight (G : Network V E) (shore : V → Bool) : ℝ :=
  ∑ e, if shore (G.tail e) = shore (G.head e) then 0 else G.weight e

/-- Turn a Boolean shore into a real potential. -/
def indicator (shore : V → Bool) (v : V) : ℝ := if shore v then 1 else 0

/-- The cut weight equals the Laplacian energy of the shore indicator. -/
theorem Network.cutWeight_eq_energy (G : Network V E) (shore : V → Bool) :
    G.cutWeight shore = G.energy (indicator shore) := by
  refine Finset.sum_congr rfl fun e _ => ?_
  cases ht : shore (G.tail e) <;> cases hh : shore (G.head e) <;>
    simp [indicator, Network.drop, ht, hh]

end Qatlib.Foundations.WeightedEnergy.Forms
