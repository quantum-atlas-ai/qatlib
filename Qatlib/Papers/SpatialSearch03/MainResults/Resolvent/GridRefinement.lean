/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.FoldedEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A twofold refinement of the periodic momentum grid

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}


/-- One bit per spatial coordinate. The two copies give a symmetrized
choice of the fine grid relative to the coarse grid. -/
abbrev HalfBits (d : ℕ) := Fin d → Bool
abbrev HalfPair (d : ℕ) := HalfBits d × HalfBits d

def bitValue (b : Bool) : ℤ := if b then 1 else 0

def halfStep (p : HalfPair d) (i : Fin d) : ℤ :=
  bitValue (p.1 i) - bitValue (p.2 i)

def fineIndex (m : Frequency d) (p : HalfPair d) : Frequency d :=
  fun i => 2 * m i + halfStep p i

theorem halfStep_le (p : HalfPair d) (i : Fin d) : |halfStep p i| ≤ 1 := by
  unfold halfStep bitValue
  split <;> split <;> norm_num

theorem halfStep_swap (p : HalfPair d) (i : Fin d) :
    halfStep p.swap i = -halfStep p i := by simp [halfStep]

/-- For fixed second bit vector t, each fine-grid point has exactly one
coarse representative and one first bit vector. -/
def refineGrid (n : ℕ) (t : HalfBits d) (x : V n d × HalfBits d) : V (2*n) d :=
  reduceMode (2*n) (fineIndex (centredVec n x.1) (x.2,t))

theorem refine_coord {u v : ZMod n} {a b t : Bool}
    (h : ((2 * u.valMinAbs + (bitValue a - bitValue t) : ℤ) : ZMod (2*n)) =
      ((2 * v.valMinAbs + (bitValue b - bitValue t) : ℤ) : ZMod (2*n))) :
    u = v ∧ a = b := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  push_cast at hk
  rw [mul_assoc] at hk
  have hh : v.valMinAbs - u.valMinAbs = (n:ℤ) * k ∧ a = b := by
    cases a <;> cases b <;> simp [bitValue] at hk ⊢ <;> omega
  have hu := (ZMod.intCast_eq_intCast_iff_dvd_sub u.valMinAbs v.valMinAbs n).mpr ⟨k,hh.1⟩
  rw [ZMod.coe_valMinAbs,ZMod.coe_valMinAbs] at hu
  exact ⟨hu,hh.2⟩

theorem refineGrid_bijective (n : ℕ) [NeZero n] (t : HalfBits d) :
    Function.Bijective (refineGrid n t) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨u,a⟩ ⟨v,b⟩ h
    have hi (i : Fin d) : u i = v i ∧ a i = b i :=
      refine_coord (t:=t i) (congrFun h i)
    exact Prod.ext (funext fun i => (hi i).1) (funext fun i => (hi i).2)
  · simp [V,HalfBits,ZMod.card,mul_pow,mul_comm]

theorem sum_refineGrid (n : ℕ) [NeZero n] (t : HalfBits d) (f : V (2*n) d → ℝ) :
    ∑ v : V n d, ∑ b : HalfBits d, f (refineGrid n t (v,b)) = ∑ w, f w := by
  let e := Equiv.ofBijective _ (refineGrid_bijective n t)
  simpa only [Fintype.sum_prod_type] using
    (Fintype.sum_equiv e (fun x => f (refineGrid n t x)) f (fun _ => rfl))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
