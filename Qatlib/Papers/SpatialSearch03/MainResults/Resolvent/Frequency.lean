/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Torus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Trigonometric monomials and exact cancellation on the lattice

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d : ℕ}

/-- An integer frequency on the continuous torus. -/
def mon (m : Fin d → ℤ) (z : Torus d) : ℂ :=
  ((∏ i, z i ^ m i : Circle) : ℂ)

@[simp] theorem mon_zero (z : Torus d) : mon 0 z = 1 := by simp [mon]

theorem mon_mul (m : Fin d → ℤ) (z u : Torus d) :
    mon m (z*u) = mon m z * mon m u := by
  simp only [mon,Pi.mul_apply,mul_zpow,prod_mul_distrib,Circle.coe_mul]

theorem mon_add (m l : Fin d → ℤ) (z : Torus d) :
    mon (m+l) z = mon m z * mon l z := by
  simp only [mon,Pi.add_apply,zpow_add,prod_mul_distrib,Circle.coe_mul]

theorem mon_continuous (m : Fin d → ℤ) : Continuous (mon m) := by
  have h : Continuous (fun z : Torus d => ∏ i, (z i ^ m i : Circle)) :=
    continuous_finsetProd _ fun i _ => (continuous_apply i).zpow _
  exact h.subtype_val

def reduceFreq (n : ℕ) (m : Fin d → ℤ) : V n d := fun j => m j

theorem mon_point [NeZero n] (m : Fin d → ℤ) (x : V n d) :
    mon m (point x) = wave (reduceFreq n m) x := by
  simp only [mon,point,← AddChar.map_zsmul_eq_zpow,zsmul_eq_mul,wave,ZMod.stdAddChar_apply,
    reduceFreq]
  congr 1
  generalize (univ : Finset (Fin d)) = s
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,AddChar.map_zero_eq_one]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,ih,AddChar.map_add_eq_mul]

theorem reduceFreq_ne [NeZero n] {m : Fin d → ℤ} (h : ∀ i, (m i).natAbs < n) (hm : m ≠ 0) :
    reduceFreq n m ≠ 0 := by
  intro he
  apply hm
  funext i
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (m i) n).mp (congrFun he i)
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using h i)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
