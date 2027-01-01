/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.PaleyGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong regularity from the correlation of two character translates

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Paley

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {x y z : F} {a : ℕ}

/-- The common-neighbor indicator is a product of two adjacency
indicators. Each endpoint requires a single correction. -/
theorem double_indicator (h : Fintype.card F = 4*a+1) (he : x ≠ y) (z : F) :
    4*(if (graph h).Adj x z ∧ (graph h).Adj y z then (1:ℤ) else 0) =
      1 + quadraticChar F (z-x) + quadraticChar F (z-y) +
        quadraticChar F (z-x)*quadraticChar F (z-y) -
        (if z = x then 1 + quadraticChar F (x-y) else 0) -
        (if z = y then 1 + quadraticChar F (y-x) else 0) := by
  have e : 4*(if (graph h).Adj x z ∧ (graph h).Adj y z then (1:ℤ) else 0) =
      (2*(if (graph h).Adj x z then (1:ℤ) else 0)) *
      (2*(if (graph h).Adj y z then (1:ℤ) else 0)) := by
    by_cases u : (graph h).Adj x z <;> by_cases v : (graph h).Adj y z <;> norm_num [u,v]
  rw [e,indicator h,indicator h]
  by_cases hx : z = x
  · subst z
    simp [he]
  by_cases hy : z = y
  · subst z
    simp [he.symm]
  simp only [ite_eq_right hx,ite_eq_right hy]
  ring

/-- Exact count common to all choices of endpoints with the same character. -/
theorem common (h : Fintype.card F = 4*a+1) (he : x ≠ y) :
    4*(Fintype.card ((graph h).commonNeighbors x y):ℤ) =
      4*(a:ℤ)-2-2*quadraticChar F (y-x) := by
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ => double_indicator h he z)
  rw [← Finset.mul_sum,Finset.sum_boole,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,h,mean h,mean h,pair_sum (odd h) he,
    Finset.sum_ite_eq',Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),
    ite_eq_left (Finset.mem_univ _),nsmul_eq_mul,reverse h x y] at e
  change 4*(Fintype.card {z // (graph h).Adj x z ∧ (graph h).Adj y z}:ℤ) = _
  rw [Fintype.card_subtype]
  omega

/-- Full Paley parameters, including the two example field sizes. -/
theorem parameters (h : Fintype.card F = 4*a+1) :
    (graph h).IsSRGWith (4*a+1) (2*a) (a-1) a where
  card := h
  regular := regular h
  of_adj x y hx := by
    have e := common h hx.ne
    rw [show quadraticChar F (y-x) = 1 from hx] at e
    omega
  of_not_adj := by
    intro x y he hn
    have e := common h he
    have hc : quadraticChar F (y-x) = -1 :=
      (quadraticChar_dichotomy (sub_ne_zero.mpr he.symm)).resolve_left hn
    rw [hc] at e
    omega

end Paley

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
