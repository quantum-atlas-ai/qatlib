/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.NetPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The geometric parameters from the coordinate axioms

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Net

variable {A V : Type} {d : ℕ}

variable (L : Coordinates A V d) [DecidableEq A] [DecidableEq V]
variable [Fintype V]

omit [Fintype V] in
/-- Expanding the product separates out the two diagonal terms. -/
theorem correct {x y : V} (he : x ≠ y) (z : V) :
    count L x z * count L y z =
    (if (graph L).Adj x z ∧ (graph L).Adj y z then 1 else 0) +
    (if x = z then d * edge L x y else 0) +
    (if y = z then d * edge L x y else 0) := by
  by_cases hx : x = z
  · subst z
    rw [diagonal,off L he.symm]
    simp [edge,he.symm,(graph L).adj_comm y x]
  by_cases hy : y = z
  · subst z
    rw [diagonal,off L he]
    simp [he,mul_comm]
  rw [off L hx,off L hy]
  by_cases u : (graph L).Adj x z <;> by_cases v : (graph L).Adj y z <;>
    simp [edge,hx,hy,u,v]

variable [Fintype A]

/-- Count common neighbors after subtracting the two endpoints. -/
theorem common (hd : 2 ≤ d) {x y : V} (he : x ≠ y) :
    Fintype.card ((graph L).commonNeighbors x y) + 2*d*edge L x y =
    Fintype.card A * edge L x y + d*(d-1) := by
  have h := raw L hd x y
  simp_rw [correct L he] at h
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_univ _),ite_eq_left (Finset.mem_univ _),off L he] at h
  change Fintype.card {z // (graph L).Adj x z ∧ (graph L).Adj y z} + _ = _
  rw [Fintype.card_subtype,Finset.card_filter]
  rw [← h]
  ring

/-- With d directions on s labels, the parameters are s², d(s−1),
s+d²−3d and d(d−1). The hypothesis uses the actual coordinate
geometry, so it makes no assertion about existence for arbitrary d,s. -/
theorem parameters (hd : 2 ≤ d) :
    (graph L).IsSRGWith ((Fintype.card A)^2) (d*(Fintype.card A-1))
      (Fintype.card A + d^2 - 3*d) (d*(d-1)) where
  card := order L hd
  regular := regular L hd
  of_adj x y h := by
    have e := common L hd h.ne
    rw [edge,ite_eq_left h,mul_one,mul_one] at e
    have hi : d*(d-1)+d = d^2 := by
      rw [Nat.mul_sub,mul_one,pow_two,Nat.sub_add_cancel (by nlinarith)]
    omega
  of_not_adj := by
    intro x y he hn
    have e := common L hd he
    simpa [edge,hn] using e

end Net

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
