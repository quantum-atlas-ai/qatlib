/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Geometry.Degree
public import Qatlib.Papers.QAOABddOcc14.MainResults.Readout.Signal
import Mathlib.Algebra.Ring.Parity

@[expose] public section

/-!
# Cancel all clauses with zero or two marked bits in (15) and (16)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Readout

variable {n : ℕ}

open Incidence
open scoped BigOperators

/-- Read the signed parity as a product over the support. -/
theorem spin_product (p : Triple n) (x : Basis n) :
    spin p x = ∏ i ∈ p.sites, (bitSign x i : ℝ) := by
  rw [p.product]
  simp [spin,E3Instance.clauseSign]

/-- Flipping a subset multiplies a clause by the parity of its overlap. -/
theorem spin_flip (q : Triple n) (S : Finset (Fin n)) (x : Basis n) :
    spin q (flip S x) = (-1 : ℝ) ^ (q.sites ∩ S).card * spin q x := by
  have hf (i : Fin n) : (bitSign (flip S x) i : ℝ) =
      (if i ∈ S then -1 else 1) * (bitSign x i : ℝ) := by
    by_cases h : i ∈ S <;> cases e : x i <;> simp [flip,bitSign,h,e]
  rw [spin_product,spin_product]
  simp_rw [hf]
  rw [Finset.prod_mul_distrib,← Finset.prod_filter,Finset.filter_mem_eq_inter,
    Finset.prod_const]

/-- A phase term survives precisely on the odd part of the neighbourhood. -/
theorem difference (A : E3Instance n) (p q : Triple n) (x : Basis n) :
    1/2 * (term A q x - term A q (flip p.sites x)) =
      if Odd (q.sites ∩ p.sites).card then term A q x else 0 := by
  unfold term
  rw [spin_flip]
  split
  next h => rw [h.neg_one_pow]; ring
  next h => rw [(Nat.not_odd_iff_even.mp h).neg_one_pow]; ring

/-- The full marked phase difference uses only the center and its
neighbours with one common bit. -/
theorem change_eq {A : E3Instance n} {p : Triple n} (hp : p ∈ presentTriples A)
    (x : Basis n) :
    changeAt A p x = ∑ q ∈ group (presentTriples A) p, term A q x := by
  rw [changeAt,objective_sum,objective_sum,← mul_sub,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  simp_rw [difference]
  rw [← Finset.sum_filter]
  have h : (presentTriples A).filter (fun q => Odd (q.sites ∩ p.sites).card) =
      group (presentTriples A) p := by
    ext q
    simp only [group,Finset.mem_filter,odd_iff,Finset.mem_insert,mem_near]
    by_cases he : q = p
    · simp [he,hp]
    · simp [he]
  rw [h]

/-- Central term and the sum of surviving exterior terms. -/
theorem change_split {A : E3Instance n} {p : Triple n} (hp : p ∈ presentTriples A)
    (x : Basis n) :
    changeAt A p x = term A p x + ∑ q ∈ near (presentTriples A) p, term A q x := by
  rw [change_eq hp,group,Finset.sum_insert (self_notMem _ _)]

end Qatlib.Papers.QAOABddOcc14.MainResults.Readout
