/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Moments.Condition
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The three exterior quadratic coefficients of (21)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.FourTerms

variable {n : ℕ}

open scoped BigOperators
open Moments Incidence Readout

variable {A : E3Instance n} {p : Triple n}

/-- The local field associated with one site in the central triple.
Neither the central equation itself nor clauses touching two sites
are counted. The character reads only bits outside the triple. -/
def field (A : E3Instance n) (p : Triple n) (x : Basis n) (i : Fin n) :=
  ∑ q ∈ near (presentTriples A) p,
    if q.sites ∩ p.sites = {i} then (A.d q : ℝ) * chi (outside p q) x else 0

/-- Each summand in (21) really uses two exterior bits. -/
theorem external {q : Triple n} (h : q ∈ near (presentTriples A) p) :
    (outside p q).card = 2 ∧ Disjoint (outside p q) p.sites :=
  ⟨outside_card h, Finset.sdiff_disjoint⟩

/-- Single-intersection terms factor through their unique marked sign. -/
theorem regroup (A : E3Instance n) (p : Triple n) (c x : Basis n) :
    (∑ q ∈ near (presentTriples A) p, term A q (fill p c x)) =
      ∑ i ∈ p.sites, (bitSign c i : ℝ) * field A p x i := by
  simp only [field,Finset.mul_sum]
  rw [Finset.sum_comm (s := p.sites)]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (mem_near _ _ _ |>.mp hq).2
  have hmem : i ∈ p.sites := (Finset.mem_inter.mp (show i ∈ q.sites ∩ p.sites by simp [hi])).2
  rw [Finset.sum_eq_single_of_mem i hmem]
  · rw [term_fill,coefficient,hi]
    simp only [chi,Finset.prod_singleton,ite_true]
    ring
  · intro j _ hne
    simp [hi,hne.symm]

/-- The central triple contributes a cubic sign, the other surviving
signs give precisely the three terms linear in the central bits. -/
theorem separate (hp : p ∈ presentTriples A) (c x : Basis n) :
    changeAt A p (fill p c x) = (A.d p : ℝ) * spin p c +
      ((bitSign c p.first : ℝ) * field A p x p.first +
        (bitSign c p.second : ℝ) * field A p x p.second +
        (bitSign c p.third : ℝ) * field A p x p.third) := by
  rw [change_split hp,regroup,term_fill,coefficient]
  simp only [Finset.inter_self,outside,Finset.sdiff_self,chi,Finset.prod_empty,mul_one,spin_product]
  simp [Triple.sites,p.first_lt.ne,p.second_lt.ne,
    (p.first_lt.trans p.second_lt).ne,add_assoc]

end Qatlib.Papers.QAOABddOcc14.MainResults.FourTerms
