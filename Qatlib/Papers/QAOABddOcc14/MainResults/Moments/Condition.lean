/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Moments.Exterior
public import Qatlib.Papers.QAOABddOcc14.MainResults.Cube.Splice
public import Qatlib.Papers.QAOABddOcc14.MainResults.Readout.Difference
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Condition on the three central signs and resample all exterior coordinates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Moments

open scoped BigOperators

open Incidence Readout

variable {n l D : ℕ} {T : Finset (Triple n)} {p q : Triple n} {A : E3Instance n}

/-- Freeze the three marked bits from c and draw the others from x. -/
def fill (p : Triple n) (c x : Basis n) : Basis n :=
  Cube.splice (fun i => i ∉ p.sites) c x

/-- An exact average over all input strings can be evaluated by first
choosing the central signs and then refreshing the exterior. -/
theorem average_fill (p : Triple n) (f : Basis n → ℝ) :
    (𝔼 c : Basis n, 𝔼 x : Basis n, f (fill p c x)) = 𝔼 z, f z :=
  Cube.refresh _ f

/-- Coefficient of the exterior character indexed by q after conditioning. -/
def coefficient (A : E3Instance n) (p : Triple n) (c : Basis n) (q : Triple n) :=
  (A.d q : ℝ) * chi (q.sites ∩ p.sites) c

/-- Every nonzero coefficient is a signed unit. -/
theorem coefficient_sq (h : q ∈ presentTriples A) (p : Triple n) (c : Basis n) :
    coefficient A p c q ^ 2 = 1 := by
  rw [coefficient,mul_pow,chi_sq]
  have hn := (Finset.mem_filter.mp h).2
  rcases A.dval q with e|e|e
  · simp [e]
  · exact (hn e).elim
  · simp [e]

/-- Each phase contribution factors into its central and exterior parts. -/
theorem term_fill (A : E3Instance n) (p q : Triple n) (c x : Basis n) :
    term A q (fill p c x) = coefficient A p c q * chi (outside p q) x := by
  have hc : chi (q.sites ∩ p.sites) (fill p c x) = chi (q.sites ∩ p.sites) c := by
    refine chi_agree _ fun i hi => ?_
    simp [fill,Cube.splice,(Finset.mem_inter.mp hi).2]
  have hx : chi (outside p q) (fill p c x) = chi (outside p q) x := by
    refine chi_agree _ fun i hi => ?_
    simp [fill,Cube.splice,(Finset.mem_sdiff.mp hi).2]
  have he : chi q.sites (fill p c x) =
      chi (outside p q) (fill p c x) * chi (q.sites ∩ p.sites) (fill p c x) := by
    unfold outside chi
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter _ _),Finset.sdiff_union_inter]
  rw [term,spin_product]
  change (A.d q : ℝ) * chi q.sites (fill p c x) = _
  rw [he,hc,hx,coefficient]
  ring

/-- The phase difference in the real circuit is the indicated quadratic
polynomial in freshly sampled exterior signs. -/
theorem quadratic (hp : p ∈ presentTriples A) (c x : Basis n) :
    changeAt A p (fill p c x) =
      form (group (presentTriples A) p) (outside p) (coefficient A p c) x := by
  rw [change_eq hp]
  exact Finset.sum_congr rfl fun q _ => term_fill A p q _ _

end Qatlib.Papers.QAOABddOcc14.MainResults.Moments
