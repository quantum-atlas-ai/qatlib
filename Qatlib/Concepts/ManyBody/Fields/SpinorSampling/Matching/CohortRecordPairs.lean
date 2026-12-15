/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Fields.SpinorSampling.Matching.SelectedSignProducts

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Qatlib.Foundations.PureStateMath

/-!
# Cohort Record Pairs

Cohort Record Pairs constructions and identities for Spinor Sampling.
-/

open Qatlib.Concepts.SpinorSampling.Model

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.SketchArith.SketchBuild

set_option autoImplicit false

namespace Qatlib.Concepts.SpinorSampling.Matching.Matched
noncomputable section
open scoped BigOperators
open Qatlib

/-- Iterated expectations of a real function of two finite variables agree in either order when
the inner and outer laws are the fixed laws `p` and `q`. -/
theorem finite_expect_comm {X Y : Type} [Fintype X] [Fintype Y]
    (p : FinDist X) (q : FinDist Y) (F : X → Y → ℝ) :
    p.expect (fun x => q.expect (F x))=q.expect (fun y => p.expect (fun x => F x y)) := by
  unfold FinDist.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

variable {S : Type} [Fintype S] [Nonempty S] [DecidableEq S]

omit [DecidableEq S] in
/-- An expectation over an independent signed cohort can be computed by first averaging over its
uniform site array and then over the sign array drawn conditionally on those sites. -/
theorem signed_cohort_expect {n : ℕ} (a : S → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (F : (Fin n → S × Bool) → ℝ) :
    (cohortLaw (signedRecordLaw a ha) n).expect F=
      (cohortLaw (uniformLaw S) n).expect (fun J =>
        (conditionalSigns a ha J).expect (fun Q => F (fun i => (J i,Q i)))) :=
  signed_cohort_disintegration a ha F

omit [Fintype S] [Nonempty S] [DecidableEq S] in
/-- To integrate a function of two independent signed cohorts, average over two independent
uniform site arrays, then over the product of the two conditional sign laws at those arrays. -/
theorem signed_pair_disintegration {S : Type}
    [_instFintypeS : Fintype S] [_instNonemptyS : Nonempty S]
    [_instDecidableEqS : DecidableEq S] {n m : ℕ} (a b : S → ℝ)
    (ha : ∀ x, |a x| ≤ 1) (hb : ∀ x, |b x| ≤ 1)
    (F : ((Fin n → S × Bool) × (Fin m → S × Bool)) → ℝ) :
    (productLaw (cohortLaw (signedRecordLaw a ha) n) (cohortLaw (signedRecordLaw b hb) m)).expect F=
      (cohortLaw (uniformLaw S) n).expect (fun J => (cohortLaw (uniformLaw S) m).expect (fun K =>
        (productLaw (conditionalSigns a ha J) (conditionalSigns b hb K)).expect
          (fun z => F (fun i => (J i,z.1 i),fun i => (K i,z.2 i))))) := by
  rw [product_law_expect,signed_cohort_expect a ha]
  congr 1
  funext J
  have hinner (Q : Fin n → Bool) :
      (cohortLaw (signedRecordLaw b hb) m).expect (fun ν => F (fun i => (J i,Q i),ν))=
        (cohortLaw (uniformLaw S) m).expect (fun K => (conditionalSigns b hb K).expect
          (fun R => F (fun i => (J i,Q i),fun i => (K i,R i)))) :=
    signed_cohort_expect b hb _
  simp_rw [hinner]
  rw [finite_expect_comm]
  congr 1
  funext K
  exact (product_law_expect (conditionalSigns a ha J) (conditionalSigns b hb K)
    (fun z => F (fun i => (J i,z.1 i),fun i => (K i,z.2 i)))).symm

/-- Projecting both independent signed cohorts to their site arrays gives the product of uniform
cohort laws, as tested by any real function of the pair of arrays. -/
theorem signed_pair_site_projection {n m : ℕ} (a b : S → ℝ)
    (ha : ∀ x, |a x| ≤ 1) (hb : ∀ x, |b x| ≤ 1)
    (F : ((Fin n → S) × (Fin m → S)) → ℝ) :
    (productLaw (cohortLaw (signedRecordLaw a ha) n) (cohortLaw (signedRecordLaw b hb) m)).expect
      (fun z => F (fun i => (z.1 i).1,fun i => (z.2 i).1))=
      (productLaw (cohortLaw (uniformLaw S) n) (cohortLaw (uniformLaw S) m)).expect F := by
  rw [signed_pair_disintegration,product_law_expect]
  simp only [finite_expect_const]

end
end Qatlib.Concepts.SpinorSampling.Matching.Matched

#print axioms Qatlib.Concepts.SpinorSampling.Matching.Matched.finite_expect_comm
#print axioms Qatlib.Concepts.SpinorSampling.Matching.Matched.signed_pair_disintegration
#print axioms Qatlib.Concepts.SpinorSampling.Matching.Matched.signed_pair_site_projection
