/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Projection

@[expose] public section

/-!
# The projection lower bound after averaging over the input law

Even when scopes are nested, the centered derivative observations
are independent over table draws for each fixed assignment. Their
mixed terms then cancel before the frozen expectation is computed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Arity

open PredicateFour.CSPFamily PredicateFour.Typicality Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable (F : CSPFamily V P) (r : V → Bool) (j : V)

/-- The full conditional variance is additive in expectation over
independent predicate draws even with shared frozen variables. -/
theorem variance_average (ht : F.Typical) :
    F.instanceLaw.expect (fun ω => uniformCube.variance (frozen F r j ω)) =
    ∑ i ∈ active F.scope r j, F.law.expect (fun p =>
      Bonami.moment (MeanRule.deviation (F.pred i p) j) 2) := by
  let S := active F.scope r j
  let z (x : V → Bool) := MeanRule.centered F j x
  have he (ω : Fin F.m → P) :
      uniformCube.variance (frozen F r j ω) =
        uniformCube.expect (fun x => subtotal (z x) S ω ^ 2) := by
    rw [frozen_variance,Bonami.moment,Partition.normalized,frozen_eq]
    rfl
  have hs (x : V → Bool) :
      F.instanceLaw.expect (fun ω => subtotal (z x) S ω ^ 2) =
        ∑ i ∈ S, F.law.expect (fun p => z x i p ^ 2) :=
    Greedy.second (fun _ => F.law) (z x) (MeanRule.centered_zero F j x ht) S
  rw [funext he,Avg.swap F.instanceLaw uniformCube (fun ω x => subtotal (z x) S ω ^ 2)]
  simp_rw [hs]
  rw [Avg.collect uniformCube S (fun i x => F.law.expect (fun p => z x i p ^ 2))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Avg.swap uniformCube F.law (fun x p => z x i p ^ 2)]
  exact congrArg F.law.expect (funext fun _ => Partition.normalized _)

/-- Averaged form of (6.14) under the unrestricted full-scope model
with arity at least two. -/
theorem expected_projection (ht : F.Typical) (h₂ : ∀ i, 2 ≤ (F.scope i).card) :
    F.instanceLaw.expect (fun ω => ∑ i ∈ active F.scope r j,
      Walsh.coeff (F.pred i (ω i)).val (F.scope i) ^ 2) ≤
    F.instanceLaw.expect (fun ω => uniformCube.variance (frozen F r j ω)) := by
  rw [variance_average F r j ht,Avg.collect F.instanceLaw (active F.scope r j)
    (fun i ω => Walsh.coeff (F.pred i (ω i)).val (F.scope i) ^ 2)]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [CSPFamily.instanceLaw,independentSampleLaw_expect_coord _ i
    (fun p => Walsh.coeff (F.pred i p).val (F.scope i) ^ 2)]
  refine Avg.mono F.law fun p => ?_
  have he := MeanRule.top_bound (F.pred i p) j
    (by rw [F.pred_scope];exact site F.scope hi) (by rw [F.pred_scope];exact h₂ i)
  rwa [F.pred_scope] at he

end Qatlib.Papers.QAOACSP16.MainResults.Arity
