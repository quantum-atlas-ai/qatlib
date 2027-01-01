/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Section.FixedEstimate
public import Qatlib.Papers.QAOACSP16.MainResults.Performance.Selection

@[expose] public section

/-!
# The merged-term estimates on actual sampled predicates

The selected monomial in each table is fixed before drawing its
parameter. An upper bound on all variances is admitted, so the
finite maximum is available. A uniform fallback bound is 1/4.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Selection

open PredicateFour.CSPFamily Estimate
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable {F : CSPFamily V P} (T : Selection F) {D : ℕ}

/-- The realized coefficient on the predetermined support. -/
def coefficient (i : Fin F.m) := factor F i (T.pick i)

/-- Total weight on the same support in the realized instance. -/
def merged (u : Fin F.m) (ω : Fin F.m → P) :=
  ∑ i, if T.pick i = T.pick u then T.coefficient i (ω i) else 0

/-- Variance of each fixed coefficient under the original law. -/
theorem variance_limit (ht : F.Typical) (hb : F.BooleanValues) (i : Fin F.m) :
    F.law.variance (T.coefficient i) ≤ 1/4 :=
  (Fixed.variance (T.centered ht) i).trans_le (Fixed.quarter (T.bounded hb) i)

/-- Simultaneous finite estimates for the cosine and sine expressions
of Appendix A. Both expectations use the same underlying table draw
for the marked coefficient and for its summand in the merged phase. -/
theorem appendix (ht : F.Typical) (hb : F.BooleanValues) (hd : F.BoundedDegree (D+1))
    (hD : 0 < D) (u : Fin F.m) {M : ℝ} (hM : ∀ i, F.law.variance (T.coefficient i) ≤ M) :
    |F.instanceLaw.expect (fun ω => T.coefficient u (ω u) *
      Real.cos (2*phaseAngle D*T.merged u ω))| ≤ 2/D ∧
    2*F.law.variance (T.coefficient u)*Real.exp (-2*M)/Real.sqrt D - 4/(D*Real.sqrt D) ≤
      F.instanceLaw.expect (fun ω => T.coefficient u (ω u) *
        Real.sin (2*phaseAngle D*T.merged u ω)) := by
  have hc := T.centered ht
  have he (i : Fin F.m) : F.law.variance (T.coefficient i) = T.drive.second i :=
    Fixed.variance hc i
  rw [he]
  exact ⟨Fixed.equationA6 (T.bounded hb) hc (T.degree hd) hD u,
    Fixed.equationA7 (T.bounded hb) hc (T.degree hd) hD u
      fun i => (he i).symm.trans_le (hM i)⟩

end Qatlib.Papers.QAOACSP16.MainResults.Selection
