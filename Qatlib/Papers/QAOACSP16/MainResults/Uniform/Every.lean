/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Uniform.AllDegrees
public import Qatlib.Papers.QAOACSP16.MainResults.Generalized.Weighted

@[expose] public section

/-!
# Instance and shot bounds at every positive occurrence degree

The constants depend only on k and the second-moment floor in
normalized units. The same deterministic phase rescaling works
for every incidence hypergraph of the prescribed degree.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Uniform

open Selection Estimate Trial PredicateFour.CSPFamily PredicateFour.CSPModel Readout
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable {F : CSPFamily V P} {test : Fin F.m → P → (V → Bool) → Bool}
variable {m k D : ℕ} {s v w B : ℝ}

/-- Form of Theorem 2 using an average selected variance floor. -/
theorem boolean (T : Selection F) (he : implements F test) (ht : F.Typical)
    (hw : F.BoundedArity k) (hd : F.BoundedDegree D) (hk : 0 < k) (hD : 0 < D)
    (hv : 0 < v) (hm : v * F.m ≤ T.mass) (hs : 0 < s) :
    1 - loss k v * ((D:ℝ)^3/F.m) ≤
      eventMass F.instanceLaw (fun ω =>
        1 - 1/s ≤ (shots (T.drive.cost ω) (angle k) (phaseAngle (padded k D v))).probEvent
          (fun y => mu (F.instance ω) + coefficient k v / Real.sqrt D ≤
            satFraction (F.instance ω) (answer test ω (rounds_pos k (padded k D v) v s) y))) := by
  obtain ⟨hp,hl⟩ := large k D v hD hv
  have h := with_mass T he ht hw (fun x => (hd x).trans (ge k D v)) hk hp hv hm hl s hs
  simpa only [error,margin] using h

/-- No full-scope coefficient assumption is needed for uniformly
nonconstant Boolean predicate tables. -/
theorem nonconstant (he : implements F test) (ht : F.Typical)
    (hw : F.BoundedArity k) (hd : F.BoundedDegree D) (hk : 0 < k) (hD : 0 < D)
    (hn : ∀ i p, varies (F.pred i p)) :
    let v := floorMass k
    ∃ T : Selection F, ∀ s : ℝ, 0 < s →
    1 - loss k v * ((D:ℝ)^3/F.m) ≤
      eventMass F.instanceLaw (fun ω =>
        1 - 1/s ≤ (shots (T.drive.cost ω) (angle k) (phaseAngle (padded k D v))).probEvent
          (fun y => mu (F.instance ω) + coefficient k v / Real.sqrt D ≤
            satFraction (F.instance ω) (answer test ω (rounds_pos k (padded k D v) v s) y))) := by
  obtain ⟨T,hm⟩ := choose_supports hw hn
  exact ⟨T,fun _ => boolean T he ht hw hd hk hD (floorMass_pos k) hm⟩

/-- Real coefficients with a two-sided amplitude cap and an
average second moment bounded away from zero. -/
theorem real {A : Drive V P m} (hB : 0 < B) (hb : ∀ i p, |A.amplitude i p| ≤ B)
    (hc : A.centered) (hw : ∀ i, (A.support i).card ≤ k) (hd : A.degree D)
    (hm : 0 < m) (hk : 0 < k) (hD : 0 < D) (hw' : 0 < w)
    (hmass : w * m ≤ Generalized.mass A) (hs : 0 < s) :
    let u := w/(2*B)^2
    let d := padded k D u
    1 - loss k u * ((D:ℝ)^3/m) ≤
      eventMass A.samples (fun ω =>
        1 - 1/s ≤ (shots (A.cost ω) (angle k) (phaseAngle d / (2*B))).probEvent
          (fun y => 2*B * (coefficient k u / Real.sqrt D) * m ≤
            A.cost ω (Generalized.best (A.cost ω) (rounds_pos k d u s) y))) := by
  intro u d
  obtain ⟨hp,hl⟩ := large k D u hD (by unfold u;positivity)
  have hd' : A.degree (d+1) := fun x => (hd x).trans ((ge k D u).trans (Nat.le_succ d))
  have h := Generalized.weighted hB hb hc hw hd' hm hk hp hw' hmass hl hs
  simpa only [error,margin,u,d] using h

end Qatlib.Papers.QAOACSP16.MainResults.Uniform
