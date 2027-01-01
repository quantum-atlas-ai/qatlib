/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Complexity.Rows
public import Qatlib.Papers.QAOACSP16.MainResults.Complexity.CircuitWord

@[expose] public section

/-!
# A distribution-independent support search with a uniform guarantee

The only use of the unobserved input law is in the analysis.
The implementation prepares the explicit circuit for every
enumerated row and compares the resulting Boolean hit counts.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Complexity.Rows

open PredicateFour.CSPModel PredicateFour.CSPFamily Selection Trial Estimate
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open Qatlib.Foundations.QueryWordCore.Circuit

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable {F : CSPFamily V P} {test : Fin F.m → P → (V → Bool) → Bool}
variable (hn : ∀ i, (F.scope i).Nonempty) {k D : ℕ} {s v : ℝ}

/-- One physical measurement law for each of the 2ᵏ enumerated supports. -/
def laws (ω : Fin F.m → P) (β γ : ℝ) (t : Fin (2^k)) :=
  shots ((row F hn t).drive.cost ω) β γ

/-- A row uses its explicit elementary program on the measured instance. -/
theorem circuit (ω : Fin F.m → P) (β γ : ℝ) (t : Fin (2^k)) (x : V → Bool) :
    ‖Run 1 (Gates.program (row F hn t).drive ω β γ) (Gates.zero V) x‖^2 =
      (laws hn ω β γ t).prob x :=
  Gates.measured _ _ _ _ _

/-- Guarantee for the whole search whenever a useful row per
clause exists. Its identity is not supplied to the procedure. -/
theorem search (he : Trial.implements F test) (ht : F.Typical)
    (hw : F.BoundedArity k) (hd : F.BoundedDegree D) (hk : 0 < k) (hD : 0 < D)
    (hv : 0 < v) (hm : ∃ T : Selection F, v * F.m ≤ T.mass) (hs : 0 < s) :
    let u := v/(2:ℝ)^k
    let d := Uniform.padded k D u
    1 - Uniform.loss k u * ((D:ℝ)^3/F.m) ≤
      eventMass F.instanceLaw (fun ω =>
        1 - 1/s ≤ eventMass (experiment (laws (k := k) hn ω (angle k) (phaseAngle d))
          (rounds k d u s)) (fun y =>
            mu (F.instance ω) + Uniform.coefficient k u / Real.sqrt D ≤
              satFraction (F.instance ω)
                (choose test ω (by positivity : 0 < 2^k) (rounds_pos k d u s) y))) := by
  intro u d
  obtain ⟨t,ht'⟩ := good_row F hn hw hm
  have hu : 0 < u := by unfold u;positivity
  have h := Uniform.boolean (row F hn t) he ht hw hd hk hD hu ht' hs
  refine h.trans (eventMass_mono _ _ _ ?_)
  intro ω hω
  exact hω.trans (monotone he ω (laws (k := k) hn ω (angle k) (phaseAngle d))
    (by positivity) (rounds_pos _ _ _ _) _ t)

/-- Uniformly nonconstant Boolean constraints supply the required
floor without any queries for the underlying probabilities. -/
theorem without_law (he : Trial.implements F test) (ht : F.Typical)
    (hw : F.BoundedArity k) (hd : F.BoundedDegree D) (hk : 0 < k) (hD : 0 < D)
    (h : ∀ i p, varies (F.pred i p)) (hs : 0 < s) :
    let u := floorMass k/(2:ℝ)^k
    let d := Uniform.padded k D u
    1 - Uniform.loss k u * ((D:ℝ)^3/F.m) ≤
      eventMass F.instanceLaw (fun ω =>
        1 - 1/s ≤ eventMass (experiment (laws (k := k) hn ω (angle k) (phaseAngle d))
          (rounds k d u s)) (fun y =>
            mu (F.instance ω) + Uniform.coefficient k u / Real.sqrt D ≤
              satFraction (F.instance ω)
                (choose test ω (by positivity : 0 < 2^k) (rounds_pos k d u s) y))) :=
  search hn he ht hw hd hk hD (floorMass_pos _) (choose_supports hw h) hs

end Qatlib.Papers.QAOACSP16.MainResults.Complexity.Rows
