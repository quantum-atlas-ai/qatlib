/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Schedule
public import Qatlib.Papers.QAOACSP16.MainResults.Complexity.CircuitWord
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The rounded QAOA experiment has the required finite input bound

All angles are specified before sampling the input. The realized
integer record determines the phase coefficients. The proof uses
a finite reference maximizer that can later be replaced by an
integer comparison procedure.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Terms

open MeasureTheory Grid
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open Qatlib.Foundations.QueryWordCore.Circuit
open Complexity

variable {V : Type} [Fintype V] [DecidableEq V] {m N k D : ℕ} {B v : ℝ}
variable (A : Terms V m)

/-- A physical measurement, conditioned on the rounded integers. -/
def circuit (k D : ℕ) (B v : ℝ) (z : Fin m → Fin (N+1)) :=
  Trial.shots (A.grid B z) (Estimate.angle k) (Budget.angle k D B v)

/-- Reference assignment of maximum observed rounded score. -/
def best (k D : ℕ) (B v : ℝ) (z : Fin m → Fin (N+1)) :=
  Generalized.best (A.grid B z) (Budget.shots_pos k D B v)

/-- Success of the reference comparison on a fixed rounded input. -/
abbrev good (k D : ℕ) (B v : ℝ) (z : Fin m → Fin (N+1)) : Prop :=
  1-1/16 ≤ (A.circuit k D B v z).probEvent (fun y =>
    2*Budget.margin k D m B v ≤ A.grid B z (A.best k D B v z y))

variable (hB : 0 < B) (hN : 0 < N) (M : Fin m → Measure (Input B))
variable [∀ i, IsProbabilityMeasure (M i)]

/-- The measured grid experiment has the previously certified
elementary gate count and probability, from the zero register. -/
theorem gates (hw : ∀ i, (A.support i).card ≤ k) (z : Fin m → Fin (N+1))
    (D : ℕ) (v : ℝ) :
    let W := Gates.program (A.drive hB hN M) z (Estimate.angle k) (Budget.angle k D B v)
    GateCount W ≤ 2*Fintype.card V + m*(2*k-1) ∧
    ∀ x, ‖Run 1 W (Gates.zero V) x‖^2 = (A.circuit k D B v z).prob x := by
  exact ⟨(Gates.resources (A.drive hB hN M) z (Estimate.angle k) (Budget.angle k D B v) hw).2.2.1,fun x => Gates.measured (A.drive hB hN M)
    z (Estimate.angle k) (Budget.angle k D B v) x⟩

/-- Independent arbitrary laws are allowed in the analysis.
This intermediate event still concerns the rounded record. -/
theorem finite (hc : ∀ i, ∫ x, x.val ∂M i = 0)
    (hw : ∀ i, (A.support i).card ≤ k)
    (hd : ∀ j, (Finset.univ.filter fun i => j ∈ A.support i).card ≤ D)
    (hm : 0 < m) (hk : 0 < k) (hD : 0 < D) (hv : 0 < v) (hvar : v*m ≤ A.mass M) :
    1 - Uniform.loss k (Budget.normalized B v) * ((D:ℝ)^3/m) ≤
      eventMass (independentSampleLaw fun i => rounded hB hN (M i)) (A.good k D B v) := by
  have h := Uniform.real (A := A.drive hB hN M) hB (A.amplitude hB hN M)
    (A.centered hB hN M hc) hw hd hm hk hD hv (hvar.trans (A.mass_le hB hN M))
    (by norm_num : (0:ℝ) < 16)
  have hs := Budget.finite_target k D m B v
  unfold Budget.normalized at hs
  simp only [hs] at h
  exact h

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Terms
