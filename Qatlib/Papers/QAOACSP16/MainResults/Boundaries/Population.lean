/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Finite
public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Procedure

@[expose] public section

/-!
# From finite resampling to arbitrary independent real coefficients

The input may have different laws on different terms. The good set for
true weights works simultaneously for all sufficiently accurate bit
strings. Neither its definition nor the rounding procedure requires
querying those laws.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Boundary

open RealWeights RealWeights.Grid RealWeights.Quadratic MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

variable {V : Type} [Fintype V] [DecidableEq V] {m N K k D : ℕ} {B v : ℝ}
variable (A : Terms V m)

/-- The unbiased rounded inputs retain both the second moment floor and
injectivity of the support map. -/
theorem rounded_event (hB : 0 < B) (hN : 0 < N) (M : Fin m → Measure (Input B))
    [∀ i, IsProbabilityMeasure (M i)] (hc : ∀ i, ∫ x, x.val ∂M i = 0)
    (hi : Function.Injective A.support)
    (hw : ∀ i, (A.support i).card ≤ k)
    (hd : ∀ j, (Finset.univ.filter fun i => j ∈ A.support i).card ≤ D)
    (hm : 0 < m) (hD : 0 < D) (hv : 0 < v) (hvar : v*m ≤ A.mass M) :
    1 - loss k (Budget.normalized B v) / m ≤
      eventMass (independentSampleLaw fun i => rounded hB hN (M i)) (A.good k D B v) := by
  have h := finite (A.drive hB hN M) hB (A.amplitude hB hN M)
    (A.centered hB hN M hc) hi hd hw hm hD hv (hvar.trans (A.mass_le hB hN M))
    (by norm_num : (0:ℝ) < 16)
  have hs := Budget.finite_target k D m B v
  unfold Budget.normalized at hs
  simp only [hs] at h
  exact h

/-- Input failure probability bound after transferring from rounded
instances and keeping a constant conditional probability of success. -/
def risk (k m : ℕ) (B v : ℝ) := 16 * (loss k (Budget.normalized B v) / m)

/-- The same rounded measurement and comparison rule succeeds with
conditional probability at least three quarters on a set of true
weights of probability at least one minus the reciprocal-size error. -/
theorem guaranteed (p : Pattern m) (hp : describes p K A)
    (hB : 0 < B) (M : Fin m → Measure (Input B)) [∀ i, IsProbabilityMeasure (M i)]
    (hc : ∀ i, ∫ x, x.val ∂M i = 0) (hi : Function.Injective A.support)
    (hw : ∀ i, (A.support i).card ≤ k)
    (hd : ∀ j, (Finset.univ.filter fun i => j ∈ A.support i).card ≤ D)
    (hm : 0 < m) (hD : 0 < D) (hv : 0 < v) (hvar : v*m ≤ A.mass M) :
    let N := Budget.cells k D B v
    let b := bits m N
    ∃ G : Set (Fin m → Input B), MeasurableSet G ∧
      1 - risk k m B v ≤ (Measure.pi M).real G ∧
      ∀ w ∈ G, ∀ q : Fin m → Code N b, (∀ i, accurate (q i) (w i)) →
        3/4 ≤ A.conditional p K k D B v w q := by
  have hN := Budget.cells_pos k D B v
  let pick := select (N := Budget.cells k D B v) p K A.support (Budget.shots_pos k D B v)
  have hp' : A.maximal B pick := Quadratic.maximal p K (Budget.shots_pos _ _ _ _) hp hB hN
  refine robust hB hN M (A.good k D B v) (A.success k D B v pick) ?_
    (A.recover hB hv hD pick hp') (rounded_event A hB hN M hc hi hw hd hm hD hv hvar)
  intro w z
  exact Finset.sum_nonneg fun y _ =>
    Finset.prod_nonneg fun i _ => (A.circuit k D B v z).nonneg (y i)

end Qatlib.Papers.QAOACSP16.MainResults.Boundary
