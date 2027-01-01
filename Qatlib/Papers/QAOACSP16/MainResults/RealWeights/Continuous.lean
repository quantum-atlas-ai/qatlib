/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Ideal
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Two levels of probability for arbitrary bounded inputs

There is one measurable set of real inputs of the stated mass.
For every such input and every finite code meeting the precision
bound, fair coins and QAOA measurements give an assignment with
a margin above the original centered baseline.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Terms

open MeasureTheory Grid
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- A selector returns an index in the actual quantum record. -/
abbrev Selector (V : Type) (m N r : ℕ) :=
  (Fin m → Fin (N+1)) → (Fin r → V → Bool) → Fin r

variable {V : Type} {m N k D r : ℕ} {B v : ℝ} (A : Terms V m)

/-- The comparison uses the rounded objective alone. -/
def maximal (B : ℝ) (pick : Selector V m N r) : Prop :=
  ∀ (z : Fin m → Fin (N+1)) (y : Fin r → V → Bool) (i : Fin r), A.grid B z (y i) ≤ A.grid B z (y (pick z y))

variable [Fintype V] [DecidableEq V]

/-- Success on the actual, unrounded objective. -/
def success (k D : ℕ) (B v : ℝ) (pick : Selector V m N (Budget.shots k D B v))
    (w : Fin m → Input B) (z : Fin m → Fin (N+1)) : ℝ :=
  (A.circuit k D B v z).probEvent fun y =>
    Budget.margin k D m B v ≤ A.value (fun i => (w i).val) (y (pick z y))

/-- Any ideal-good rounded input in the conditional support
works for the true energy. This step is uniform in all shots. -/
theorem recover (hB : 0 < B) (hv : 0 < v) (hD : 0 < D)
    (pick : Selector V m (Budget.cells k D B v) (Budget.shots k D B v))
    (hp : A.maximal B pick) (w : Fin m → Input B)
    (z : Fin m → Fin (Budget.cells k D B v + 1))
    (he : A.good k D B v z)
    (hz : 0 < (sample hB (Budget.cells_pos k D B v) w).prob z) :
    1-1/16 ≤ A.success k D B v pick w z := by
  refine he.trans (Generalized.record_mono _ _ _ ?_)
  intro y hy
  have hr : A.grid B z (A.best k D B v z y) ≤ A.grid B z (y (pick z y)) := hp z y _
  have hg := (abs_le.mp (A.grid_error hB (Budget.cells_pos _ _ _ _) w z hz (y (pick z y)))).2
  have hq := Budget.precision k m hD hB hv
  linarith only [hr,hg,hq,hy]

/-- Main transfer from independent real input laws. No finite
support or common marginal assumption is made. -/
theorem real_inputs (hB : 0 < B) (M : Fin m → Measure (Input B))
    [∀ i, IsProbabilityMeasure (M i)] (hc : ∀ i, ∫ x, x.val ∂M i = 0)
    (hw : ∀ i, (A.support i).card ≤ k)
    (hd : ∀ j, (Finset.univ.filter fun i => j ∈ A.support i).card ≤ D)
    (hm : 0 < m) (hk : 0 < k) (hD : 0 < D) (hv : 0 < v) (hvar : v*m ≤ A.mass M)
    (pick : Selector V m (Budget.cells k D B v) (Budget.shots k D B v))
    (hp : A.maximal B pick) :
    let N := Budget.cells k D B v
    let b := bits m N
    ∃ G : Set (Fin m → Input B), MeasurableSet G ∧
      1 - Budget.loss k D m B v ≤ (Measure.pi M).real G ∧
      ∀ w ∈ G, ∀ q : Fin m → Code N b, (∀ i, accurate (q i) (w i)) →
        3/4 ≤ (coins m b).expect (fun s => A.success k D B v pick w (draw q s)) := by
  have hN := Budget.cells_pos k D B v
  refine robust hB hN M (A.good k D B v) (A.success k D B v pick) ?_
    (A.recover hB hv hD pick hp) (A.finite hB hN M hc hw hd hm hk hD hv hvar)
  intro w z
  exact Finset.sum_nonneg fun y _ =>
    Finset.prod_nonneg fun i _ => (A.circuit k D B v z).nonneg (y i)

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Terms
