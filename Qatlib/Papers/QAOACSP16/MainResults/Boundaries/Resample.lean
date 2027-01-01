/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Fresh
public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Average
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Block resampling under arbitrary independent marginals

Exchangeability is used only between two copies of each coordinate.
Distinct coordinates need not have the same distribution.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Boundary

open Dependence Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {m : ℕ} {P : Type} [Fintype P] [DecidableEq P]
variable (p : Fin m → FinDist P)

/-- Average after replacing the coordinates in S by a fresh draw. -/
def project (S : Finset (Fin m)) (f : (Fin m → P) → ℝ) (x : Fin m → P) : ℝ :=
  (independentSampleLaw p).expect fun y => f (patch S x y)

/-- A function unaffected by replacing the indicated block. -/
def ignores (S : Finset (Fin m)) (f : (Fin m → P) → ℝ) : Prop :=
  ∀ x y, f (patch S x y) = f x

/-- Block exchange preserves the expectation over a pair of samples. -/
theorem exchange_pair (S : Finset (Fin m)) (f : (Fin m → P) → (Fin m → P) → ℝ) :
    let L := independentSampleLaw p
    L.expect (fun x => L.expect fun y => f (patch S x y) (patch S y x)) =
      L.expect fun x => L.expect (f x) := by
  let L := independentSampleLaw p
  let w (z : (Fin m → P) × (Fin m → P)) :=
    (L.prob z.1 * L.prob z.2) * f z.1 z.2
  have e := (exchange (P := P) S).sum_comp w
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  have apply_pair (x y : Fin m → P) : exchange S (x,y) = (patch S x y,patch S y x) := rfl
  simp only [w, apply_pair, L, patch_mass] at e
  simpa only [FinDist.expect, Finset.mul_sum, mul_assoc] using e

/-- Resampling a larger block erases every dependence on a smaller one. -/
theorem ignores_project {S T : Finset (Fin m)} (h : T ⊆ S) (f : (Fin m → P) → ℝ) :
    ignores T (project p S f) := by
  intro x y
  apply congrArg (independentSampleLaw p).expect
  funext z
  apply congrArg f
  funext i
  by_cases hi : i ∈ T <;> by_cases hj : i ∈ S <;> simp [patch,hi,hj]
  exact (hj (h hi)).elim

/-- Orthogonality against a test that does not read the coordinates
averaged out by the projection. -/
theorem project_test (S : Finset (Fin m)) (f : (Fin m → P) → ℝ)
    {g : (Fin m → P) → ℝ} (hg : ignores S g) :
    (independentSampleLaw p).expect (fun x => project p S f x * g x) =
      (independentSampleLaw p).expect (fun x => f x * g x) := by
  let L := independentSampleLaw p
  have e := exchange_pair p S (fun x _ => f x * g x)
  simp only [hg _ _, Avg.constant] at e
  refine Eq.trans ?_ e
  apply congrArg L.expect
  funext x
  rw [project,mul_comm,← Avg.mul]
  exact congrArg L.expect (funext fun y => mul_comm _ _)

/-- Successive projections onto disjoint blocks average their union. -/
theorem project_insert {S : Finset (Fin m)} {i : Fin m} (hi : i ∉ S)
    (f : (Fin m → P) → ℝ) :
    project p {i} (project p S f) = project p (insert i S) f := by
  let L := independentSampleLaw p
  funext x
  have e := exchange_pair p {i} (fun y z => f (patch S (patch {i} x y) z))
  refine e.symm.trans ?_
  apply Eq.trans _ (Avg.constant L _)
  apply congrArg L.expect
  funext y
  apply congrArg L.expect
  funext z
  apply congrArg f
  funext j
  by_cases hj : j = i
  · subst j
    simp [patch, hi]
  simp [patch, hj]

/-- Removing all input coordinates leaves their unconditional mean. -/
theorem project_all (f : (Fin m → P) → ℝ) (x : Fin m → P) :
    project p Finset.univ f x = (independentSampleLaw p).expect f := by
  simp [project, show ∀ y : Fin m → P, patch Finset.univ x y = y by
    intro y; funext i; simp [patch]]

/-- Without replacements the original function is recovered. -/
theorem project_empty (f : (Fin m → P) → ℝ) (x : Fin m → P) :
    project p ∅ f x = f x := by
  simp [project, Avg.constant, show ∀ y : Fin m → P, patch ∅ x y = x by
    intro y; funext i; simp [patch]]

end Qatlib.Papers.QAOACSP16.MainResults.Boundary
