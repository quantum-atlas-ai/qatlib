/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Resample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quadratic control by deleting coordinates

A comparison function for coordinate i may be any statistic that does not
read i. The entrywise estimates used below are deterministic functions
of all the surviving coordinates.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Boundary

open Dependence Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {m : ℕ} {P : Type} [Fintype P] [DecidableEq P]
variable (p : Fin m → FinDist P)

/-- Account for one coordinate in a sequence of projections. -/
theorem peel {S : Finset (Fin m)} {i : Fin m} (hi : i ∉ S)
    (f g : (Fin m → P) → ℝ) (hg : ignores {i} g) :
    let L := independentSampleLaw p
    L.expect (fun x => project p S f x ^ 2) ≤
      L.expect (fun x => project p (insert i S) f x ^ 2) +
      L.expect (fun x => (f x - g x)^2) := by
  let L := independentSampleLaw p
  let r := project p S f
  let s := project p (insert i S) f
  let d x := r x - s x
  have hd : ignores S d := by
    intro x y
    exact congrArg₂ (· - ·)
      (ignores_project p (Finset.Subset.refl S) f x y)
      (ignores_project p (Finset.subset_insert i S) f x y)
  have e : L.expect (fun x => r x * d x) = L.expect (fun x => f x * d x) :=
    project_test p S f hd
  have u : L.expect (fun x => s x * g x) = L.expect (fun x => r x * g x) := by
    have h := project_test p {i} (project p S f) hg
    rw [project_insert p hi] at h
    exact h
  have q (x) : r x ^ 2 ≤ s x ^ 2 + (f x - g x)^2 +
      2 * ((r x * d x - f x * d x) + (r x * g x - s x * g x)) := by
    unfold d
    nlinarith only [sq_nonneg (f x - g x - (r x - s x))]
  have b := Avg.mono L q
  rw [Avg.add,Avg.add,Avg.mul,Avg.add,Avg.sub,Avg.sub,e,u] at b
  change L.expect (fun x => r x ^ 2) ≤ L.expect (fun x => s x ^ 2) + _
  linarith only [b]

/-- Removing several coordinates is charged one deletion at a time. -/
theorem project_bound (f : (Fin m → P) → ℝ) (g : Fin m → (Fin m → P) → ℝ)
    (hg : ∀ i, ignores {i} (g i)) (S : Finset (Fin m)) :
    let L := independentSampleLaw p
    L.expect (fun x => f x ^ 2) ≤ L.expect (fun x => project p S f x ^ 2) +
      ∑ i ∈ S, L.expect (fun x => (f x - g i x)^2) := by
  induction S using Finset.induction_on with
  | empty => simp [project_empty]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have h := peel p hi f (g i) (hg i)
    linarith only [h,ih]

/-- A finite Efron–Stein estimate in terms of arbitrary deletion functions. -/
theorem tensorization (f : (Fin m → P) → ℝ) (g : Fin m → (Fin m → P) → ℝ)
    (hg : ∀ i, ignores {i} (g i)) :
    let L := independentSampleLaw p
    L.expect (fun x => f x ^ 2) ≤ (L.expect f)^2 +
      ∑ i, L.expect (fun x => (f x - g i x)^2) := by
  simpa only [project_all,Avg.constant] using project_bound p f g hg Finset.univ

end Qatlib.Papers.QAOACSP16.MainResults.Boundary
