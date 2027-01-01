/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Tensorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-coordinate cancellation in the deleted-frequency terms

The weight of term i is independent of the response with i omitted.
For i ≠ j the product of responses has two independent cancellations,
one for each of i and j.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Boundary

open Dependence Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {m : ℕ} {P : Type} [Fintype P] [DecidableEq P]
variable (p : Fin m → FinDist P) {i j : Fin m}

omit [Fintype P] [DecidableEq P] in
/-- A test invariant under replacement of i depends only on other indices. -/
theorem other {f : (Fin m → P) → ℝ} (h : ignores {i} f) :
    uses (Finset.univ.erase i) f := by
  intro x y hxy
  have e : patch {i} x y = y := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [patch]
    simpa [patch,hj] using hxy j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
  exact (h x y).symm.trans (congrArg f e)

/-- A fresh weight annihilates the expectation of any test of the other
coordinates. The weight can have an arbitrary centered finite law. -/
theorem fresh {a : P → ℝ} (ha : (p i).expect a = 0)
    {f : (Fin m → P) → ℝ} (hf : ignores {i} f) :
    (independentSampleLaw p).expect (fun x => a (x i) * f x) = 0 := by
  simp_rw [mul_comm (a _)]
  exact Greedy.cancel p a (other hf) (Finset.notMem_erase _ _) ha

/-- Each response can be replaced by its change upon removing the
opposite coordinate in a cross moment. -/
theorem double_delete (hij : i ≠ j) {a b : P → ℝ}
    (ha : (p i).expect a = 0) (hb : (p j).expect b = 0)
    {f g r s : (Fin m → P) → ℝ}
    (hf : ignores {i} f) (hg : ignores {j} g) (hr : ignores {j} r)
    (hs : ignores {i} s) (hs' : ignores {j} s) :
    let L := independentSampleLaw p
    L.expect (fun x => a (x i) * f x * (b (x j) * g x)) =
      L.expect (fun x => a (x i) * (f x - r x) * (b (x j) * (g x - s x))) := by
  let L := independentSampleLaw p
  have e : L.expect (fun x => a (x i) * (f x * (b (x j) * s x))) = 0 := by
    apply fresh p ha
    intro x y
    simp only [hf x y, hs x y, show patch {i} x y j = x j by simp [patch,hij.symm]]
  have t : L.expect (fun x => b (x j) * ((g x - s x) * (a (x i) * r x))) = 0 := by
    apply fresh p hb
    intro x y
    simp only [hg x y, hs' x y, hr x y,
      show patch {j} x y i = x i by simp [patch,hij]]
  have identity (x : Fin m → P) :
      a (x i) * f x * (b (x j) * g x) =
        a (x i) * (f x - r x) * (b (x j) * (g x - s x)) +
          a (x i) * (f x * (b (x j) * s x)) +
          b (x j) * ((g x - s x) * (a (x i) * r x)) := by ring
  unfold L at e t
  simp only [funext identity,Avg.add,e,t,add_zero]

end Qatlib.Papers.QAOACSP16.MainResults.Boundary
