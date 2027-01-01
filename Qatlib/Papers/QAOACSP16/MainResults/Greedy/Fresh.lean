/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Average

@[expose] public section

/-!
# Sampling a constraint that was unused by the algorithm

The output choice may depend arbitrarily on the other independent
labels. Thus the contribution of any inactive clause, centered by
its own table mean, vanishes even when clauses overlap.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Greedy

open Dependence
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {P X : Type} [Fintype P] [DecidableEq P] {m : ℕ} (p : Fin m → FinDist P)
variable {i : Fin m} {S : Finset (Fin m)}

/-- Multiply a statistic on other coordinates by a fresh,
centered coefficient. -/
theorem cancel {f : (Fin m → P) → ℝ} (g : P → ℝ) (hf : uses S f)
    (hi : i ∉ S) (hg : (p i).expect g = 0) :
    (independentSampleLaw p).expect (fun ω => f ω * g (ω i)) = 0 := by
  have h : uses {i} (fun ω : Fin m → P => g (ω i)) :=
    fun _ _ he => congrArg g (he i (Finset.mem_singleton_self _))
  rw [independent p hf h (Finset.disjoint_singleton_right.mpr hi),
    independentSampleLaw_expect_coord _ i g,hg,mul_zero]

/-- Conditional centering when a label outside S is observed
at a setting computed from labels in S. -/
theorem fresh [Fintype X] {f : (Fin m → P) → X} (g : X → P → ℝ) (hf : uses S f)
    (hi : i ∉ S) (hg : ∀ x, (p i).expect (g x) = 0) :
    (independentSampleLaw p).expect (fun ω => g (f ω) (ω i)) = 0 := by
  classical
  let hit (x : X) (ω : Fin m → P) : ℝ := if f ω = x then 1 else 0
  have he (ω : Fin m → P) : g (f ω) (ω i) = ∑ x, hit x ω * g x (ω i) := by
    simp [hit,ite_mul]
  rw [funext he,Avg.collect _ _ (fun x ω => hit x ω * g x (ω i))]
  refine Finset.sum_eq_zero fun x _ => cancel p (g x) ?_ hi (hg x)
  intro ω ψ hh
  unfold hit
  rw [hf ω ψ hh]

/-- Sum of independent real observations on a selected list of labels. -/
def subtotal (f : Fin m → P → ℝ) (S : Finset (Fin m)) (ω : Fin m → P) :=
  ∑ i ∈ S, f i (ω i)

omit [Fintype P] [DecidableEq P] in
/-- All powers of the partial sum ignore the remaining coordinates. -/
theorem subtotal_uses (f : Fin m → P → ℝ) (S : Finset (Fin m)) (n : ℕ) :
    uses S (fun ω => subtotal f S ω ^ n) := by
  intro ω ψ h
  exact congrArg (· ^ n) (Finset.sum_congr rfl fun j hj => congrArg (f j) (h j hj))

end Qatlib.Papers.QAOACSP16.MainResults.Greedy
