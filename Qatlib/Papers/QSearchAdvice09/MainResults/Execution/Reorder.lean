/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Minimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Classical cost in arbitrary address order

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset

namespace Deterministic
variable {n : ℕ} (σ : Equiv.Perm (Fin n))

/-- Give each physical address its new rank. Both subtrees are kept. -/
def reorder : Tree n → Tree n
  | .report i => .report (σ.symm i)
  | .query i yes no => .query (σ.symm i) (reorder yes) (reorder no)

theorem reordered (t : Tree n) (x : Fin n) :
    run (reorder σ t) (some x) =
      (σ.symm (run t (some (σ x))).1,(run t (some (σ x))).2) := by
  induction t with
  | report i => rfl
  | query i y z hy hz =>
    by_cases h : i = σ x
    · simp [reorder,run,h,hy]
    · have hh : σ.symm i ≠ x := fun e => h (by rw [← e,Equiv.apply_symm_apply])
      simp [reorder,run,h,hh,hz]

theorem relabel {p : Fin n → ℝ} {r : ℝ} (h : r ∈ costs p) :
    r ∈ costs (p ∘ σ) := by
  obtain ⟨t,ht,rfl⟩ := h
  refine ⟨reorder σ t,fun x => ?_,?_⟩
  · simp [reordered,ht (σ x)]
  · simp only [charge,average,reordered]
    exact Equiv.sum_comp σ (fun x => p x * (run t (some x)).2)

theorem invariant (p : Fin n → ℝ) : optimum (p ∘ σ) = optimum p := by
  unfold optimum
  congr 1
  ext r
  refine ⟨fun h => ?_,relabel σ⟩
  have he : (p ∘ σ) ∘ σ.symm = p := by ext i;simp
  exact he ▸ relabel σ.symm (p := p ∘ σ) h

/-- For arbitrary initial order subtract the probability of a least likely
label, after sorting. Tie breaking does not affect the optimum. -/
theorem ranked (τ : Equiv.Perm (Fin (n+1))) {p : Fin (n+1) → ℝ}
    (hp : IsProbDist (n+1) p) (ho : Antitone (p ∘ τ)) :
    optimum p = classicalAverageQueries (p ∘ τ) - p (τ (Fin.last n)) := by
  rw [← invariant τ p]
  exact optimum_eq ⟨fun x => hp.1 (τ x),(Equiv.sum_comp τ p).trans hp.2⟩ ho

end Deterministic

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
