/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Algebra

@[expose] public section

/-!
# Finite symbolic accumulation of paired paths
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open Optimization
namespace ComplexExpr
variable {p : ℕ} {ι : Type}

/-- Embed any rational constant in the complex expressions. -/
theorem rat (q : ℚ) : ComplexExpr (fun _ : Angles p => (q : ℂ)) := by
  simpa using ofReal (RealExpr.rat (p := p) q)

/-- Finite sums preserve exact representation, including the empty sum. -/
theorem sum (s : Finset ι) (f : ι → Angles p → ℂ)
    (h : ∀ i ∈ s, ComplexExpr (f i)) :
    ComplexExpr (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (rat (p := p) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

/-- Finite products preserve exact representation, including depth zero. -/
theorem prod (s : Finset ι) (f : ι → Angles p → ℂ)
    (h : ∀ i ∈ s, ComplexExpr (f i)) :
    ComplexExpr (fun a => ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (rat (p := p) 1)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

/-- A nonnegative integral power keeps all coefficients rational. -/
theorem pow {f : Angles p → ℂ} (hf : ComplexExpr f) (n : ℕ) :
    ComplexExpr (fun a => f a ^ n) := by
  induction n with
  | zero => simpa using (rat (p := p) 1)
  | succ n ih => simp only [pow_succ];exact ih.mul hf

end ComplexExpr

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
