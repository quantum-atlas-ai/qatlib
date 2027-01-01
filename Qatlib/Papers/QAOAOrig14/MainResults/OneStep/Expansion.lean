/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.CostState
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One-layer edge expansion before any graph specialization

The four terms here retain the actual cost and joint amplitude of
each string with the corresponding flipped string.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] [Fintype V] {u v : V}

namespace OneStep


open Definitions

/-- Average of an endpoint parity times the phase difference under
the indicated change of string. -/
def term (c : (V → Bool) → ℝ) (γ : ℝ) (u v : V)
    (F : (V → Bool) → (V → Bool)) : ℂ :=
  avg fun x => (sgn (x u) (x v) : ℂ) * phase c γ x (F x)

/-- At a diagonal preparation cost, the parity measurement is a
linear combination of precisely four phase averages. -/
theorem expansion (c : (V → Bool) → ℝ) (β γ : ℝ) (h : u ≠ v) :
    ((∑ x, probability (single β) (single γ) c x * parity x s(u,v) : ℝ) : ℂ) =
      (Real.cos (2*β) : ℂ)^2 * term c γ u v id -
        Complex.I * Real.cos (2*β) * Real.sin (2*β) *
          (term c γ u v (toggle u) + term c γ u v (toggle v)) -
        (Real.sin (2*β) : ℂ)^2 * term c γ u v (toggle v ∘ toggle u) := by
  rw [read_prepared,dotProduct]
  simp only [term,avg,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply,parity_action h]
  simp only [Function.comp_apply,id_eq]
  have he (y) : star (plus V x) * plus V x *
      ((sgn (x u) (x v) : ℂ) * phase c γ x y) =
        (sgn (x u) (x v) : ℂ) * (star (prepared c γ x) * prepared c γ y) := by
    rw [density]
    ring
  simp only [he]
  ring

/-- Interchanging the marked endpoints does not change the parity. -/
theorem term_swap (c : (V → Bool) → ℝ) (γ : ℝ) (u v : V)
    (F : (V → Bool) → (V → Bool)) : term c γ u v F = term c γ v u F := by
  unfold term
  exact congrArg avg (funext fun x => by rw [Message.sgn_symm])

end OneStep

end Qatlib.Papers.QAOAOrig14.MainResults
