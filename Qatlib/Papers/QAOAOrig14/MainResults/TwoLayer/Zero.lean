/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Optimum

@[expose] public section

/-!
# The baseline of the depth-two tree response

All zero angles leave the uniform product state unchanged. Toggling
one endpoint pairs crossing and noncrossing strings with equal weights.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace TwoLayer

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

open Graph Optimization

variable [Fintype V]

private theorem zero_weight (E : Finset (Sym2 V)) (x y : V → Bool) :
    probability (p := 2) 0 0 (cut E) x = probability (p := 2) 0 0 (cut E) y := by
  simp [probability,state,circuit,step,evolve,plus]

/-- At zero angles any edge joining distinct sites has expectation one half. -/
theorem zero_value (E : Finset (Sym2 V)) {u v : V} (h : u ≠ v) :
    (value (p := 2) 0 0 E s(u,v)).re = 1/2 := by
  let p := probability (p := 2) 0 0 (cut E)
  let f := fun x => p x * score s(u,v) x
  let t : Equiv.Perm (V → Bool) := ⟨toggle u,toggle u,toggle_twice u,toggle_twice u⟩
  have he (x) : f x + f (t x) = p x := by
    have hw : p (t x) = p x := zero_weight E _ _
    simp only [f,hw,score,cut_indicator]
    change _ + p x * (if toggle u x u = toggle u x v then 0 else 1) = _
    simp only [toggle,Function.update_self,Function.update_of_ne h.symm]
    cases x u <;> cases x v <;> simp
  have hs := congrArg (fun g : (V → Bool) → ℝ => ∑ x, g x) (funext he)
  change ∑ x, (f x + f (t x)) = ∑ x, p x at hs
  have hp : ∑ x, p x = 1 := probability_total _ _ _
  rw [Finset.sum_add_distrib,Equiv.sum_comp t f,hp] at hs
  rw [value,expectation_born,Complex.re_sum]
  simp only [← Complex.ofReal_mul,Complex.ofReal_re]
  change ∑ x, f x = _
  linarith

/-- The all-zero tree circuit gives the fair-cut baseline. -/
theorem response_zero : response 0 0 = 1/2 := by
  unfold response center
  apply zero_value
  exact numbering.injective.ne (by simp)

/-- A simple explicit lower bound on the optimized response. -/
theorem optimum_half : 1/2 ≤ optimum := by
  have h₀ : ((0 : Fin 2 → ℝ),(0 : Fin 2 → ℝ)) ∈ box 2 := zero_in_box
  have h := le_optimum h₀
  simp only [response_zero] at h
  exact h

/-- Strict positivity gives a strict improvement if the classical
cut fraction stays uniformly below one. -/
theorem optimum_pos : 0 < optimum := lt_of_lt_of_le (by norm_num) optimum_half

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
