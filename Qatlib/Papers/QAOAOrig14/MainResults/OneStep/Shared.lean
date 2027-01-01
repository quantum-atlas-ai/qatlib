/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Fan
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Averaging over neighbors common to both marked vertices

An exact doubled-angle factor survives when the observed bits agree.
Opposite observed bits cancel both phases identically.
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

/-- Average the endpoint parity with c doubled-angle factors. -/
theorem retained (γ : ℝ) (h : u ≠ v) (c : ℕ) :
    avg (fun x : V → Bool => (sgn (x u) (x v) : ℂ) * shared γ (x u) (x v)^c) =
      ((Real.cos (2*γ) : ℂ)^c - 1) / 2 := by
  rw [← avg_const (V := V) (((Real.cos (2*γ) : ℂ)^c - 1) / 2)]
  refine by_toggle v _ _ fun x => ?_
  simp only [toggle,Function.update_of_ne h,Function.update_self]
  cases x u <;> cases x v <;> simp [sgn,shared] <;> ring

/-- The s shared neighbors contribute exactly a power at twice the
cost angle. No assumption is made on the edges between these neighbors. -/
theorem shared_average (γ : ℝ) (h : u ≠ v) (s : Finset V) (hu : u ∉ s) (hv : v ∉ s) :
    avg (fun x : V → Bool => (sgn (x u) (x v) : ℂ) *
      (fan γ u s x * fan γ v s x)) =
      ((Real.cos (2*γ) : ℂ)^s.card - 1) / 2 := by
  have hn (i) (hi : i ∈ s) : u ≠ i := fun e => hu (e.symm ▸ hi)
  have hm (i) (hi : i ∈ s) : v ≠ i := fun e => hv (e.symm ▸ hi)
  simp only [fan,← Finset.prod_mul_distrib]
  refine Eq.trans (eliminate s (fun x => (sgn (x u) (x v) : ℂ))
    (fun i x => link γ (x u) (x i) * link γ (x v) (x i))
    (fun _ x => shared γ (x u) (x v)) ?_ ?_ ?_ ?_) ?_
  · intro i hi x
    simp [toggle,hn i hi,hm i hi]
  · intro i hi j _ hij x
    simp [toggle,hn i hi,hm i hi,hij.symm]
  · intro i hi j _ _ x
    simp [toggle,hn i hi,hm i hi]
  · intro i hi x
    simp only [toggle,Function.update_of_ne (hn i hi),Function.update_of_ne (hm i hi),
      Function.update_self]
    exact shared_sum _ _ _ _
  · simp only [Finset.prod_const]
    exact retained γ h _

end OneStep

end Qatlib.Papers.QAOAOrig14.MainResults
