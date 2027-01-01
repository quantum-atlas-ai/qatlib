/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Difference
public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Branches
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cost phase for two adjacent flipped endpoints

When both endpoints flip, the phase of their connecting edge cancels.
Every other term of the original graph is accounted for once.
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

private theorem bridge (γ : ℝ) (a b : Bool) :
    link γ a b * link γ b (!a) = 1 := by
  have he : sgn b (!a) = -sgn a b := by
    cases a <;> cases b <;> norm_num [sgn]
  unfold link
  rw [← Complex.exp_add,he,Complex.ofReal_neg,mul_neg,add_neg_cancel,Complex.exp_zero]

variable {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet]

omit [Fintype V] [Fintype G.edgeSet] in
/-- The marked edge cancels between the two consecutive single-site
phase ratios. All other links use the unflipped string. -/
theorem erase_factors (γ : ℝ) (h : G.Adj u v) (x : V → Bool) :
    fan γ u (G.neighborFinset u) x * fan γ v (G.neighborFinset v) (toggle u x) =
      fan γ u ((G.neighborFinset u).erase v) x *
      fan γ v ((G.neighborFinset v).erase u) x := by
  have hv := (G.mem_neighborFinset u v).mpr h
  have hu := (G.mem_neighborFinset v u).mpr h.symm
  have hs : fan γ u (G.neighborFinset u) x =
      link γ (x u) (x v) * fan γ u ((G.neighborFinset u).erase v) x :=
    (Finset.mul_prod_erase _ (fun i => link γ (x u) (x i)) hv).symm
  have ht (y : V → Bool) : fan γ v (G.neighborFinset v) y =
      link γ (y v) (y u) * fan γ v ((G.neighborFinset v).erase u) y :=
    (Finset.mul_prod_erase _ (fun i => link γ (y v) (y i)) hu).symm
  rw [hs,ht,fan_fixed γ h.ne (Finset.notMem_erase _ _) x,mul_mul_mul_comm]
  simp only [toggle,Function.update_of_ne h.ne.symm,Function.update_self,bridge,one_mul]

omit [Fintype V] in
/-- The exact two-flip phase in the physical circuit. -/
theorem double_phase (γ : ℝ) (h : G.Adj u v) (x : V → Bool) :
    Complex.exp (Complex.I * γ * ((cut G.edgeFinset x -
      cut G.edgeFinset (toggle v (toggle u x)) : ℝ) : ℂ)) =
      fan γ u ((G.neighborFinset u).erase v) x *
      fan γ v ((G.neighborFinset v).erase u) x := by
  rw [← erase_factors γ h,← single_phase,← single_phase,← Complex.exp_add]
  congr 1
  push_cast
  ring

end OneStep

end Qatlib.Papers.QAOAOrig14.MainResults
