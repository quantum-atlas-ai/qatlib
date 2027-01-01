/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Fan
public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Model
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cut differences computed from the original unordered edge set

An edge not incident on the flipped site contributes zero. The
remaining terms are reindexed without doubling any undirected edge.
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

omit [Fintype V] in
private theorem rest {e : Sym2 V} (h : u ∉ e) (x : V → Bool) :
    parity (toggle u x) e = parity x e := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    have hi : i ≠ u := fun he => h (he ▸ Sym2.mem_mk_left i j)
    have hj : j ≠ u := fun he => h (he ▸ Sym2.mem_mk_right i j)
    simp only [parity_mk,toggle,Function.update_of_ne hi,Function.update_of_ne hj]

variable (G : SimpleGraph V) [G.LocallyFinite] [Fintype G.edgeSet]

omit [Fintype V] in
/-- Difference of the cut before and after toggling one qubit. -/
theorem difference (u : V) (x : V → Bool) :
    cut G.edgeFinset x - cut G.edgeFinset (toggle u x) =
      -∑ v ∈ G.neighborFinset u, sgn (x u) (x v) := by
  let d := fun e => (1 - parity x e)/2 - (1 - parity (toggle u x) e)/2
  have he : ∑ e ∈ G.edgeFinset, d e =
      ∑ e ∈ G.edgeFinset.filter (u ∈ ·), d e := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro e he hn
    have h : u ∉ e := fun h => hn (Finset.mem_filter.mpr ⟨he,h⟩)
    simp [d,rest h]
  rw [cut,cut,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  refine he.trans ?_
  symm
  apply Finset.sum_bij (fun i _ => s(u,i))
  · intro i hi
    exact Finset.mem_filter.mpr ⟨by simpa using hi,by simp⟩
  · intro i _ j _ h
    rcases Sym2.eq_iff.mp h with he|he
    · exact he.2
    · exact he.2.trans he.1
  · intro e he
    obtain ⟨he,h⟩ := Finset.mem_filter.mp he
    obtain ⟨i,rfl⟩ := Sym2.mem_iff_exists.mp h
    exact ⟨i,by simpa using he,rfl⟩
  · intro i hi
    have h : i ≠ u := (G.mem_neighborFinset u i |>.mp hi).ne.symm
    simp only [d,parity_mk,toggle,Function.update_self,Function.update_of_ne h]
    cases x u <;> cases x i <;> norm_num [sgn]

omit [Fintype V] in
/-- The phase ratio for a single flipped endpoint factors over precisely
the neighbor set of that vertex. -/
theorem single_phase (γ : ℝ) (u : V) (x : V → Bool) :
    Complex.exp (Complex.I * γ * ((cut G.edgeFinset x -
      cut G.edgeFinset (toggle u x) : ℝ) : ℂ)) = fan γ u (G.neighborFinset u) x := by
  rw [difference,Complex.ofReal_neg,Complex.ofReal_sum,mul_neg,← neg_mul,← neg_mul,
    Finset.mul_sum,Complex.exp_sum]
  rfl

end OneStep

end Qatlib.Papers.QAOAOrig14.MainResults
