/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Double
public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Expansion
public import Qatlib.Papers.QAOAOrig14.MainResults.Cubic.CommonCount

@[expose] public section

/-!
# Phase averages on a given finite simple graph

Put the full neighborhood back into the result. The exponent of the
ordinary cosine counts neighbors which meet exactly one endpoint,
with both marked vertices excluded.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] [Fintype V] {u v : V}

namespace OneStep


open Definitions Cubic
variable {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet]

omit [Fintype V] [Fintype G.edgeSet] in
private theorem erased (G : SimpleGraph V) [G.LocallyFinite] (u v : V) :
    (G.neighborFinset u).erase v ∩ (G.neighborFinset v).erase u =
      G.neighborFinset u ∩ G.neighborFinset v := by
  ext i
  simp only [Finset.mem_inter,Finset.mem_erase,SimpleGraph.mem_neighborFinset]
  exact ⟨fun h => ⟨h.1.2,h.2.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.1.ne.symm,h.2⟩⟩

/-- The identity term vanishes by uniform parity cancellation. -/
theorem identity_term (c : (V → Bool) → ℝ) (γ : ℝ) (h : u ≠ v) :
    term c γ u v id = 0 := by
  simp only [term,phase,id_eq,sub_self,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
  exact bare h

/-- The term with a single endpoint flipped depends only on its degree. -/
theorem single_term (γ : ℝ) (h : G.Adj u v) :
    term (cut G.edgeFinset) γ u v (toggle u) =
      (Real.cos γ : ℂ)^(G.degree u - 1) * (-Complex.I * Real.sin γ) := by
  simp only [term,phase,single_phase]
  rw [one_flip γ _ (by simp) ((G.mem_neighborFinset u v).mpr h),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- Only common neighbors affect the doubled-angle factor in the
two-flip term. The remaining powers record the two private counts. -/
theorem double_term (γ : ℝ) (h : G.Adj u v) :
    term (cut G.edgeFinset) γ u v (toggle v ∘ toggle u) =
      (Real.cos γ : ℂ)^(G.degree u - 1 + (G.degree v - 1) -
        2 * commonCount G s(u,v)) *
        (((Real.cos (2*γ) : ℂ)^commonCount G s(u,v) - 1) / 2) := by
  let s := (G.neighborFinset u).erase v
  let t := (G.neighborFinset v).erase u
  have hs : s.card = G.degree u - 1 := by
    unfold s
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr h),
      SimpleGraph.card_neighborFinset_eq_degree]
  have ht : t.card = G.degree v - 1 := by
    unfold t
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr h.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
  have hi : (s ∩ t).card = commonCount G s(u,v) :=
    congrArg Finset.card (erased G u v)
  have ha := Finset.card_sdiff_add_card_inter s t
  have hb := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at hb
  have hc : (s \ t).card + (t \ s).card =
      G.degree u - 1 + (G.degree v - 1) - 2 * commonCount G s(u,v) := by omega
  simp only [term,phase,Function.comp_apply,double_phase γ h]
  change pair γ u v s t = _
  rw [two_flip γ h.ne s t (by simp [s]) (by simp [s]) (by simp [t]) (by simp [t]),hc,hi]

end OneStep

end Qatlib.Papers.QAOAOrig14.MainResults
