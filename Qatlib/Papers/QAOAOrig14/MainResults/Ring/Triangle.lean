/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Odd
public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Edge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The smallest odd-boundary example

On the triangle the proposed expression gives 9/4. A direct
evaluation of the one-layer circuit gives a true maximum of 2.
This also supplies all deeper maxima by monotonicity.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open SimpleGraph Optimization OneStep

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] (hd : G.IsRegularOfDegree 2) (hn : Fintype.card V = 3)
include hd hn

/-- Every edge of the three-site ring has exactly one common neighbor. -/
theorem triangle_common {u v : V} (h : G.Adj u v) : Cubic.commonCount G s(u,v) = 1 := by
  have he (x : V) : G.neighborFinset x = Finset.univ.erase x := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun y hy => Finset.mem_erase.mpr
        ⟨((G.mem_neighborFinset x y).mp hy).ne.symm,Finset.mem_univ _⟩
    · rw [card_neighborFinset_eq_degree,hd,Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,hn]
  have hs : G.neighborFinset u ∩ G.neighborFinset v = (G.neighborFinset u).erase v := by
    rw [he v]
    ext x
    simp [and_comm]
  rw [Cubic.commonCount_mk,hs,Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr h),
    card_neighborFinset_eq_degree,hd]

omit hd hn in
private theorem triangle_value :
    formula Cubic.costAngle (Cubic.costAngle/2) 2 2 1 = 2/3 := by
  obtain ⟨hs,hc,h₂,_,_⟩ := Cubic.angle_values
  have h₁ : Real.sin Cubic.costAngle ^ 2 = 1/3 := by
    rw [hs,div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [formula,show 4*(Cubic.costAngle/2) = 2*Cubic.costAngle by ring,
    show 2*(Cubic.costAngle/2) = Cubic.costAngle by ring,Real.sin_two_mul,h₂]
  norm_num
  ring_nf
  rw [h₁,hc]
  norm_num

variable [Fintype G.edgeSet]

/-- A feasible pair of angles cuts an expected two edges. -/
theorem triangle_mean :
    (Graph.instanceOf G).mean (single (Cubic.costAngle/2)) (single Cubic.costAngle) = 2 := by
  have he (e : Sym2 V) (h : e ∈ G.edgeFinset) :
      Graph.edgeScore G (single (Cubic.costAngle/2)) (single Cubic.costAngle) e = 2/3 := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      have ha : G.Adj u v := mem_edgeFinset.mp h
      rw [arbitrary_edge _ _ ha,hd,hd,triangle_common hd hn ha,triangle_value]
  rw [Graph.mean_sum,Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,edge_number hd,hn]
  norm_num

/-- The triangle reaches the combinatorial optimum at p = 1 already. -/
theorem triangle_maximum (hc : G.Connected) (p : ℕ) (hp : 1 ≤ p) :
    maximum (Graph.instanceOf G) p = 2 := by
  have ha : (single (Cubic.costAngle/2),single Cubic.costAngle) ∈ box 1 := by
    obtain ⟨⟨h₁,h₂⟩,_⟩ := Cubic.angles_allowed
    exact ⟨⟨fun _ => div_nonneg h₁ (by norm_num),fun _ => h₁⟩,fun _ => by
      change Cubic.costAngle/2 ≤ Real.pi
      linarith only [h₂],fun _ => h₂⟩
  apply le_antisymm
  · refine (maximum_le_best _ p).trans ?_
    rw [best_eq hd hc,hn]
    norm_num [Nat.even_iff]
  · refine le_trans ?_ (depth_monotone _ hp)
    have hl := le_maximum (Graph.instanceOf G) ha
    simp only [objective,triangle_mean hd hn] at hl
    exact hl

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
