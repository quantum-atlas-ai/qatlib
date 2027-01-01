/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Pruning
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Contracting both sides of the central edge

Integrate the paths at the endpoints separately. The remaining two
factors use disjoint vertex sets, and each conditional sum is the
finite message. This proves Eq. (4.12) for the actual selected graph.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message
open SimpleGraph
open Hyper (integral)

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {p k D : ℕ} {u v : V} (β γ : Fin p → ℝ)

private def fixedRoot (G : SimpleGraph V) [G.LocallyFinite] (γ : Fin p → ℝ) (D k : ℕ)
    (u v : V) (a : Bits p) (z : V → Bits p) : ℂ :=
  links γ D (downward G k u v) (Function.update z v a)

private theorem fixed_depends (D k : ℕ) (u v : V) (a : Bits p) :
    depends (branch G k u v) (fixedRoot G γ D k u v a) := by
  intro z w h
  apply down_depends γ D k u v
  intro x hx
  by_cases he : x = v
  · simp [he]
  · simp [he,h x hx]

private theorem root_factor (D : ℕ) (hg : LargeGirth G k) (h : G.Adj u v)
    (a b : Bits p) (z : V → Bits p) :
    let w := Function.update (Function.update z u a) v b
    links γ D (treeEdges G k u v) w * (sgn (w u (middle p)) (w v (middle p)) : ℂ) =
      (link γ D a b * (sgn (a (middle p)) (b (middle p)) : ℂ)) *
        (fixedRoot G γ D k v u a z * fixedRoot G γ D k u v b z) := by
  intro w
  have hu : w u = a := by simp [w,h.ne]
  have hv : w v = b := Function.update_self _ _ _
  have hl : links γ D (downward G k v u) w = fixedRoot G γ D k v u a z := by
    apply down_depends γ D k v u
    intro x hx
    exact Function.update_of_ne (fun e => parent_not_mem hg h.symm (e ▸ hx)) _ _
  have hr : links γ D (downward G k u v) w = fixedRoot G γ D k u v b z := by
    apply down_depends γ D k u v
    intro x hx
    have hn : x ≠ u := fun e => parent_not_mem hg h (e ▸ hx)
    by_cases he : x = v
    · simp [w,he]
    · simp [w,he,hn]
  rw [treeEdges,links_insert γ D (central_not_mem hg h),links_union γ D (downward_disjoint hg h),
    hu,hv,hl,hr]
  ring

variable [Fintype V]

private theorem sum_fixed (hg : LargeGirth G k) (hd : G.IsRegularOfDegree (D+1))
    (h : G.Adj u v) (a b : Bits p) :
    integral β (fun z => fixedRoot G γ D k v u a z * fixedRoot G γ D k u v b z) =
      HD β γ D k a * HD β γ D k b := by
  have ho (z w : V → Bits p) (he : ∀ x, x ∉ branch G k v u → z x = w x) :
      fixedRoot G γ D k u v b z = fixedRoot G γ D k u v b w := by
    apply fixed_depends γ D k u v b
    exact fun x hx => he x (fun hx' => Finset.disjoint_left.mp (halves hg h) hx' hx)
  rw [integral_split β (fixed_depends γ D k v u a) ho]
  exact congrArg₂ (· * ·) (prune β γ hg hd h.symm a) (prune β γ hg hd h b)

/-- After pruning `k` generations on each side, exactly the two
root paths of Eq. (4.12) remain. At the depth in the paper, `k=p`. -/
theorem tree_readout (hg : LargeGirth G k) (hd : G.IsRegularOfDegree (D+1))
    (h : G.Adj u v) :
    expectation β γ (scaledCost D (treeEdges G k u v)) (fun x => (parity x s(u,v) : ℂ)) =
      rootSum β γ D k := by
  rw [path_sum]
  simp only [phase_links,parity_mk,slice]
  change integral β (fun z => links γ D (treeEdges G k u v) z *
    (sgn (z u (middle p)) (z v (middle p)) : ℂ)) = _
  rw [integral_site β u,rootSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_site β v,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_lhs =>
    arg 2; arg 2; arg 2
    ext z
    rw [Function.update_comm h.symm.ne,root_factor γ D hg h a b z]
  rw [integral_factor,sum_fixed β γ hg hd h]
  ring

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
