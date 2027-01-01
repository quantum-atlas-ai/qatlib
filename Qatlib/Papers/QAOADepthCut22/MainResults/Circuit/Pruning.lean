/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Messages
public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.SupportTree
public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Weighted
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pruning the actual branches of a regular graph

Hold the incoming path at one vertex fixed. Each child then uses
a disjoint block of variables, so integration gives a product of
equal contributions. This proves Eqs. (4.6)–(4.11) directly for
every number of generations up to the available girth bound.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message
open SimpleGraph
open Hyper (integral)

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {p k D : ℕ} {u v : V} (β γ : Fin p → ℝ)

/-- A branch with a prescribed path at its parent. -/
def subtree (G : SimpleGraph V) [G.LocallyFinite] (γ : Fin p → ℝ) (D k : ℕ)
    (u v : V) (a : Bits p) (z : V → Bits p) : ℂ :=
  link γ D a (z v) * links γ D (downward G k u v) z

theorem down_depends (D k : ℕ) (u v : V) :
    depends (branch G k u v) (links γ D (downward G k u v)) := by
  intro z w h
  exact links_eq γ D _ (fun _ _ he => ⟨h _ (downward_ends he).1,h _ (downward_ends he).2⟩)

theorem subtree_depends (D k : ℕ) (u v : V) (a : Bits p) :
    depends (branch G k u v) (subtree G γ D k u v a) := by
  intro z w h
  rw [subtree,subtree,h _ (root_mem _ _ _ _),down_depends γ D k u v z w h]

/-- The graph product with the root fixed splits over its children. -/
theorem split_children (D : ℕ) (hg : LargeGirth G (k+1)) (u v : V) (a : Bits p)
    (z : V → Bits p) :
    links γ D (downward G (k+1) u v) (Function.update z v a) =
      ∏ w ∈ children G u v, subtree G γ D k v w a z := by
  change links γ D ((children G u v).biUnion (attached G k v)) _ = _
  have hs : ∀ y, links γ D ((children G u v).biUnion (attached G k v)) y =
      ∏ w ∈ children G u v, links γ D (attached G k v w) y :=
    fun _ => Finset.prod_biUnion (attached_disjoint hg u v)
  rw [hs]
  refine Finset.prod_congr rfl fun w hw => ?_
  have h := (mem_children.mp hw).2
  have hg' := hg.mono (Nat.le_succ k)
  rw [attached,links_insert γ D (incoming_not_mem hg' h),Function.update_self,
    Function.update_of_ne h.symm.ne,subtree]
  refine congrArg (_ * ·) (down_depends γ D k v w _ z ?_)
  exact fun i hi => Function.update_of_ne (fun e => parent_not_mem hg' h (e ▸ hi)) _ _

variable [Fintype V]

private theorem integrate_child (a : Bits p)
    (h : ∀ b, integral β (fun z => links γ D (downward G k u v) (Function.update z v b)) =
      HD β γ D k b) : integral β (subtree G γ D k u v a) = incoming β γ D k a := by
  rw [integral_site β v,incoming]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [subtree, Function.update_self]
  rw [integral_factor,h]
  ring

/-- Fix the root site, integrate its descendants and recover precisely
the message at layer `k`. Isolated sites have total weight one. -/
theorem prune (hg : LargeGirth G k) (hd : G.IsRegularOfDegree (D+1))
    (h : G.Adj u v) (a : Bits p) :
    integral β (fun z => links γ D (downward G k u v) (Function.update z v a)) =
      HD β γ D k a := by
  induction k generalizing u v a with
  | zero =>
    simp only [downward,links_empty,Hyper.integral_const]
    rfl
  | succ k ih =>
    have hc (w) (hw : w ∈ children G u v) :
        integral β (subtree G γ D k v w a) = incoming β γ D k a :=
      integrate_child β γ a (ih (hg.mono (Nat.le_succ k)) (mem_children.mp hw).2)
    simp only [split_children γ D hg]
    rw [integral_product β (siblings hg u v) (fun w _ => subtree_depends γ D k v w a),
      Finset.prod_congr rfl hc, Finset.prod_const,children_card hd h,hd_exponential]

/-- Eq. (4.8) with any subtree depth and a fixed external parent. -/
theorem subtree_integral (hg : LargeGirth G k) (hd : G.IsRegularOfDegree (D+1))
    (h : G.Adj u v) (a : Bits p) :
    integral β (subtree G γ D k u v a) = incoming β γ D k a :=
  integrate_child β γ a (prune β γ hg hd h)

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
