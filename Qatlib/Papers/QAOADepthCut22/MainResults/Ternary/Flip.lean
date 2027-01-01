/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Matrix

@[expose] public section

/-!
# Symmetry of the two unmatched root branches

Complementing all bits leaves an unmodified edge and an unmodified
site weight unchanged. It exchanges the orientations of the last
mismatched pair and reverses the sign of a single earlier mark.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Definitions Message

/-- Reverse the signs of both spins in the pair. -/
def opposite (x : Site) : Site := (!x.1,!x.2)

/-- Reverse every spin in the chain. -/
def mirror (k : ℕ) : (Fin k → Site) ≃ (Fin k → Site) where
  toFun x i := opposite (x i)
  invFun x i := opposite (x i)
  left_inv x := by funext i; simp [opposite]
  right_inv x := by funext i; simp [opposite]

private theorem opposite_spin (b : Bool) : spin (!b) = -spin b := by
  cases b <;> simp [spin]

namespace Input

variable (P : Input)

private theorem pair_same (j : ℕ) (x : Site) :
    P.chain.single j (opposite x) = P.chain.single j x := by
  simp [chain,opposite,zz_both]

private theorem mix_same (b : ℝ) (x y : Site) :
    mix b (opposite x) (opposite y) = mix b x y := by
  simp only [opposite,mix,q_flip]

private theorem link_same (i j : ℕ) (x : Site) (b : Bool) :
    P.chain.link i j (opposite x) (!b) = P.chain.link i j x b := by
  simp only [chain,opposite,opposite_spin]
  congr 1
  ring

private theorem edge_same (i j : ℕ) (x y : Site) :
    P.chain.edge i j (opposite x) (key (opposite y)) =
      P.chain.edge i j x (key y) := by
  by_cases h : y.1 = y.2
  · simp [opposite,key,h,Chain.edge]
  · have he : key (opposite y) = some (!y.1) := by simp [opposite,key,h]
    rw [he,show key y = some y.1 by simp [key,h]]
    exact P.link_same i j x y.1

theorem path_same {t : ℕ} (x : Fin (t+1) → Site) :
    P.chain.path t (mirror _ x) = P.chain.path t x := by
  simp only [Chain.path,mirror,Equiv.coe_fn_mk,pair_same,mix_same,edge_same]

theorem other_links {t : ℕ} (x : Fin (t+1) → Site) :
    P.chain.links t (mirror _ x) (some true) = P.chain.links t x (some false) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  exact P.link_same i t (x i.castSucc) false

theorem other_path {t : ℕ} (x : Fin (t+1) → Site) :
    (P.tilt (P.adjust P.initial t true)).path t (mirror _ x) =
      (P.tilt (P.adjust P.initial t false)).path t x := by
  rw [← tilt_adjust,← tilt_adjust,tilt_initial,Chain.path_shift,Chain.path_shift,
    path_same,other_links]

private theorem marked_path (L : Chain) {r t : ℕ} (hr : r < t) (x : Fin (t+1) → Site) :
    (L.mark r).path t x = L.path t x * spin (x (Fin.castSucc (⟨r,hr⟩ : Fin t))).1 := by
  rw [Chain.mark,Chain.path_localize]
  have he (i : Fin t) : i.val = r ↔ i = ⟨r,hr⟩ := by simp [Fin.ext_iff]
  simp only [he,Finset.prod_ite_eq',Finset.mem_univ,ite_true]

private theorem other_source (u : ℝ) (x : Site) :
    (Four.minus (-u)).source (opposite x) = -(Four.plus u).source x := by
  rcases x with ⟨(_|_),(_|_)⟩ <;> apply Complex.ext <;>
    simp [Four.source,Four.plus,Four.minus,opposite]
  ring

/-- The two off-diagonal orientations contribute opposite unmarked sums. -/
theorem other_sum (u : ℝ) (t : ℕ) :
    (P.tilt (P.adjust P.initial t true)).sum t (Four.minus (-u)).source =
      -(P.tilt (P.adjust P.initial t false)).sum t (Four.plus u).source := by
  rw [Chain.sum,← (mirror _).sum_comp,Chain.sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [other_path]
  simp only [mirror,Equiv.coe_fn_mk,other_source,mul_neg]

/-- The two off-diagonal orientations contribute equal marked sums. -/
theorem other_mark (u : ℝ) {r t : ℕ} (hr : r < t) :
    ((P.tilt (P.adjust P.initial t true)).mark r).sum t (Four.minus (-u)).source =
      ((P.tilt (P.adjust P.initial t false)).mark r).sum t (Four.plus u).source := by
  rw [Chain.sum,← (mirror _).sum_comp,Chain.sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [marked_path _ hr,marked_path _ hr,other_path]
  simp only [mirror,Equiv.coe_fn_mk,other_source]
  rw [show ∀ x, (opposite x).1 = !x.1 from fun _ => rfl,opposite_spin]
  ring

end Input

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
