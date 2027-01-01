/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Pairs

@[expose] public section

/-!
# Relabeling vertices and bonds together

Sorting after a permutation retains one address per undirected
coupling. Every marked pair is the image of the pair (0,1).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


variable {n : ℕ}

/-- Orient a distinct pair by increasing index. -/
def sorted (i j : Fin n) (h : i ≠ j) : Bond n :=
  if hl : i < j then ⟨(i,j),hl⟩ else ⟨(j,i),lt_of_le_of_ne (le_of_not_gt hl) h.symm⟩

theorem sorted_symm {i j : Fin n} (h : i ≠ j) : sorted j i h.symm = sorted i j h := by
  unfold sorted
  split_ifs <;> first | rfl | omega

/-- Apply the vertex permutation to both ends and restore the order. -/
def transport (s : Equiv.Perm (Fin n)) (e : Bond n) : Bond n :=
  sorted (s e.val.1) (s e.val.2) (s.injective.ne e.property.ne)

theorem transport_sorted (s : Equiv.Perm (Fin n)) {i j : Fin n} (h : i ≠ j) :
    transport s (sorted i j h) = sorted (s i) (s j) (s.injective.ne h) := by
  unfold sorted
  split
  · rfl
  · exact sorted_symm (s.injective.ne h)

theorem transport_inverse (s : Equiv.Perm (Fin n)) (e : Bond n) :
    transport s.symm (transport s e) = e := by
  change transport s.symm (sorted _ _ _) = _
  rw [transport_sorted]
  simp only [Equiv.symm_apply_apply,sorted,e.property,dite_true]

/-- Reordering a complete set of independent couplings is reversible. -/
def relabel (s : Equiv.Perm (Fin n)) : Equiv.Perm (Bond n) where
  toFun := transport s
  invFun := transport s.symm
  left_inv := transport_inverse s
  right_inv := transport_inverse s.symm

/-- Evaluate any symmetric observable on an ordered bond. -/
def onPair {A B : Type} (K : A → A → B) (z : Fin n → A) (e : Bond n) :=
  K (z e.val.1) (z e.val.2)

theorem onPair_relabel {A B : Type} {K : A → A → B} (hs : ∀ a b, K a b = K b a)
    (s : Equiv.Perm (Fin n)) (z : Fin n → A) (e : Bond n) :
    onPair K z (relabel s e) = onPair K (z ∘ s) e := by
  change onPair K z (transport s e) = _
  rw [transport,sorted]
  split
  · rfl
  · exact hs _ _

/-- Fix one marked pair as the reference edge. -/
def first (n : ℕ) : Bond (n+2) := incident 0

theorem transitive (e : Bond (n+2)) :
    ∃ s : Equiv.Perm (Fin (n+2)), relabel s (first n) = e := by
  let a : Fin (n+2) := 0
  let b : Fin (n+2) := (0 : Fin (n+1)).succ
  have hn : b ≠ a := Fin.succ_ne_zero _
  let σ := Equiv.swap a e.val.1
  have hs : σ a = e.val.1 := Equiv.swap_apply_left _ _
  have ht : e.val.1 ≠ σ b := hs ▸ σ.injective.ne hn.symm
  let s := σ.trans (Equiv.swap (σ b) e.val.2)
  have ha : s a = e.val.1 := by
    rw [show s a = Equiv.swap (σ b) e.val.2 (σ a) from rfl,hs]
    exact Equiv.swap_apply_of_ne_of_ne ht e.property.ne
  have hb : s b = e.val.2 := Equiv.swap_apply_left _ _
  refine ⟨s,?_⟩
  change sorted (s a) (s b) (s.injective.ne hn.symm) = e
  simp only [ha,hb,sorted,e.property,dite_true]

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
