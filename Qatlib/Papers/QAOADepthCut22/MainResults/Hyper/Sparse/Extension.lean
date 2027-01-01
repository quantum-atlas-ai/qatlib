/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Degree
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Edits

@[expose] public section

/-!
# A common auxiliary register for every graph of a given size

The maps are independent of the time point on the interpolation grid.
Neither the unmeasured sites nor the auxiliary edge labels enter the
classical overlap or the score.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Regular Function

/-- Simultaneous circuit extension for all sparse inputs on the same labels. -/
structure Kit (V E W F : Type)
    [DecidableEq V] [Fintype E] [DecidableEq E]
    [DecidableEq W] [Fintype F] [DecidableEq F] (k D p : ℕ) where
  /-- Common embedding of the measured sites. -/
  sites : V ↪ W
  /-- Common embedding of the input clauses. -/
  labels : E ↪ F
  /-- Graph on which the quantum circuit is run. -/
  graph : (E → Finset V) → F → Finset W
  /-- Signs in the enlarged graph. -/
  signs : (E → Bool) → F → Bool
  /-- Only the original sites occur in each original clause. -/
  original : ∀ H e, graph H (labels e) = (H e).map sites
  /-- All original signs are unchanged. -/
  same : ∀ J e, signs J (labels e) = J e
  /-- Uniform arity on the whole enlarged graph. -/
  width : ∀ H, uniform H k → uniform (graph H) k
  /-- Global upper bound on the degree. -/
  degree : ∀ H, capped H D → capped (graph H) D
  /-- All degrees required by the depth-p contraction are saturated. -/
  inside : ∀ H, capped H D → ∀ r, full (graph H) (labels r) D p
  /-- Every old collision-free ball stays collision-free. -/
  tree : ∀ H r t, TreeAt H r t → TreeAt (graph H) (labels r) t
  /-- A uniform edit bound on every pair of inputs. -/
  bound : ∀ H A J B C, uniform H k → uniform A k → edited H A J B C →
    ∃ G : Finset F, G.card ≤ C.card * factor k D ^ p ∧ edited (graph H) (graph A) (signs J) (signs B) G

variable {V E W F : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  [DecidableEq W] [Fintype F] [DecidableEq F] {k D p : ℕ}

/-- At depth zero the identity embedding suffices. -/
def identity (k D : ℕ) : Kit V E V E k D 0 where
  sites := Embedding.refl V
  labels := Embedding.refl E
  graph := id
  signs := id
  original H e := by simp
  same _ _ := rfl
  width _ := id
  degree _ := id
  inside _ _ _ _ ht := (Nat.not_lt_zero _ ht).elim
  tree _ _ _ := id
  bound _ _ _ _ C _ _ h := ⟨C,by simp,h⟩

/-- Add one layer. All incidences use the same auxiliary labels over
the entire collection of graphs. -/
def extend [Fintype W] (K : Kit V E W F k D p) :
    Kit V E (Larger W k D) (Labels F W D) k D (p+1) where
  sites := K.sites.trans Embedding.inl
  labels := K.labels.trans Embedding.inl
  graph H := attach (K.graph H) k D
  signs J := extendSign (K.signs J)
  original H e := by
    change ((K.graph H) (K.labels e)).map Embedding.inl = _
    rw [K.original,Finset.map_map]
  same J e := K.same J e
  width H h := uniform_attach _ (K.width H h)
  degree H h := attach_bound _ k (K.degree H h)
  inside H h r := (fill _ k (K.degree H h)).advance _ (K.inside H h r)
  tree H r t h := (pendant _ k D).tree _ (K.tree H r t h)
  bound H A J B C hu ha h := by
    obtain ⟨G,hG,hg⟩ := K.bound H A J B C hu ha h
    obtain ⟨Y,hY,hy⟩ := edit_attach D (K.width H hu) (K.width A ha) hg
    exact ⟨Y,hY.trans (by rw [pow_succ,← mul_assoc];exact Nat.mul_le_mul_right _ hG),hy⟩

/-- For every fixed number of steps, a single finite register and
extension work simultaneously for all bounded-degree graphs. -/
theorem kit (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (k D p : ℕ) :
    ∃ W F : Type, ∃ (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype F) (_ : DecidableEq F),
      Nonempty (Kit V E W F k D p) := by
  induction p with
  | zero => exact ⟨V,E,inferInstance,inferInstance,inferInstance,inferInstance,
      ⟨identity k D⟩⟩
  | succ p ih =>
    obtain ⟨W,F,fw,dw,ff,df,⟨K⟩⟩ := ih
    exact ⟨Larger W k D,Labels F W D,inferInstance,inferInstance,inferInstance,inferInstance,
      ⟨extend K⟩⟩

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
