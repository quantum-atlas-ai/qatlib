/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Data.Fintype.BigOperators

/-!
# Incidence spaces for the tree-size walk

For a finite bipartite graph given by its edge endpoints, the left incidence matrix has an
extra row at the root, and the right incidence matrix has a zero extra row. These matrices
describe the real diffusion spaces and the unnormalized adjacency block in Lemmas 13 and 22
of [AmbainisKokainis2017], [arXiv:1704.06774v3](https://arxiv.org/abs/1704.06774v3).
Connectivity is expressed by edge steps on the two vertex parts. The reflection product
and its phase decomposition are outside the scope of this module.
-/

@[expose] public section

namespace Qatlib.Papers.TreeSizeEst17.MainResults

open Matrix WithLp

variable {A B E : Type*}

/-- The left incidence columns, with an auxiliary coefficient `w` at the root. -/
def leftIncidence [DecidableEq A] (left : E → A) (root : A) (w : ℝ) :
    Matrix (Option E) A ℝ
  | none, i => if root = i then w else 0
  | some e, i => if left e = i then 1 else 0

/-- The right incidence columns, which vanish on the auxiliary edge. -/
def rightIncidence [DecidableEq B] (right : E → B) : Matrix (Option E) B ℝ
  | none, _ => 0
  | some e, j => if right e = j then 1 else 0

/-- The adjacency block counts edges joining each left vertex to each right vertex. -/
def adjacencyBlock [DecidableEq A] [DecidableEq B] [Fintype E]
    (left : E → A) (right : E → B) : Matrix A B ℝ :=
  fun i j => ∑ e : E, if left e = i ∧ right e = j then 1 else 0

/-- An undirected step along an ordinary edge between the two vertex parts. -/
def IncidenceStep (left : E → A) (right : E → B) (x y : A ⊕ B) : Prop :=
  ∃ e : E, (x = .inl (left e) ∧ y = .inr (right e)) ∨
    (y = .inl (left e) ∧ x = .inr (right e))

variable [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]

/-- The auxiliary unit vector lies in the sum of the two diffusion spaces when its
root coefficient is nonzero. Hence it is orthogonal to their common orthogonal complement
as in Lemma 13. -/
theorem auxiliary_mem_sup_incidence_ranges [DecidableEq E]
    (left : E → A) (right : E → B) (root : A) {w : ℝ} (hw : w ≠ 0) :
    EuclideanSpace.single (none : Option E) (1 : ℝ) ∈
      LinearMap.range (Matrix.toLpLin 2 2 (leftIncidence left root w)) ⊔
        LinearMap.range (Matrix.toLpLin 2 2 (rightIncidence right)) := by
  classical
  apply Submodule.mem_sup.mpr
  refine ⟨_, ⟨toLp 2 (fun _ => w⁻¹), rfl⟩, _, ⟨toLp 2 (fun _ => -w⁻¹), rfl⟩, ?_⟩
  apply PiLp.ext
  intro e
  cases e <;>
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, leftIncidence, rightIncidence,
      ite_mul, hw]

/-- In a rooted connected bipartite graph with nonzero auxiliary coefficient, the two
incidence ranges have trivial intersection, as in Lemma 13. -/
theorem incidence_ranges_inf_eq_bot
    (left : E → A) (right : E → B) (root : A) {w : ℝ} (hw : w ≠ 0)
    (hconn : ∀ v : A ⊕ B, Relation.ReflTransGen (IncidenceStep left right) (.inl root) v) :
    LinearMap.range (Matrix.toLpLin 2 2 (leftIncidence left root w)) ⊓
      LinearMap.range (Matrix.toLpLin 2 2 (rightIncidence right)) = ⊥ := by
  classical
  apply (Submodule.eq_bot_iff _).mpr
  rintro x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have heq (e : Option E) :=
    congrArg (fun z : EuclideanSpace ℝ (Option E) => z e) (ha.trans hb.symm)
  simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct] at heq
  have hroot : a root = 0 := by
    have hn := heq none
    simp [leftIncidence, rightIncidence, ite_mul] at hn
    exact hn.resolve_left hw
  have hedge (e : E) : a (left e) = b (right e) := by
    simpa [leftIncidence, rightIncidence, ite_mul] using heq (some e)
  let coeff : A ⊕ B → ℝ := Sum.elim a b
  have hstep {u v : A ⊕ B} (h : IncidenceStep left right u v) : coeff u = coeff v := by
    rcases h with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hedge e
    · exact (hedge e).symm
  have hzero (v : A ⊕ B) : coeff v = 0 := by
    induction hconn v with
    | refl => exact hroot
    | tail _ huv ih => exact (hstep huv).symm.trans ih
  have ha0 : a = 0 := PiLp.ext fun i => hzero (.inl i)
  simpa [ha0] using ha.symm

omit [Fintype A] [Fintype B] in
/-- The cross Gram matrix of the two incidence matrices is the adjacency block
of Lemma 22. In a simple graph its entries are zero or one. -/
theorem transpose_leftIncidence_mul_rightIncidence [Fintype E]
    (left : E → A) (right : E → B) (root : A) (w : ℝ) :
    (leftIncidence left root w)ᵀ * rightIncidence right = adjacencyBlock left right := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option, leftIncidence,
    rightIncidence, mul_zero, zero_add, adjacencyBlock]
  exact Finset.sum_congr rfl fun e _ => by
    by_cases hl : left e = i <;> by_cases hr : right e = j <;> simp [hl, hr]

end Qatlib.Papers.TreeSizeEst17.MainResults
