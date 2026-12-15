/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Finding.NestedWalks.WalkFramework.ReversibleKernels
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

/-!
# Coherent cached databases of arbitrary finite depth

At each prefix, the register holds a square-root weighted superposition of its children's
cached states. A leaf holds a normalized quantum database. The common branch register can
represent different finite domains by taking a union of their labels and assigning zero mass
to unused labels. Recursive updates relabel branches and transport the databases coherently.
The marking recurrence and the support of the actual prepared state agree
[JefferyKothariMagniez2013], Sections 3.2 and 4.
-/

namespace Qatlib.Concepts.NestedWalks.WalkFramework

universe u

open Qatlib.Foundations.PureStateMath
open scoped BigOperators Classical

/-- Register labels for a depth-indexed sequence of branch choices followed by a database label. -/
def CacheIndex (X D : Type u) : ℕ → Type u
  | 0 => D
  | k + 1 => X × CacheIndex X D k

instance {X D : Type u} [Fintype X] [Fintype D] (k : ℕ) : Fintype (CacheIndex X D k) := by
  induction k with
  | zero => exact ‹Fintype D›
  | succ k ih =>
    change Fintype (X × CacheIndex X D k)
    letI := ih
    infer_instance

instance {X D : Type u} [DecidableEq X] [DecidableEq D] (k : ℕ) :
    DecidableEq (CacheIndex X D k) := by
  induction k with
  | zero => exact ‹DecidableEq D›
  | succ k ih =>
    change DecidableEq (X × CacheIndex X D k)
    letI := ih
    infer_instance

/-- A nested preparation with conditional laws depending on the entire prefix. -/
inductive CacheTree (X D : Type u) [Fintype X] [Fintype D] : ℕ → Type u
  | leaf (database : QState D) (normalized : Normalized database) : CacheTree X D 0
  | node {k : ℕ} (law : FiniteLaw X) (child : X → CacheTree X D k) : CacheTree X D (k + 1)

namespace CacheTree

variable {X D : Type u} [Fintype X] [Fintype D]

/-- Prepare every inner state coherently, scaled by the square root of its branch mass. -/
noncomputable def state : {k : ℕ} → CacheTree X D k → QState (CacheIndex X D k)
  | _, .leaf database _ => database
  | _, .node law child => fun (x, i) => (Real.sqrt (law.mass x) : ℂ) * state (child x) i

/-- The squared magnitude of a child amplitude is scaled by its conditional mass. -/
theorem node_norm_sq {k : ℕ} (law : FiniteLaw X) (child : X → CacheTree X D k)
    (x : X) (i : CacheIndex X D k) :
    ‖(CacheTree.node law child).state (x, i)‖ ^ 2 = law.mass x * ‖(child x).state i‖ ^ 2 := by
  simp only [state, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (law.nonneg _)]

/-- Recursive preparation yields a unit vector at every depth. -/
theorem normalized_state {k : ℕ} (tree : CacheTree X D k) : Normalized tree.state := by
  induction tree with
  | leaf database normalized => exact normalized
  | node law child ih =>
    change (∑ i : X × CacheIndex X D _, ‖(CacheTree.node law child).state i‖ ^ 2) = 1
    rw [Fintype.sum_prod_type]
    simpa only [node_norm_sq, ← Finset.mul_sum, show ∀ x, ∑ i, ‖(child x).state i‖ ^ 2 = 1
      from ih, mul_one] using law.total

/-- The full-depth acceptance predicate reads the terminal database label. -/
def Accepted (test : D → Prop) : (k : ℕ) → CacheIndex X D k → Prop
  | 0, d => test d
  | k + 1, (_, i) => Accepted test k i

/-- A prefix is marked when a branch of positive mass has a marked extension. -/
def Marked (test : D → Prop) : {k : ℕ} → CacheTree X D k → Prop
  | _, .leaf database _ => ∃ d, test d ∧ database d ≠ 0
  | _, .node law child => ∃ x, 0 < law.mass x ∧ Marked test (child x)

/-- The prefix mark is equivalent to the existence of an accepting basis outcome of
strictly positive Born weight in the actual recursively prepared state. -/
theorem marked_iff_accepted_outcome {k : ℕ} (tree : CacheTree X D k) (test : D → Prop) :
    tree.Marked test ↔ ∃ i, Accepted (X := X) test k i ∧ 0 < ‖tree.state i‖ ^ 2 := by
  induction tree with
  | leaf database normalized =>
    change (∃ d, test d ∧ database d ≠ 0) ↔ _
    simp only [Accepted, state, sq_pos_iff, norm_ne_zero_iff]
    rfl
  | node law child ih =>
    change (∃ x, 0 < law.mass x ∧ (child x).Marked test) ↔ _
    constructor
    · rintro ⟨x, hx, hm⟩
      obtain ⟨i, hi, hp⟩ := (ih x).mp hm
      exact ⟨(x, i), hi, by rw [node_norm_sq]; exact mul_pos hx hp⟩
    · rintro ⟨⟨x, i⟩, hi, hp⟩
      rw [node_norm_sq] at hp
      have hx : 0 < law.mass x := by
        by_contra! h
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))) hp
      exact ⟨x, hx, (ih x).mpr ⟨i, hi, (mul_pos_iff_of_pos_left hx).mp hp⟩⟩

/-- For a full-support inner stationary law, the outer mark is ordinary existential
projection from the marked set of the inner walk. -/
theorem marked_node_iff_exists {k : ℕ} (law : FiniteLaw X) (child : X → CacheTree X D k)
    (h : ∀ x, 0 < law.mass x) (test : D → Prop) :
    (CacheTree.node law child).Marked test ↔ ∃ x, (child x).Marked test := by
  exact ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, h x, hx⟩⟩

/-- The recursive mark is exactly positive measured acceptance probability. -/
theorem marked_iff_positive_measure {k : ℕ} (tree : CacheTree X D k) (test : D → Prop) :
    tree.Marked test ↔
      0 < MeasureProb tree.state (Finset.univ.filter (Accepted (X := X) test k)) := by
  classical
  have hn : ∀ i, 0 ≤ BornProb tree.state i := bornProb_nonneg tree.state
  rw [marked_iff_accepted_outcome, MeasureProb, Finset.sum_pos_iff_of_nonneg (fun i _ => hn i)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, BornProb]

/-- The outer register retains exactly its designated marginal after loading the database. -/
theorem node_marginal {k : ℕ} (law : FiniteLaw X) (child : X → CacheTree X D k) (x : X) :
    ∑ i, ‖(CacheTree.node law child).state (x, i)‖ ^ 2 = law.mass x := by
  simp only [node_norm_sq, ← Finset.mul_sum]
  rw [show (∑ i, ‖(child x).state i‖ ^ 2) = 1 from (child x).normalized_state, mul_one]

end CacheTree

/-- A coherent cache update can permute the branch register and update each child
conditionally. At a leaf the database register is permuted reversibly. -/
inductive CacheUpdate (X D : Type u) : ℕ → Type u
  | leaf (permutation : D ≃ D) : CacheUpdate X D 0
  | node {k : ℕ} (permutation : X ≃ X) (child : X → CacheUpdate X D k) :
      CacheUpdate X D (k + 1)

namespace CacheUpdate

variable {X D : Type u}

/-- The unitary basis permutation implemented by the recursive update. -/
def permutation : {k : ℕ} → CacheUpdate X D k → CacheIndex X D k ≃ CacheIndex X D k
  | _, .leaf e => e
  | _, .node e child =>
    { toFun := fun (x, i) => (e x, permutation (child x) i)
      invFun := fun (y, i) => (e.symm y, (permutation (child (e.symm y))).symm i)
      left_inv := by
        rintro ⟨x, i⟩
        simp
        rfl
      right_inv := by
        rintro ⟨x, i⟩
        simp
        rfl }

section

variable [Fintype X] [Fintype D]

/-- Local update conditions. Branch probabilities are transported unchanged and each
terminal update maps the old database amplitudes to the new ones. -/
def Compatible : {k : ℕ} → CacheUpdate X D k → CacheTree X D k → CacheTree X D k → Prop
  | _, .leaf e, .leaf a _, .leaf b _ => ∀ i, b (e i) = a i
  | _, .node e upd, .node p a, .node q b =>
    (∀ x, q.mass (e x) = p.mass x) ∧ ∀ x, Compatible (upd x) (a x) (b (e x))

/-- A compatible update maps the complete cached state to the target cache without
preparing the inner states again. -/
theorem state_at_permutation {k : ℕ} (u : CacheUpdate X D k) (a b : CacheTree X D k)
    (h : u.Compatible a b) (i : CacheIndex X D k) :
    b.state (u.permutation i) = a.state i := by
  induction u with
  | leaf e =>
    cases a
    cases b
    exact h i
  | node e child ih =>
    cases a with
    | node p a =>
      cases b with
      | node q b =>
        obtain ⟨x, j⟩ := i
        change (Real.sqrt (q.mass (e x)) : ℂ) * (b (e x)).state ((child x).permutation j) =
          (Real.sqrt (p.mass x) : ℂ) * (a x).state j
        rw [h.1 x, ih x (a x) (b (e x)) (h.2 x) j]

/-- The update acts on arbitrary superpositions by linear reindexing and preserves their
Euclidean norm. -/
theorem update_norm {k : ℕ} (u : CacheUpdate X D k) (ψ : QState (CacheIndex X D k)) :
    ‖WithLp.toLp 2 (ψ ∘ u.permutation.symm)‖ = ‖WithLp.toLp 2 ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp u.permutation.symm (fun i => ‖ψ i‖ ^ 2)

/-- The coherent update on the whole register produces the target cache. -/
theorem update_state {k : ℕ} (u : CacheUpdate X D k) (a b : CacheTree X D k)
    (h : u.Compatible a b) : a.state ∘ u.permutation.symm = b.state := by
  funext i
  simpa using (u.state_at_permutation a b h (u.permutation.symm i)).symm

end
end CacheUpdate

section EdgeRegisters

variable {X D : Type u} [Fintype X] [Fintype D] {k : ℕ}

/-- Prepare the stationary edge register and attach the cache at the source of each edge. -/
def sourceEdgeCache (K : ReversibleKernel X) (db : X → CacheTree X D k) :
    CacheTree X D (k + 2) :=
  .node K.law (fun x => .node (K.row x) (fun _ => db x))

/-- Prepare the stationary edge register and attach the cache at the destination of each edge. -/
def targetEdgeCache (K : ReversibleKernel X) (db : X → CacheTree X D k) :
    CacheTree X D (k + 2) :=
  .node K.law (fun x => .node (K.row x) db)

/-- The controlled database update keeps both edge labels and acts only on the cache. -/
def edgeCacheUpdate (U : X → X → CacheUpdate X D k) : CacheUpdate X D (k + 2) :=
  .node (Equiv.refl X) fun x => .node (Equiv.refl X) (U x)

/-- Controlled edge updates take the source cache to the target cache in superposition,
with both Markov edge registers intact and no repeated inner-state preparation. -/
theorem edge_cache_update_correct (K : ReversibleKernel X) (db : X → CacheTree X D k)
    (U : X → X → CacheUpdate X D k) (h : ∀ x y, (U x y).Compatible (db x) (db y)) :
    (sourceEdgeCache K db).state ∘ (edgeCacheUpdate U).permutation.symm =
      (targetEdgeCache K db).state := by
  apply CacheUpdate.update_state
  exact ⟨fun _ => rfl, fun x => ⟨fun _ => rfl, h x⟩⟩

end EdgeRegisters
end Qatlib.Concepts.NestedWalks.WalkFramework
