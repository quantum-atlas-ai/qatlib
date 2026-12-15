/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# The vertex space and coloring of Figure 7a

In [WongMultimark2016], Figure 7a and Appendix B.3, a vertex belongs to
one of `M + 1` cliques and is the endpoint of the unique bridge to any
other clique. Each clique has two red vertices. Both ends of every bridge
have the same color. Taking the red bridges to be the edges of the cycle
of cliques gives the pictured placement at `M = 5`.
-/

set_option autoImplicit false

open scoped BigOperators
open Finset Matrix

namespace Qatlib.Papers.WongMultimark16.FigureSevenGraph

/-- A vertex consists of its home clique and an index among the other cliques. -/
abbrev Vertex (M : ℕ) := Fin (M + 1) × Fin M

/-- The destination clique of the bridge incident to a vertex. -/
def destination {M : ℕ} (x : Vertex M) : Fin (M + 1) := x.1.succAbove x.2

/-- A bridge goes to a different clique from its starting endpoint. -/
theorem destination_ne_home {M : ℕ} (x : Vertex M) : destination x ≠ x.1 :=
  x.1.succAbove_ne x.2

/-- The unique vertex at the other endpoint of the bridge. -/
def bridge {M : ℕ} (x : Vertex M) : Vertex M :=
  ⟨destination x, (finSuccAboveEquiv (destination x)).symm
    ⟨x.1, (destination_ne_home x).symm⟩⟩

/-- The destination of the opposite endpoint is the original home clique. -/
@[simp] theorem destination_bridge {M : ℕ} (x : Vertex M) : destination (bridge x) = x.1 := by
  let e := finSuccAboveEquiv (destination x)
  let back : {a : Fin (M + 1) // a ≠ destination x} :=
    ⟨x.1, (destination_ne_home x).symm⟩
  exact congrArg Subtype.val (e.apply_symm_apply back)

/-- Going along the bridge twice gives the initial vertex. -/
@[simp] theorem bridge_bridge {M : ℕ} (x : Vertex M) : bridge (bridge x) = x := by
  apply Prod.ext
  · exact destination_bridge x
  · apply Fin.succAbove_right_injective (p := x.1)
    have hhome : (bridge (bridge x)).1 = x.1 := destination_bridge x
    have h : (bridge (bridge x)).1.succAbove (bridge (bridge x)).2 = x.1.succAbove x.2 :=
      destination_bridge (bridge x)
    rwa [hhome] at h

/-- The bridge endpoint is distinct from the initial vertex. -/
theorem bridge_ne_self {M : ℕ} (x : Vertex M) : bridge x ≠ x := by
  intro h
  exact destination_ne_home x (congrArg Prod.fst h)

/-- A red/blue marking of Figure 7a has two red vertices in every clique and
agrees at the endpoints of each bridge. -/
structure Marking (M : ℕ) where
  red : Vertex M → Bool
  clique_red_card : ∀ a : Fin (M + 1), (univ.filter (fun b : Fin M => red (a, b))).card = 2
  red_bridge : ∀ x, red (bridge x) = red x

/-- In Figure 7a the red bridges are the edges of the outside cycle of cliques. -/
def cycleRed {M : ℕ} (x : Vertex M) : Bool :=
  decide (destination x = finRotate (M + 1) x.1 ∨
    x.1 = finRotate (M + 1) (destination x))

/-- The red/blue coloring is the same from either end of a cycle bridge. -/
theorem cycle_red_bridge {M : ℕ} (x : Vertex M) : cycleRed (bridge x) = cycleRed x := by
  simp [cycleRed, show (bridge x).1 = destination x from rfl, or_comm]

/-- A rotation by one place has no fixed points on a cycle of at least four cliques. -/
private theorem rotate_ne_self {M : ℕ} (hM : 2 < M) (a : Fin (M + 1)) :
    finRotate _ a ≠ a := by
  rw [finRotate_apply]
  intro h
  have heq : (1 : Fin (M + 1)) = 0 := add_left_cancel (h.trans (add_zero a).symm)
  have hh := congrArg Fin.val heq
  change 1 % (M + 1) = 0 at hh
  rw [Nat.mod_eq_of_lt (by omega : 1 < M + 1)] at hh
  omega

/-- The clockwise and counterclockwise neighbors in the cycle are distinct. -/
private theorem rotate_ne_inverse {M : ℕ} (hM : 2 < M) (a : Fin (M + 1)) :
    finRotate _ a ≠ (finRotate _).symm a := by
  intro h
  have h2 : finRotate _ (finRotate _ a) = a := by rw [h, Equiv.apply_symm_apply]
  rw [finRotate_apply, finRotate_apply, add_assoc] at h2
  have heq : (1 : Fin (M + 1)) + 1 = 0 := add_left_cancel (h2.trans (add_zero a).symm)
  have hh := congrArg Fin.val heq
  change ((1 % (M + 1)) + (1 % (M + 1))) % (M + 1) = 0 at hh
  rw [Nat.mod_eq_of_lt (by omega : 1 < M + 1),
    Nat.mod_eq_of_lt (by omega : 1 + 1 < M + 1)] at hh
  omega

/-- The pictured cycle produces a Figure 7a marking for every clique size greater than two. -/
def cycleMarking (M : ℕ) (hM : 2 < M) : Marking M where
  red := cycleRed
  red_bridge := cycle_red_bridge
  clique_red_card := by
    intro a
    let e := finSuccAboveEquiv a
    let cw : {x : Fin (M + 1) // x ≠ a} := ⟨finRotate _ a, rotate_ne_self hM a⟩
    let ccw : {x : Fin (M + 1) // x ≠ a} := ⟨(finRotate _).symm a, by
      intro h
      have he := congrArg (finRotate (M + 1)) h
      rw [Equiv.apply_symm_apply] at he
      exact rotate_ne_self hM a he.symm⟩
    let cwSlot := e.symm cw
    let ccwSlot := e.symm ccw
    have hslots : cwSlot ≠ ccwSlot := by
      intro h
      exact rotate_ne_inverse hM a (congrArg Subtype.val (e.symm.injective h))
    have heq : (univ.filter (fun b : Fin M => cycleRed (a, b))) = {cwSlot, ccwSlot} := by
      ext b
      rw [Finset.mem_filter]
      simp only [mem_univ, true_and, mem_insert, mem_singleton, cycleRed, destination]
      have hc1 : a.succAbove b = finRotate _ a ↔ b = cwSlot := by
        rw [← e.apply_eq_iff_eq, Equiv.apply_symm_apply]
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      have hc2 : a = finRotate _ (a.succAbove b) ↔ b = ccwSlot := by
        rw [← e.apply_eq_iff_eq, Equiv.apply_symm_apply]
        constructor
        · intro h
          apply Subtype.ext
          exact (Equiv.eq_symm_apply (finRotate _)).2 h.symm
        · intro h
          have hb := congrArg Subtype.val h
          change a.succAbove b = (finRotate _).symm a at hb
          rw [hb, Equiv.apply_symm_apply]
      exact ⟨fun h => (or_congr hc1 hc2).mp (of_decide_eq_true h),
        fun h => decide_eq_true ((or_congr hc1 hc2).mpr h)⟩
    rw [heq, Finset.card_pair hslots]

/-- Color coordinate zero is red (marked) and coordinate one is blue (unmarked). -/
def color {M : ℕ} (marks : Marking M) (x : Vertex M) : Fin 2 :=
  if marks.red x then 0 else 1

/-- The number of vertices of each color in a single clique. -/
def cliqueColorSize (M : ℕ) (c : Fin 2) : ℕ := if c = 0 then 2 else M - 2

/-- The event of observing a vertex of a specified color. -/
def colorEvent {M : ℕ} (marks : Marking M) (c : Fin 2) : Finset (Vertex M) :=
  univ.filter (fun x => color marks x = c)

/-- Traversing a bridge preserves the color coordinate. -/
@[simp] theorem color_bridge {M : ℕ} (marks : Marking M) (x : Vertex M) :
    color marks (bridge x) = color marks x := by
  simp [color, marks.red_bridge]

/-- Each clique contains exactly two marked vertices and its other vertices are unmarked. -/
theorem clique_color_card {M : ℕ} (marks : Marking M) (a : Fin (M + 1)) (c : Fin 2) :
    (univ.filter (fun b : Fin M => color marks (a, b) = c)).card = cliqueColorSize M c := by
  fin_cases c
  · simpa [color, cliqueColorSize] using marks.clique_red_card a
  · have h := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin M))) (fun b => marks.red (a, b) = true)
    rw [marks.clique_red_card a, Finset.card_univ, Fintype.card_fin] at h
    change (univ.filter (fun b : Fin M => color marks (a, b) = 1)).card = cliqueColorSize M 1
    rw [cliqueColorSize, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    have heq : (univ.filter (fun b : Fin M => color marks (a, b) = 1)) =
        univ.filter (fun b : Fin M => ¬ marks.red (a, b) = true) := by
      ext b
      cases hb : marks.red (a, b) <;> simp [color, hb]
    rw [heq]
    omega

/-- The global color class size is the per-clique count times the number of cliques. -/
theorem color_event_card {M : ℕ} (marks : Marking M) (c : Fin 2) :
    (colorEvent marks c).card = (M + 1) * cliqueColorSize M c := by
  rw [colorEvent, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, clique_color_card]
  simp

/-- A clique gives every edge inside its fiber except the self-loop, and each
vertex has one additional outgoing bridge. -/
def adjacency (M : ℕ) : Matrix (Vertex M) (Vertex M) ℂ := fun x y =>
  (if x.1 = y.1 then 1 else 0) - (if x = y then 1 else 0) +
    (if bridge x = y then 1 else 0)

/-- The adjacency entries are the indicators of the within-clique edges and the bridges. -/
theorem adjacency_apply {M : ℕ} (x y : Vertex M) :
    adjacency M x y = if (x.1 = y.1 ∧ x ≠ y) ∨ bridge x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y
    simp [adjacency, bridge_ne_self]
  · by_cases hc : x.1 = y.1
    · have hb : bridge x ≠ y := fun he =>
        destination_ne_home x ((congrArg Prod.fst he).trans hc.symm)
      simp [adjacency, h, hc, hb]
    · simp [adjacency, h, hc]

/-- Adjacency sums the full clique, deletes the self term, and adds the bridge term. -/
theorem adjacency_mulVec {M : ℕ} (v : Vertex M → ℂ) (x : Vertex M) :
    (adjacency M *ᵥ v) x = (∑ b : Fin M, v (x.1, b)) - v x + v (bridge x) := by
  have hclique : (∑ y : Vertex M, (if x.1 = y.1 then 1 else 0) * v y) =
      ∑ b : Fin M, v (x.1, b) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x.1]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  simp only [Matrix.mulVec, dotProduct, adjacency, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [hclique]
  simp [ite_mul]

/-- Every vertex has exactly two red neighbors and `M - 2` blue neighbors, as
counted by the actual zero-one adjacency matrix. -/
theorem adjacency_row_color_sum {M : ℕ} (marks : Marking M) (x : Vertex M) (j : Fin 2) :
    (∑ y ∈ colorEvent marks j, adjacency M x y) = (cliqueColorSize M j : ℂ) := by
  let v (y : Vertex M) : ℂ := if color marks y = j then 1 else 0
  have h := adjacency_mulVec v x
  have hbridge : v (bridge x) = v x := by simp [v]
  rw [hbridge, sub_add_cancel] at h
  simpa [Matrix.mulVec, dotProduct, v, mul_ite, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, clique_color_card, colorEvent] using h

/-- An actual search Hamiltonian on the simplex graph, with an oracle projector
onto the marked vertices. -/
noncomputable def hamiltonian {M : ℕ} (marks : Marking M) (γ : ℝ) :
    Matrix (Vertex M) (Vertex M) ℂ :=
  (-(γ : ℂ)) • adjacency M - diagonal (fun x => if marks.red x then 1 else 0)

end Qatlib.Papers.WongMultimark16.FigureSevenGraph
