/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-! # The two incidence frames of Appendix B

In [Approximate Span Programs, Appendix B](https://arxiv.org/abs/1507.00432v1),
the source frames have one pair of supported coordinates per directed edge,
corresponding to the two values of the coin. Each omitted normalization is
common to one entire frame and therefore does not affect its image. The
edge frame has opposite coefficients on the two coordinates, whereas the
vertex frame uses the coefficient of the corresponding endpoint.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.ApproxSpan15.MainResults

/-- An ordered edge of the complete graph, without self-edges. -/
abbrev DirectedEdge (n : ℕ) := {e : Fin n × Fin n // e.1 ≠ e.2}

/-- Coordinates of the edge frame on its support, without the common normalization. -/
def edgeFrame {n : ℕ} (y : DirectedEdge n → ℂ) (coin : Bool) (e : DirectedEdge n) : ℂ :=
  if coin then -y e else y e

/-- Coordinates of the vertex frame on the same support, without the common normalization. -/
def vertexFrame {n : ℕ} (z : Fin n → ℂ) (coin : Bool) (e : DirectedEdge n) : ℂ :=
  if coin then z e.val.2 else z e.val.1

/-- On a complete graph with at least three vertices, the two frames have trivial intersection. -/
theorem incidence_frames_trivial_intersection {n : ℕ} (hn : 3 ≤ n)
    (y : DirectedEdge n → ℂ) (z : Fin n → ℂ)
    (heq : edgeFrame y = vertexFrame z) : y = 0 ∧ z = 0 := by
  have hp (u v : Fin n) (hne : u ≠ v) : z u + z v = 0 := by
    let e : DirectedEdge n := ⟨(u, v), hne⟩
    have h0 := congrFun (congrFun heq false) e
    have h1 := congrFun (congrFun heq true) e
    change y e = z u at h0
    change -y e = z v at h1
    rw [← h0, ← h1, add_neg_cancel]
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have hac : a ≠ c := by simp [a, c]
  have hbc : b ≠ c := by simp [b, c]
  have ha2 : 2 * z a = 0 := by
    linear_combination hp a b hab + hp a c hac - hp b c hbc
  have ha : z a = 0 := (mul_eq_zero.mp ha2).resolve_left (by norm_num)
  have hz : z = 0 := by
    funext i
    change z i = 0
    by_cases hi : i = a
    · rwa [hi]
    · have h := hp i a hi
      rwa [ha, add_zero] at h
  refine ⟨?_, hz⟩
  funext e
  have h := congrFun (congrFun heq false) e
  change y e = z e.val.1 at h
  rw [h, hz]
  rfl

/-- A nonzero incidence-adjoint vector gives a counterexample to the claimed containment of the
complementary edge subspace in the vertex frame in Appendix B, Lemma B.2. -/
theorem incidence_adjoint_frame_counterexample {n : ℕ} (hn : 3 ≤ n) :
    ∃ v : Fin n → ℂ, ∀ z : Fin n → ℂ,
      edgeFrame (fun e => v e.val.1 - v e.val.2) ≠ vertexFrame z := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  refine ⟨fun i => if i = a then 1 else 0, ?_⟩
  intro z heq
  obtain ⟨hy, _⟩ := incidence_frames_trivial_intersection hn _ z heq
  have h := congrFun hy (⟨(a, b), hab⟩ : DirectedEdge n)
  simp [hab.symm] at h

end Qatlib.Papers.ApproxSpan15.MainResults
