/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Discrete.Access.HiddenGraph.SubsetQueries
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Learning across independent sets and parity polarization

[MontanaroShao21], Lemmas 2–3, queries a subset of one independent set
together with the entire other set to expose active vertices, then a
singleton together with an arbitrary subset to expose one neighborhood.
Lemma 16 obtains a linear phase from two induced parity responses by
polarizing the quadratic form and computes the normalized Walsh amplitudes
of that two-query transcript. The quantum group-testing routine in the
[locked paper](https://arxiv.org/pdf/2011.08611v2) remains external.
-/

open scoped BigOperators
open Qatlib.Foundations.HiddenGraph.SubsetQueries

namespace Qatlib.Papers.HiddenLearn21.Reductions

variable {V : Type*}

/-- A test subset of an independent shore reports a marked vertex adjacent to the other shore. -/
theorem active_vertex_response [DecidableEq V] (G : SimpleGraph V) (A B S : Finset V)
    (hS : S ⊆ A) (hA : ¬InducedOr G A) (hB : ¬InducedOr G B) :
    InducedOr G (S ∪ B) ↔ ∃ u ∈ S, ∃ v ∈ B, G.Adj u v := by
  apply induced_union_iff_crosses G S B _ hB
  rintro ⟨u, hu, v, hv, hadj⟩
  exact hA ⟨u, hS hu, v, hS hv, hadj⟩

/-- A singleton-subset query is exactly a pooled OR on the singleton's neighborhood bits. -/
theorem neighborhood_response [DecidableEq V] (G : SimpleGraph V) (u : V) (B S : Finset V)
    (hS : S ⊆ B) (hB : ¬InducedOr G B) :
    InducedOr G ({u} ∪ S) ↔ ∃ v ∈ S, G.Adj u v := by
  have hs : ¬InducedOr G S := fun ⟨a, ha, b, hb, h⟩ => hB ⟨a, hS ha, b, hS hb, h⟩
  have hu : ¬InducedOr G {u} := by
    rintro ⟨a, ha, b, hb, h⟩
    simp only [Finset.mem_singleton] at ha hb
    rw [ha, hb] at h
    exact G.irrefl h
  rw [induced_union_iff_crosses G {u} S hu hs]
  simp [Crosses]

/-- Knowing each recovered row on the opposite shore determines every cross edge. -/
theorem cross_edges_eq_of_rows (G H : SimpleGraph V) (A B : Finset V)
    (rows : ∀ u ∈ A, ∀ S : Finset V, S ⊆ B →
      ((∃ v ∈ S, G.Adj u v) ↔ ∃ v ∈ S, H.Adj u v))
    (u v : V) (hu : u ∈ A) (hv : v ∈ B) : G.Adj u v ↔ H.Adj u v := by
  classical
  simpa only [Finset.mem_singleton, exists_eq_left] using
    rows u hu {v} (Finset.singleton_subset_iff.mpr hv)

/-- The cost expression in Lemma 3 is bounded by a square-root active term and the
total bridge edge count. The group-testing costs are the respective square-root terms. -/
theorem row_cost_le {A : Type*} (rows : Finset A) (degree : A → ℕ) (active edges : ℕ)
    (hactive : active ≤ edges) (hedges : ∑ u ∈ rows, degree u = edges) :
    Real.sqrt active + ∑ u ∈ rows, Real.sqrt (degree u) ≤ Real.sqrt edges + edges := by
  have hdegree (d : ℕ) : Real.sqrt (d : ℝ) ≤ d := by
    cases d with
    | zero => simp
    | succ d =>
      have h : (1 : ℝ) ≤ (d.succ : ℕ) := by exact_mod_cast Nat.succ_pos d
      apply (Real.sqrt_le_left (by linarith only [h])).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (by linarith only [h] : 0 ≤ (d.succ : ℝ))]
  apply add_le_add (Real.sqrt_le_sqrt (by exact_mod_cast hactive))
  rw [← hedges, Nat.cast_sum]
  exact Finset.sum_le_sum fun u _ => hdegree (degree u)

variable {I : Type*} [Fintype I]

/-- A bilinear form over the binary field. -/
def binaryPair (B : I → I → ZMod 2) (x y : I → ZMod 2) : ZMod 2 :=
  ∑ i, ∑ j, B i j * (x i * y j)

/-- The induced parity of an upper-triangular binary adjacency weight matrix. -/
def inducedParity (B : I → I → ZMod 2) (x : I → ZMod 2) : ZMod 2 := binaryPair B x x

/-- Bilinearity in the first coordinate. -/
private theorem pair_add_left (B : I → I → ZMod 2) (x y z : I → ZMod 2) :
    binaryPair B (x + y) z = binaryPair B x z + binaryPair B y z := by
  unfold binaryPair
  simp only [← Finset.sum_add_distrib, Pi.add_apply, add_mul, mul_add]

/-- Bilinearity in the second coordinate. -/
private theorem pair_add_right (B : I → I → ZMod 2) (x y z : I → ZMod 2) :
    binaryPair B x (y + z) = binaryPair B x y + binaryPair B x z := by
  unfold binaryPair
  simp only [← Finset.sum_add_distrib, Pi.add_apply, mul_add]

/-- Symmetrizing an upper-triangular adjacency matrix gives the matrix-vector response. -/
def adjacencyProduct (B : I → I → ZMod 2) (v : I → ZMod 2) (i : I) : ZMod 2 :=
  ∑ j, (B i j + B j i) * v j

/-- The two mixed terms in the derivative sum to the symmetrized adjacency dot product. -/
private theorem mixed_terms (B : I → I → ZMod 2) (x v : I → ZMod 2) :
    binaryPair B x v + binaryPair B v x = ∑ i, x i * adjacencyProduct B v i := by
  have ht : binaryPair B v x = ∑ i, ∑ j, B j i * (v j * x i) := by
    unfold binaryPair
    exact Finset.sum_comm
  rw [ht]
  unfold binaryPair adjacencyProduct
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Lemma 16 of [MontanaroShao21]: two parity responses expose a linear phase
with coefficient `adjacencyProduct B v` and a constant independent of `x`. -/
theorem parity_derivative (B : I → I → ZMod 2) (x v : I → ZMod 2) :
    inducedParity B x + inducedParity B (x + v) =
      inducedParity B v + ∑ i, x i * adjacencyProduct B v i := by
  unfold inducedParity
  rw [pair_add_left, pair_add_right, pair_add_right, ← mixed_terms]
  have h : binaryPair B x x + binaryPair B x x = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  linear_combination h

/-- The real phase corresponding to a bit returned by the parity oracle. -/
noncomputable def paritySign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

/-- Composing two parity answers multiplies their phases. -/
private theorem paritySign_add (a b : ZMod 2) :
    paritySign (a + b) = paritySign a * paritySign b := by
  have hbit : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hbit a with rfl | rfl <;> rcases hbit b with rfl | rfl <;>
    norm_num [paritySign, show (1 : ZMod 2) ≠ 0 by decide]
  decide

variable [DecidableEq I]

/-- Uniform Fourier readout of a binary linear phase is concentrated at its
coefficient. Translation by a coordinate of nonzero frequency cancels
the contributions in the off-diagonal case. -/
private theorem linear_phase_average (t : I → ZMod 2) :
    (∑ x : I → ZMod 2, paritySign (∑ i, x i * t i)) /
        (Fintype.card (I → ZMod 2) : ℝ) = if t = 0 then 1 else 0 := by
  classical
  by_cases ht : t = 0
  · simp [ht, paritySign]
  · obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
      by_contra! h
      exact ht (funext h)
    let shift : I → ZMod 2 := Pi.single i 1
    have hshift : (∑ j, shift j * t j) = t i := by
      rw [Finset.sum_eq_single i]
      · simp [shift]
      · intro j _ hj
        simp [shift, Pi.single_eq_of_ne hj]
      · simp
    let phase : (I → ZMod 2) → ℝ := fun x => paritySign (∑ i, x i * t i)
    have hneg (x : I → ZMod 2) : phase (x + shift) = -phase x := by
      simp only [phase, Pi.add_apply, add_mul, Finset.sum_add_distrib, hshift, paritySign_add]
      simp [paritySign, hi]
    have heq : (∑ x, phase (x + shift)) = ∑ x, phase x :=
      Equiv.sum_comp (Equiv.addRight shift) phase
    simp only [hneg, Finset.sum_neg_distrib] at heq
    have hzero : (∑ x, phase x) = 0 := by linarith only [heq]
    change (∑ x, phase x) / _ = _
    simp [ht, hzero]

/-- The two parity oracle inputs used to read the derivative in direction `v`. -/
def parityReadoutQueries (v x : I → ZMod 2) : List (I → ZMod 2) := [x, x + v]

/-- The normalized real Walsh amplitude of the phase computed by the query
transcript, at the proposed output row `y`. -/
noncomputable def parityReadoutAmplitude (B : I → I → ZMod 2) (v y : I → ZMod 2) : ℝ :=
  (∑ x : I → ZMod 2, paritySign
    (((parityReadoutQueries v x).map (inducedParity B)).sum + ∑ i, x i * y i)) /
      (Fintype.card (I → ZMod 2) : ℝ)

/-- Lemma 16 of [MontanaroShao21]. In the Walsh readout of this two-query
phase execution, the squared amplitude is one at the symmetrized
adjacency product and zero elsewhere. Each branch makes exactly two
induced parity oracle calls. -/
theorem parity_readout_execution (B : I → I → ZMod 2) (v y : I → ZMod 2) :
    parityReadoutAmplitude B v y ^ 2 = (if y = adjacencyProduct B v then 1 else 0) ∧
      ∀ x, (parityReadoutQueries v x).length = 2 := by
  classical
  have hbranch (x : I → ZMod 2) :
      ((parityReadoutQueries v x).map (inducedParity B)).sum + ∑ i, x i * y i =
        inducedParity B v + ∑ i, x i * (adjacencyProduct B v + y) i := by
    simp only [parityReadoutQueries, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, parity_derivative, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_assoc]
  have hzero : adjacencyProduct B v + y = 0 ↔ y = adjacencyProduct B v := by
    have hself (z : I → ZMod 2) : z + z = 0 := by
      funext i
      change z i + z i = 0
      rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    constructor
    · intro h
      calc
        y = adjacencyProduct B v + (adjacencyProduct B v + y) := by rw [← add_assoc, hself, zero_add]
        _ = adjacencyProduct B v := by rw [h, add_zero]
    · rintro rfl
      exact hself _
  refine ⟨?_, fun _ => rfl⟩
  simp only [parityReadoutAmplitude, hbranch, paritySign_add, ← Finset.mul_sum,
    mul_div_assoc, linear_phase_average, hzero]
  by_cases hy : y = adjacencyProduct B v <;> by_cases hp : inducedParity B v = 0 <;>
    norm_num [hy, paritySign, hp]

end Qatlib.Papers.HiddenLearn21.Reductions
