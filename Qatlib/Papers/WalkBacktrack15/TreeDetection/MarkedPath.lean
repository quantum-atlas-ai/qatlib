/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The marked-path fixed vector

This is the marked case of [MontanaroBacktrack15], Lemma 6 and equation (1).
The nonroot path has one successor at each unmarked path vertex and no incoming
edge from an off-path vertex. For the actual local diffusion normals, alternating
signs give zero overlap with every unmarked block. The two parity layers
therefore fix the vector, whose normalized squared root overlap is at least
one half. The layer description uses the disjoint stars of a tree.

[Fixed preprint](https://arxiv.org/pdf/1509.02374v2)
-/

@[expose] public section

open Finset

namespace Qatlib.Papers.WalkBacktrack15.TreeDetection

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real amplitudes of equation (1). The finite set contains only nonroot path vertices. -/
noncomputable def markedPathAmplitude (root : V) (n : ℕ) (path : Finset V)
    (depth : V → ℕ) (v : V) : ℝ :=
  if v = root then Real.sqrt n else if v ∈ path then (-1 : ℝ) ^ depth v else 0

/-- The unnormalized normal of the local reflection block, with root children weighted
by the square root of the depth bound. -/
noncomputable def localNormal (root : V) (n : ℕ) (children : V → Finset V)
    (v y : V) : ℝ :=
  (if y = v then 1 else 0) + if y ∈ children v then
    (if v = root then Real.sqrt n else 1) else 0

/-- Apply the simultaneous rank-one reflection corrections at the unmarked centers of
a layer. On disjoint stars this is the direct sum of their local diffusions. -/
noncomputable def diffuseLayer (root : V) (n : ℕ) (children : V → Finset V)
    (marked : V → Bool) (centers : Finset V) (f : V → ℝ) (y : V) : ℝ :=
  f y - ∑ v ∈ centers.filter (fun v ↦ marked v = false),
    2 * (∑ z, localNormal root n children v z * f z) /
      (∑ z, (localNormal root n children v z) ^ 2) * localNormal root n children v y

/-- The scalar product with a block normal reduces to the center and weighted children. -/
private theorem localNormal_dot (root : V) (n : ℕ) (children : V → Finset V)
    (v : V) (f : V → ℝ) :
    (∑ y, localNormal root n children v y * f y) =
      f v + (if v = root then Real.sqrt n else 1) * ∑ y ∈ children v, f y := by
  classical
  simp only [localNormal, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [← Finset.sum_filter]
  simp

/-- Each unmarked center meets the marked path either in two consecutive vertices
or in no vertices. Its unnormalized diffusion normal is orthogonal to the path vector. -/
theorem marked_path_orthogonal (root : V) (n : ℕ) (children : V → Finset V)
    (marked : V → Bool) (path : Finset V) (depth : V → ℕ)
    (hDepth : depth root = 0)
    (hNoRoot : ∀ v, root ∉ children v)
    (hStep : ∀ v, marked v = false → (v = root ∨ v ∈ path) →
      ∃ y, y ∈ path ∧ depth y = depth v + 1 ∧ (children v).filter (· ∈ path) = {y})
    (hOff : ∀ v, v ≠ root → v ∉ path → (children v).filter (· ∈ path) = ∅)
    {v : V} (hv : marked v = false) :
    (∑ y, localNormal root n children v y * markedPathAmplitude root n path depth y) = 0 := by
  rw [localNormal_dot]
  have hChildren :
      (∑ y ∈ children v, markedPathAmplitude root n path depth y) =
        ∑ y ∈ (children v).filter (· ∈ path), (-1 : ℝ) ^ depth y := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y hy
    have hyRoot : y ≠ root := fun h ↦ hNoRoot v (h ▸ hy)
    simp [markedPathAmplitude, hyRoot]
  rw [hChildren]
  by_cases hvRoot : v = root
  · subst v
    obtain ⟨y, _, hyDepth, hy⟩ := hStep root hv (Or.inl rfl)
    simp [hy, hyDepth, hDepth, markedPathAmplitude]
  · by_cases hvPath : v ∈ path
    · obtain ⟨y, _, hyDepth, hy⟩ := hStep v hv (Or.inr hvPath)
      simp [hy, hyDepth, pow_succ, markedPathAmplitude, hvRoot, hvPath]
    · simp [hOff v hvRoot hvPath, markedPathAmplitude, hvRoot, hvPath]

/-- Equation (1) is fixed by every parity layer, so also by their two-layer walk step. -/
theorem diffuseLayer_marked_path (root : V) (n : ℕ) (children : V → Finset V)
    (marked : V → Bool) (path : Finset V) (depth : V → ℕ)
    (hDepth : depth root = 0)
    (hNoRoot : ∀ v, root ∉ children v)
    (hStep : ∀ v, marked v = false → (v = root ∨ v ∈ path) →
      ∃ y, y ∈ path ∧ depth y = depth v + 1 ∧ (children v).filter (· ∈ path) = {y})
    (hOff : ∀ v, v ≠ root → v ∉ path → (children v).filter (· ∈ path) = ∅)
    (centers : Finset V) :
    diffuseLayer root n children marked centers (markedPathAmplitude root n path depth) =
      markedPathAmplitude root n path depth := by
  funext y
  unfold diffuseLayer
  suffices h : (∑ v ∈ centers.filter (fun v ↦ marked v = false),
      2 * (∑ z, localNormal root n children v z * markedPathAmplitude root n path depth z) /
        (∑ z, (localNormal root n children v z) ^ 2) * localNormal root n children v y) = 0 by
    rw [h, sub_zero]
  apply Finset.sum_eq_zero
  intro v hv
  rw [marked_path_orthogonal root n children marked path depth hDepth hNoRoot hStep hOff
    (Finset.mem_filter.mp hv).2]
  simp

/-- The squared Euclidean norm of the path vector is the depth bound plus its path length. -/
theorem marked_path_sq_norm (root : V) (n : ℕ) (path : Finset V) (depth : V → ℕ)
    (hRoot : root ∉ path) :
    (∑ v, markedPathAmplitude root n path depth v ^ 2) = (n : ℝ) + path.card := by
  classical
  have hPoint (v : V) : markedPathAmplitude root n path depth v ^ 2 =
      (if v = root then (n : ℝ) else 0) + if v ∈ path then 1 else 0 := by
    by_cases hv : v = root
    · subst v
      simp [markedPathAmplitude, hRoot, Real.sq_sqrt]
    · by_cases hp : v ∈ path
      · simp only [markedPathAmplitude, hv, hp, ite_false, ite_true, zero_add]
        rw [← pow_mul, Nat.mul_comm (depth v) 2, pow_mul]
        norm_num
      · simp [markedPathAmplitude, hv, hp]
  simp_rw [hPoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp

/-- For a nonzero depth bound the normalized marked-path eigenvector contributes
at least one half of the squared root overlap. -/
theorem marked_path_root_overlap (root : V) (n : ℕ) (path : Finset V) (depth : V → ℕ)
    (hRoot : root ∉ path) (hn : 0 < n) (hDepth : path.card ≤ n) :
    (1 / 2 : ℝ) ≤ markedPathAmplitude root n path depth root ^ 2 /
      ∑ v, markedPathAmplitude root n path depth v ^ 2 := by
  rw [marked_path_sq_norm root n path depth hRoot]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hDepth' : (path.card : ℝ) ≤ n := by exact_mod_cast hDepth
  simp only [markedPathAmplitude, ite_true, Real.sq_sqrt (le_of_lt hn')]
  apply (le_div_iff₀ (by positivity)).2
  linarith

end Qatlib.Papers.WalkBacktrack15.TreeDetection
