/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite geometric output certificates

Distance queries verify an approximate farthest point from a fixed pivot.
Planar orientation and projection queries verify that every input point lies in
the convex hull of the reported vertices. Each input point has a vertex, segment,
or triangle witness. Exact comparisons suffice, including for collinear inputs.
The verifier counts actual queries up to and including its first failed check.
-/

@[expose] public section

namespace Qatlib.Concepts.GraphGeometry.GeometricQueryOutput

open scoped BigOperators

/-- Execute a finite query list, stopping on the first rejection and counting calls. -/
def checkQueries {A : Type*} (answer : A → Bool) : List A → Bool × ℕ
  | [] => (true, 0)
  | q :: rest =>
    if answer q then
      let next := checkQueries answer rest
      (next.1, next.2 + 1)
    else (false, 1)

/-- A query scan accepts exactly when every requested predicate holds. -/
theorem checkQueries_accepts {A : Type*} (answer : A → Bool) (queries : List A) :
    (checkQueries answer queries).1 = true ↔ ∀ q ∈ queries, answer q = true := by
  induction queries with
  | nil => simp [checkQueries]
  | cons q rest ih =>
    cases h : answer q <;> simp [checkQueries, h, ih]

/-- Early rejection can only reduce the total number of queries. -/
theorem checkQueries_count_le {A : Type*} (answer : A → Bool) (queries : List A) :
    (checkQueries answer queries).2 ≤ queries.length := by
  induction queries with
  | nil => simp [checkQueries]
  | cons q rest ih =>
    cases h : answer q <;> simp [checkQueries, h, ih]

/-- Exact distance access to a finite indexed metric input. -/
structure DistanceOracle {P : Type*} [PseudoMetricSpace P] {n : ℕ} (points : Fin n → P) where
  distance : Fin n → Fin n → ℝ
  accurate (i j : Fin n) : distance i j = dist (points i) (points j)

/-- An additive approximate farthest point from the specified pivot. -/
def ApproxFarthest {P : Type*} [PseudoMetricSpace P] {n : ℕ} (points : Fin n → P)
    (pivot chosen : Fin n) (slack : ℝ) : Prop :=
  ∀ i, dist (points pivot) (points i) ≤ dist (points pivot) (points chosen) + slack

/-- Read the candidate distance once and check all points against the resulting threshold. -/
noncomputable def verifyFarthest {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    {points : Fin n → P} (oracle : DistanceOracle points)
    (pivot chosen : Fin n) (slack : ℝ) : Bool × ℕ :=
  let threshold := oracle.distance pivot chosen + slack
  let scan := checkQueries (fun i => decide (oracle.distance pivot i ≤ threshold))
    (List.ofFn fun i : Fin n => i)
  (scan.1, scan.2 + 1)

/-- Distance verification is sound and complete for the stated additive tolerance. -/
theorem verifyFarthest_accepts {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    {points : Fin n → P} (oracle : DistanceOracle points) (pivot chosen : Fin n) (slack : ℝ) :
    (verifyFarthest oracle pivot chosen slack).1 = true ↔ ApproxFarthest points pivot chosen slack := by
  simp only [verifyFarthest, checkQueries_accepts, decide_eq_true_eq, oracle.accurate, ApproxFarthest]
  constructor
  · exact fun valid i => valid i ((List.mem_ofFn' _ _).mpr ⟨i, rfl⟩)
  · exact fun valid i _ => valid i

/-- A farthest-point certificate costs at most one distance per input plus its threshold. -/
theorem verifyFarthest_count_le {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    {points : Fin n → P} (oracle : DistanceOracle points) (pivot chosen : Fin n) (slack : ℝ) :
    (verifyFarthest oracle pivot chosen slack).2 ≤ n + 1 := by
  unfold verifyFarthest
  apply Nat.add_le_add_right
  simpa only [List.length_ofFn] using checkQueries_count_le _ (List.ofFn fun i : Fin n => i)

/-- Twice the oriented area of the triangle with the three supplied vertices. -/
def turn (a b p : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)

/-- Dot product of the edge direction with displacement from its first endpoint. -/
def projection (a b p : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (p.1 - a.1) + (b.2 - a.2) * (p.2 - a.2)

/-- Nonnegative oriented areas certify membership in any convex set containing the triangle. -/
theorem mem_convex_of_triangle {S : Set (ℝ × ℝ)} (convex : Convex ℝ S)
    {a b c p : ℝ × ℝ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (positive : 0 < turn a b c) (ab : 0 ≤ turn a b p) (bc : 0 ≤ turn b c p)
    (ca : 0 ≤ turn c a p) : p ∈ S := by
  let d := turn a b c
  have hd : d ≠ 0 := positive.ne'
  let vertices : Fin 3 → ℝ × ℝ := ![a, b, c]
  let weights : Fin 3 → ℝ := ![turn b c p / d, turn c a p / d, turn a b p / d]
  have nonneg (i : Fin 3) : 0 ≤ weights i := by
    fin_cases i
    · exact div_nonneg bc positive.le
    · exact div_nonneg ca positive.le
    · exact div_nonneg ab positive.le
  have sumWeights : ∑ i : Fin 3, weights i = 1 := by
    simp [Fin.sum_univ_three, weights]
    field_simp [hd]
    dsimp [d, turn]
    ring
  have vertexMem (i : Fin 3) : vertices i ∈ S := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have weightedPoint : ∑ i : Fin 3, weights i • vertices i = p := by
    apply Prod.ext
    · simp [Fin.sum_univ_three, weights, vertices]
      field_simp [hd]
      dsimp [d, turn]
      ring
    · simp [Fin.sum_univ_three, weights, vertices]
      field_simp [hd]
      dsimp [d, turn]
      ring
  rw [← weightedPoint]
  exact convex.sum_mem (fun i _ => nonneg i) sumWeights (fun i _ => vertexMem i)

/-- Collinearity and two inward projections certify segment membership, including endpoints. -/
theorem mem_convex_of_segment {S : Set (ℝ × ℝ)} (convex : Convex ℝ S)
    {a b p : ℝ × ℝ} (ha : a ∈ S) (hb : b ∈ S) (distinct : a ≠ b)
    (collinear : turn a b p = 0) (forward : 0 ≤ projection a b p)
    (backward : 0 ≤ projection b a p) : p ∈ S := by
  let d := projection a b b
  have positive : 0 < d := by
    by_cases xEq : b.1 = a.1
    · have yNe : b.2 ≠ a.2 := fun yEq => distinct (Prod.ext xEq.symm yEq.symm)
      have yPos := mul_self_pos.mpr (sub_ne_zero.mpr yNe)
      exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) yPos
    · have xPos := mul_self_pos.mpr (sub_ne_zero.mpr xEq)
      exact add_pos_of_pos_of_nonneg xPos (mul_self_nonneg _)
  let t := projection a b p / d
  have t0 : 0 ≤ t := div_nonneg forward positive.le
  have reversed : projection b a p = d - projection a b p := by
    dsimp [d, projection]
    ring
  rw [reversed] at backward
  have t1 : t ≤ 1 := (div_le_one positive).mpr (sub_nonneg.mp backward)
  have xWeight : d * (p.1 - a.1) = projection a b p * (b.1 - a.1) := by
    calc
      _ = projection a b p * (b.1 - a.1) - (b.2 - a.2) * turn a b p := by
        dsimp [d, projection, turn]
        ring
      _ = _ := by simp [collinear]
  have yWeight : d * (p.2 - a.2) = projection a b p * (b.2 - a.2) := by
    calc
      _ = projection a b p * (b.2 - a.2) + (b.1 - a.1) * turn a b p := by
        dsimp [d, projection, turn]
        ring
      _ = _ := by simp [collinear]
  have pointEq : (1 - t) • a + t • b = p := by
    apply Prod.ext
    · change (1 - t) * a.1 + t * b.1 = p.1
      dsimp [t]
      field_simp [positive.ne']
      linarith only [xWeight]
    · change (1 - t) * a.2 + t * b.2 = p.2
      dsimp [t]
      field_simp [positive.ne']
      linarith only [yWeight]
  rw [← pointEq]
  exact convex ha hb (sub_nonneg.mpr t1) t0 (by ring)

/-- The exact planar queries used by the convex hull verifier. -/
inductive PlaneQuery (n : ℕ) where
  | same (a b : Fin n)
  | distinct (a b : Fin n)
  | positiveTurn (a b p : Fin n)
  | nonnegativeTurn (a b p : Fin n)
  | zeroTurn (a b p : Fin n)
  | inward (a b p : Fin n)

/-- Planar point equality, oriented area and directed projection are available as oracle reads. -/
structure PlaneOracle {n : ℕ} (points : Fin n → ℝ × ℝ) where
  same : Fin n → Fin n → Bool
  area : Fin n → Fin n → Fin n → ℝ
  along : Fin n → Fin n → Fin n → ℝ
  same_spec (a b : Fin n) : same a b = true ↔ points a = points b
  area_spec (a b p : Fin n) : area a b p = turn (points a) (points b) (points p)
  along_spec (a b p : Fin n) : along a b p = projection (points a) (points b) (points p)

/-- The exact geometric meaning of each queried comparison. -/
def PlaneQuery.Holds {n : ℕ} (points : Fin n → ℝ × ℝ) : PlaneQuery n → Prop
  | .same a b => points a = points b
  | .distinct a b => points a ≠ points b
  | .positiveTurn a b p => 0 < turn (points a) (points b) (points p)
  | .nonnegativeTurn a b p => 0 ≤ turn (points a) (points b) (points p)
  | .zeroTurn a b p => turn (points a) (points b) (points p) = 0
  | .inward a b p => 0 ≤ projection (points a) (points b) (points p)

/-- Each comparison reads one value from the chosen oracle. -/
noncomputable def PlaneOracle.answer {n : ℕ} {points : Fin n → ℝ × ℝ}
    (oracle : PlaneOracle points) : PlaneQuery n → Bool
  | .same a b => oracle.same a b
  | .distinct a b => !oracle.same a b
  | .positiveTurn a b p => decide (0 < oracle.area a b p)
  | .nonnegativeTurn a b p => decide (0 ≤ oracle.area a b p)
  | .zeroTurn a b p => decide (oracle.area a b p = 0)
  | .inward a b p => decide (0 ≤ oracle.along a b p)

/-- An accepted oracle comparison has its advertised geometric meaning. -/
theorem PlaneOracle.answer_true_iff {n : ℕ} {points : Fin n → ℝ × ℝ}
    (oracle : PlaneOracle points) (q : PlaneQuery n) :
    oracle.answer q = true ↔ q.Holds points := by
  cases q <;> simp [PlaneOracle.answer, PlaneQuery.Holds, oracle.same_spec, oracle.area_spec,
    oracle.along_spec, ← Bool.not_eq_true]

/-- Report a vertex coincidence, a containing segment, or a containing oriented triangle. -/
inductive HullWitness (V : Type*) where
  | vertex (a : V)
  | segment (a b : V)
  | triangle (a b c : V)

/-- Each witness uses at most four comparisons in total. -/
def witnessQueries {n : ℕ} {chosen : Finset (Fin n)} (p : Fin n) :
    HullWitness {i : Fin n // i ∈ chosen} → List (PlaneQuery n)
  | .vertex a => [.same a p]
  | .segment a b => [.distinct a b, .zeroTurn a b p, .inward a b p, .inward b a p]
  | .triangle a b c =>
      [.positiveTurn a b c, .nonnegativeTurn a b p, .nonnegativeTurn b c p, .nonnegativeTurn c a p]

/-- A candidate hull supplies one local cover witness per input point. -/
structure HullCertificate (n : ℕ) where
  chosen : Finset (Fin n)
  cover : Fin n → HullWitness {i : Fin n // i ∈ chosen}

/-- Compile the witness queries in input order. -/
def HullCertificate.queries {n : ℕ} (certificate : HullCertificate n) : List (PlaneQuery n) :=
  (List.ofFn fun i : Fin n => i).flatMap fun i => witnessQueries i (certificate.cover i)

/-- Verify the hull certificate and return the actual number of oracle comparisons. -/
noncomputable def verifyHull {n : ℕ} {points : Fin n → ℝ × ℝ}
    (oracle : PlaneOracle points) (certificate : HullCertificate n) : Bool × ℕ :=
  checkQueries oracle.answer certificate.queries

/-- At most four comparisons per input point suffice to check the full hull certificate. -/
theorem verifyHull_count_le {n : ℕ} {points : Fin n → ℝ × ℝ}
    (oracle : PlaneOracle points) (certificate : HullCertificate n) :
    (verifyHull oracle certificate).2 ≤ 4 * n := by
  apply (checkQueries_count_le _ _).trans
  have bound (xs : List (Fin n)) :
      (xs.flatMap fun i => witnessQueries i (certificate.cover i)).length ≤ 4 * xs.length := by
    induction xs with
    | nil => simp
    | cons i is ih =>
      have length : (witnessQueries i (certificate.cover i)).length ≤ 4 := by
        cases certificate.cover i <;> simp [witnessQueries]
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  simpa only [HullCertificate.queries, List.length_ofFn] using bound (List.ofFn fun i => i)

/-- An accepted certificate proves that the reported subset has exactly the input convex hull. -/
theorem verifyHull_sound {n : ℕ} {points : Fin n → ℝ × ℝ}
    (oracle : PlaneOracle points) (certificate : HullCertificate n)
    (accepted : (verifyHull oracle certificate).1 = true) :
    convexHull ℝ (points '' (↑certificate.chosen : Set (Fin n))) =
      convexHull ℝ (Set.range points) := by
  let selected := points '' (↑certificate.chosen : Set (Fin n))
  have convex := convex_convexHull ℝ selected
  have vertex (i : {i : Fin n // i ∈ certificate.chosen}) : points i ∈ convexHull ℝ selected :=
    subset_convexHull ℝ _ ⟨i, i.2, rfl⟩
  have checked := (checkQueries_accepts oracle.answer certificate.queries).mp accepted
  apply le_antisymm
  · apply convexHull_mono
    rintro _ ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩
  · apply convexHull_min _ convex
    rintro _ ⟨i, rfl⟩
    have read (q : PlaneQuery n) (hq : q ∈ witnessQueries i (certificate.cover i)) :
        q.Holds points := (oracle.answer_true_iff q).1
      (checked q (List.mem_flatMap.mpr ⟨i, (List.mem_ofFn' _ _).mpr ⟨i, rfl⟩, hq⟩))
    cases witness : certificate.cover i with
    | vertex a =>
      have eq : points a = points i :=
        read (.same a i) (by simp [witness, witnessQueries])
      rw [← eq]
      exact vertex a
    | segment a b =>
      exact mem_convex_of_segment convex (vertex a) (vertex b)
        (read (.distinct a b) (by simp [witness, witnessQueries]))
        (read (.zeroTurn a b i) (by simp [witness, witnessQueries]))
        (read (.inward a b i) (by simp [witness, witnessQueries]))
        (read (.inward b a i) (by simp [witness, witnessQueries]))
    | triangle a b c =>
      exact mem_convex_of_triangle convex (vertex a) (vertex b) (vertex c)
        (read (.positiveTurn a b c) (by simp [witness, witnessQueries]))
        (read (.nonnegativeTurn a b i) (by simp [witness, witnessQueries]))
        (read (.nonnegativeTurn b c i) (by simp [witness, witnessQueries]))
        (read (.nonnegativeTurn c a i) (by simp [witness, witnessQueries]))

end Qatlib.Concepts.GraphGeometry.GeometricQueryOutput
