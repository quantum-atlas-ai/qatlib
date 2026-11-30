/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Triangle predicates and addressed oracles

An edge address is the increasing representative of an unordered pair of distinct vertices.
Triangle witnesses are increasing triples. We distinguish Boolean adjacency, exact integer sums
on present edges, and the complete-graph modular triangle-sum problem. The last problem is the
hard realization of the triangle certificate structure in [BelovsRosmanis2012], Proposition 13
([arXiv:1210.3279v2](https://arxiv.org/abs/1210.3279v2)).

Canonical residues reduce modular triangle sum to three public integer targets with an identical
coherent query on each target instance. One permutation of the query basis counts as one query.
The construction counts oracle calls and imposes no time bound on operations between queries.
-/

namespace Qatlib.Foundations.GraphQuery.TriangleModels

/-- An unordered pair of distinct vertices, stored in increasing order. -/
abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- An unordered triple of distinct vertices, stored in increasing order. -/
abbrev Triangle (n : ℕ) := {p : Fin n × Fin n × Fin n // p.1 < p.2.1 ∧ p.2.1 < p.2.2}

/-- The edge between the first and second vertices. -/
def Triangle.ab {n : ℕ} (t : Triangle n) : Edge n := ⟨(t.1.1, t.1.2.1), t.2.1⟩

/-- The edge between the second and third vertices. -/
def Triangle.bc {n : ℕ} (t : Triangle n) : Edge n := ⟨(t.1.2.1, t.1.2.2), t.2.2⟩

/-- The edge between the first and third vertices. -/
def Triangle.ac {n : ℕ} (t : Triangle n) : Edge n := ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩

/-- The three input coordinates required by a triangle certificate. -/
def Triangle.edges {n : ℕ} (t : Triangle n) : Finset (Edge n) := {t.ab, t.bc, t.ac}

/-- Each triangle certificate uses exactly three different oracle addresses. -/
theorem Triangle.edges_card {n : ℕ} (t : Triangle n) : t.edges.card = 3 := by
  have habbc : t.ab ≠ t.bc := fun h => t.2.1.ne (congrArg (fun e : Edge n => e.1.1) h)
  have habac : t.ab ≠ t.ac := fun h => t.2.2.ne (congrArg (fun e : Edge n => e.1.2) h)
  have hbcac : t.bc ≠ t.ac := fun h => t.2.1.ne' (congrArg (fun e : Edge n => e.1.1) h)
  exact Finset.card_triple_eq_three_iff.mpr ⟨habbc, habac, hbcac⟩

/-- Adjacency bits of a simple graph on the canonical edge addresses. -/
def adjacencyBits {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Edge n) : Bool :=
  decide (G.Adj e.1.1 e.1.2)

/-- A Boolean input accepts a witness when all three queried edges are present. -/
def AdjacencyTriangle {n : ℕ} (x : Edge n → Bool) (t : Triangle n) : Prop :=
  x t.ab = true ∧ x t.bc = true ∧ x t.ac = true

/-- The Boolean witness predicate agrees with pairwise adjacency in the underlying simple graph. -/
theorem adjacency_triangle_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : Triangle n) : AdjacencyTriangle (adjacencyBits G) t ↔
    G.Adj t.1.1 t.1.2.1 ∧ G.Adj t.1.2.1 t.1.2.2 ∧ G.Adj t.1.1 t.1.2.2 := by
  constructor
  · rintro ⟨hab, hbc, hac⟩
    exact ⟨of_decide_eq_true hab, of_decide_eq_true hbc, of_decide_eq_true hac⟩
  · rintro ⟨hab, hbc, hac⟩
    exact ⟨decide_eq_true hab, decide_eq_true hbc, decide_eq_true hac⟩

/-- The three-vertex set returned by a triangle witness. -/
def Triangle.vertices {n : ℕ} (t : Triangle n) : Finset (Fin n) := {t.1.1, t.1.2.1, t.1.2.2}

/-- The canonical witness has exactly three vertices. -/
theorem Triangle.vertices_card {n : ℕ} (t : Triangle n) : t.vertices.card = 3 := by
  exact Finset.card_triple_eq_three_iff.mpr ⟨t.2.1.ne, (t.2.1.trans t.2.2).ne, t.2.2.ne⟩

/-- A Boolean witness represents the three-element pairwise-adjacent vertex set used in the
unweighted finding problem. -/
theorem adjacency_triangle_iff_pairwise {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : Triangle n) : AdjacencyTriangle (adjacencyBits G) t ↔
    ∀ u ∈ t.vertices, ∀ v ∈ t.vertices, u ≠ v → G.Adj u v := by
  rw [adjacency_triangle_iff]
  constructor
  · rintro ⟨hab, hbc, hac⟩ u hu v hv hne
    simp only [Triangle.vertices, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | assumption | exact SimpleGraph.Adj.symm (by assumption)
  · intro h
    exact ⟨h _ (by simp [Triangle.vertices]) _ (by simp [Triangle.vertices]) t.2.1.ne,
      h _ (by simp [Triangle.vertices]) _ (by simp [Triangle.vertices]) t.2.2.ne,
      h _ (by simp [Triangle.vertices]) _ (by simp [Triangle.vertices]) (t.2.1.trans t.2.2).ne⟩

/-- A weighted input supplies an integer on each present edge. A missing edge cannot certify a
triangle, including when the target sum is zero. -/
def ExactTriangle {n : ℕ} (x : Edge n → Option ℤ) (target : ℤ) (t : Triangle n) : Prop :=
  ∃ a b c : ℤ, x t.ab = some a ∧ x t.bc = some b ∧ x t.ac = some c ∧ a + b + c = target

/-- Assigning weight zero to every present edge embeds Boolean adjacency in the
zero-target exact problem. -/
theorem adjacency_triangle_iff_zero_weight {n : ℕ} (x : Edge n → Bool) (t : Triangle n) :
    AdjacencyTriangle x t ↔ ExactTriangle (fun e => if x e then some 0 else none) 0 t := by
  cases hab : x t.ab <;> cases hbc : x t.bc <;> cases hac : x t.ac <;>
    simp [AdjacencyTriangle, ExactTriangle, hab, hbc, hac]

/-- A triangle of the complete residue-weighted graph is marked when its sum is zero modulo `q`. -/
def ModularTriangle {n q : ℕ} (x : Edge n → ZMod q) (t : Triangle n) : Prop :=
  x t.ab + x t.bc + x t.ac = 0

/-- Any two residues determine a unique third one in the zero-sum relation, the
strength-two orthogonal array used in the modular instance of [BelovsRosmanis2012],
Theorem 5. Commutativity makes the same completion law apply to each missing position. -/
theorem exists_unique_modular_completion {q : ℕ} (a b : ZMod q) :
    ∃! c : ZMod q, a + b + c = 0 := by
  refine ⟨-(a + b), add_neg_cancel _, fun c hc => ?_⟩
  exact (eq_neg_iff_add_eq_zero).2 (by simpa only [add_comm c] using hc)

/-- The finding contract returns a valid witness or correctly reports that none exists. The
corresponding decision predicate is existence of a witness. -/
def CorrectOutput {n : ℕ} (valid : Triangle n → Prop) : Option (Triangle n) → Prop
  | some t => valid t
  | none => ¬ ∃ t, valid t

/-- An addressed response oracle acts by a translation on the answer register. Over a finite
register this permutation acts coherently by linear extension from the query basis. -/
def responseOracle {I A R : Type*} [AddGroup R] (encode : A → R) (x : I → A) :
    I × R ≃ I × R where
  toFun p := (p.1, p.2 + encode (x p.1))
  invFun p := (p.1, p.2 - encode (x p.1))
  left_inv p := by simp
  right_inv p := by simp

/-- The coherent oracle permutes the standard basis of the complex Euclidean query space.
The resulting linear isometry preserves the Hilbert-space norm on every superposition. -/
noncomputable def coherentOracle {B : Type*} [Fintype B] (query : B ≃ B) :
    EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B :=
  ((EuclideanSpace.basisFun B ℂ).reindex query).repr

/-- The outgoing amplitude of a basis state is the incoming amplitude at its inverse image. -/
theorem coherent_oracle_apply {B : Type*} [Fintype B] (query : B ≃ B)
    (ψ : EuclideanSpace ℂ B) (b : B) : coherentOracle query ψ b = ψ (query.symm b) := by
  simp [coherentOracle]

/-- A Boolean adjacency query is an addition in the two-element answer register. -/
def adjacencyOracle {n : ℕ} (x : Edge n → Bool) : Edge n × ZMod 2 ≃ Edge n × ZMod 2 :=
  responseOracle (fun b => if b then 1 else 0) x

/-- The complete integer-weighted input encoded by canonical nonnegative residues. -/
def residueWeights {n q : ℕ} (x : Edge n → ZMod q) (e : Edge n) : ℤ := (x e).val

/-- The restricted integer oracle shares the modular query permutation, including on an answer
register in superposition. The encoding is lossless on the canonical representatives. -/
theorem residue_weights_oracle {n q : ℕ} [NeZero q] (x : Edge n → ZMod q) :
    responseOracle (fun z : ℤ => (z : ZMod q)) (residueWeights x) = responseOracle id x := by
  apply Equiv.ext
  intro p
  simp [responseOracle, residueWeights]

/-- The modular query and its restricted integer counterpart are the same isometry on the
entire complex Euclidean state space. -/
theorem residue_weights_coherent_oracle {n q : ℕ} [NeZero q]
    (x : Edge n → ZMod q) :
    coherentOracle (responseOracle (fun z : ℤ => (z : ZMod q)) (residueWeights x)) =
      coherentOracle (responseOracle id x) := by rw [residue_weights_oracle]

/-- A different integer response encoding can be simulated with one modular query to a
clean ancillary register, a fixed update, and one inverse modular query to clear the register. -/
theorem residue_query_compute_uncompute {n q : ℕ} {R : Type*} [AddGroup R]
    (encode : ℤ → R) (x : Edge n → ZMod q) (e : Edge n) (z : R) :
    let query := responseOracle id x
    let loaded := query (e, 0)
    (query.symm loaded, z + encode (loaded.2.val : ℤ)) =
      ((e, 0), (responseOracle encode (residueWeights x) (e, z)).2) := by
  simp [responseOracle, residueWeights]

/-- For each witness, the modular zero test is the disjunction of three exact integer tests.
Changing the public target between these tests does not change the edge oracle. -/
theorem modular_triangle_iff_exact {n q : ℕ} [NeZero q] (x : Edge n → ZMod q)
    (t : Triangle n) : ModularTriangle x t ↔
    ∃ k : Fin 3, ExactTriangle (fun e => some (residueWeights x e)) ((k.val : ℤ) * q) t := by
  let s := residueWeights x t.ab + residueWeights x t.bc + residueWeights x t.ac
  have hs0 : 0 ≤ s := by
    change 0 ≤ ((x t.ab).val : ℤ) + (x t.bc).val + (x t.ac).val
    omega
  have hsq : s < 3 * (q : ℤ) := by
    have ha : ((x t.ab).val : ℤ) < q := by exact_mod_cast (x t.ab).val_lt
    have hb : ((x t.bc).val : ℤ) < q := by exact_mod_cast (x t.bc).val_lt
    have hc : ((x t.ac).val : ℤ) < q := by exact_mod_cast (x t.ac).val_lt
    change ((x t.ab).val : ℤ) + (x t.bc).val + (x t.ac).val < _
    omega
  have hq : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hdvd : ModularTriangle x t ↔ (q : ℤ) ∣ s := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd s q]
    simp [ModularTriangle, s, residueWeights]
  have hexact (target : ℤ) : ExactTriangle (fun e => some (residueWeights x e)) target t ↔
      s = target := by
    constructor
    · rintro ⟨a, b, c, ha, hb, hc, hsum⟩
      simpa only [s, Option.some.inj ha, Option.some.inj hb, Option.some.inj hc] using hsum
    · intro h
      exact ⟨_, _, _, rfl, rfl, rfl, h⟩
  rw [hdvd]
  simp only [hexact]
  constructor
  · rintro ⟨k, hk⟩
    have hk0 : 0 ≤ k := by
      by_contra! h
      rw [hk] at hs0
      exact (not_lt_of_ge hs0) (mul_neg_of_pos_of_neg hq h)
    have hk3 : k < 3 := by
      by_contra! h
      rw [hk, mul_comm (3 : ℤ)] at hsq
      exact (not_le_of_gt hsq) (mul_le_mul_of_nonneg_left h hq.le)
    refine ⟨⟨k.toNat, by omega⟩, ?_⟩
    change s = (k.toNat : ℤ) * q
    rw [Int.toNat_of_nonneg hk0, mul_comm, ← hk]
  · rintro ⟨k, hk⟩
    exact ⟨k.val, hk.trans (mul_comm _ _)⟩

end Qatlib.Foundations.GraphQuery.TriangleModels
