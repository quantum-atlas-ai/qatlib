/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GraphConnect03.RelationBound.HiddenPortRelation
public import Qatlib.Concepts.Discrete.Flows.GraphConnect.LowerReduct.RelationQueryBound

@[expose] public section

/-!
# Finite-alphabet query lower bounds for parity graph oracles

The parity encoding gives linear query lower bounds for the directed and
undirected adjacency matrices and the one-port adjacency list. The
hidden-port list uses vertex labels as the oracle alphabet and pairs of
vertices and outward ports as query coordinates. The changed-coordinate
loads give the lower bound for the finite-alphabet phase oracle.

See [DurrMhallaLei2003], Lemma 2 and Theorem 4.
-/

set_option autoImplicit false

namespace Qatlib.Papers.GraphConnect03.RelationBound

open Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Papers.GraphConnect03.MainResults.LowerBounds
open Qatlib.Concepts.GraphConnect.LowerReduct

noncomputable section

/-- Oracle answers determined by one parity column per coordinate require at least
`p / 16` queries to recover parity, whenever a circuit succeeds on every input. -/
theorem parity_phase_query_bound {p n q : ℕ} [NeZero p] [NeZero q]
    {W : Type} [Fintype W]
    (input : (ZMod p → Bool) → Fin n → Fin q) (column : Fin n → ZMod p)
    (hlocal : ∀ x y i, x (column i) = y (column i) → input x i = input y i)
    (C : Circuit ((Fin n × Fin q) × W)) (psi : QState ((Fin n × Fin q) × W))
    (out : Bool → Matrix ((Fin n × Fin q) × W) ((Fin n × Fin q) × W) ℂ)
    (hrun : IsBoundedErrorRun input parityOf C psi out (1 / 4)) :
    (p : ℝ) / 16 ≤ (QueryCount C : ℝ) := by
  classical
  have h := relation_phase_query_bound input parityOf parityNeighbors p 1 parity_degree
    parity_neighbors_symm (fun _ _ => parity_neighbors_opposite)
    (fun x y i _ _ => by
      simpa using Nat.mul_le_mul
        (parity_load_le_one (fun z => input z i) x (column i) (fun z => hlocal x z i))
        (parity_load_le_one (fun z => input z i) y (column i) (fun z => hlocal y z i)))
    C psi out hrun
  norm_num at h
  linarith

/-- A finite-ordinal encoding of the directed adjacency matrix with a Boolean alphabet. -/
def parityMatrixPhaseInput {p : ℕ} [NeZero p] (x : ZMod p → Bool)
    (i : Fin (Fintype.card (LayerVertex p × LayerVertex p))) : Fin 2 :=
  if parityMatrix x ((Fintype.equivFin _).symm i) then 1 else 0

/-- Directed strong connectivity on the `2 * p` vertex parity matrices requires at least
`p / 16` adjacency phase queries at error at most one quarter. -/
theorem parity_matrix_query_lower_bound {p : ℕ} [NeZero p]
    {W : Type} [Fintype W]
    (C : Circuit ((Fin (Fintype.card (LayerVertex p × LayerVertex p)) × Fin 2) × W))
    (psi : QState ((Fin (Fintype.card (LayerVertex p × LayerVertex p)) × Fin 2) × W))
    (out : Bool → Matrix _ _ ℂ)
    (hrun : IsBoundedErrorRun parityMatrixPhaseInput parityOf C psi out (1 / 4)) :
    (p : ℝ) / 16 ≤ (QueryCount C : ℝ) := by
  refine parity_phase_query_bound parityMatrixPhaseInput
    (fun i => ((Fintype.equivFin (LayerVertex p × LayerVertex p)).symm i).1.1)
    (fun x y i h => ?_) C psi out hrun
  unfold parityMatrixPhaseInput
  rw [parity_matrix_eq_of_bit_eq x y _ h]

/-- The finite-ordinal encoding of the undirected adjacency entries. -/
def parityUndirectedPhaseInput {p : ℕ} [NeZero p] (x : ZMod p → Bool)
    (i : Fin (Fintype.card (LayerVertex p × LayerVertex p))) : Fin 2 :=
  if parityUndirectedMatrix x ((Fintype.equivFin _).symm i) then 1 else 0

/-- Undirected connectivity on the parity matrices with at least three columns requires
`p / 16` adjacency phase queries at error at most one quarter. -/
theorem parity_undirected_matrix_query_lower_bound {p : ℕ} [NeZero p] (hp : 2 < p)
    {W : Type} [Fintype W]
    (C : Circuit ((Fin (Fintype.card (LayerVertex p × LayerVertex p)) × Fin 2) × W))
    (psi : QState ((Fin (Fintype.card (LayerVertex p × LayerVertex p)) × Fin 2) × W))
    (out : Bool → Matrix _ _ ℂ)
    (hrun : IsBoundedErrorRun parityUndirectedPhaseInput parityOf C psi out (1 / 4)) :
    (p : ℝ) / 16 ≤ (QueryCount C : ℝ) := by
  refine parity_phase_query_bound parityUndirectedPhaseInput
    (fun i => parityUndirectedColumn ((Fintype.equivFin _).symm i))
    (fun x y i h => ?_) C psi out hrun
  unfold parityUndirectedPhaseInput
  rw [parity_undirected_matrix_eq_of_bit_eq hp x y _ h]

/-- The one-port list after indexing both source and target vertex names by ordinals. -/
def parityListPhaseInput {p : ℕ} [NeZero p] (x : ZMod p → Bool)
    (i : Fin (Fintype.card (LayerVertex p))) : Fin (Fintype.card (LayerVertex p)) :=
  Fintype.equivFin _ (parityList x ((Fintype.equivFin _).symm i) ())

/-- Strong connectivity on one-in, one-out parity lists requires at least `p / 16`
list phase queries at error at most one quarter. -/
theorem parity_list_query_lower_bound {p : ℕ} [NeZero p]
    {W : Type} [Fintype W]
    (C : Circuit ((Fin (Fintype.card (LayerVertex p)) × Fin (Fintype.card (LayerVertex p))) × W))
    (psi : QState ((Fin (Fintype.card (LayerVertex p)) × Fin (Fintype.card (LayerVertex p))) × W))
    (out : Bool → Matrix _ _ ℂ)
    (hrun : IsBoundedErrorRun parityListPhaseInput parityOf C psi out (1 / 4)) :
    (p : ℝ) / 16 ≤ (QueryCount C : ℝ) := by
  refine parity_phase_query_bound parityListPhaseInput (fun i => ((Fintype.equivFin
    (LayerVertex p)).symm i).1) (fun x y i h => ?_) C psi out hrun
  unfold parityListPhaseInput
  rw [(parity_list_eq_iff x y _).2 h]

end

section

variable {p k : ℕ} [NeZero p] [NeZero k]

/-- Reindex the list coordinates and vertex symbols by finite ordinals for the phase oracle. -/
noncomputable def hiddenPortPhaseInput (x : HiddenPortInput p k)
    (i : Fin (Fintype.card (HiddenPortVertex p k × ZMod k))) :
    Fin (Fintype.card (HiddenPortVertex p k)) :=
  Fintype.equivFin _ (hiddenPortList x ((Fintype.equivFin _).symm i))

/-- The Boolean decision label for the hidden-port strong-connectivity problem. -/
noncomputable def hiddenPortAnswer (x : HiddenPortInput p k) : Bool :=
  parityOf (fun j => (x j).1)

/-- Binary decisions of strong connectivity on the hidden-port family require at least
`p * sqrt (k - 1) / 16` phase queries at error at most one quarter. -/
theorem hidden_port_query_lower_bound {W : Type} [Fintype W] (hk : 1 < k)
    (C : Circuit ((Fin (Fintype.card (HiddenPortVertex p k × ZMod k)) ×
      Fin (Fintype.card (HiddenPortVertex p k))) × W))
    (psi : QState ((Fin (Fintype.card (HiddenPortVertex p k × ZMod k)) ×
      Fin (Fintype.card (HiddenPortVertex p k))) × W))
    (out : Bool → Matrix _ _ ℂ)
    (hrun : IsBoundedErrorRun hiddenPortPhaseInput hiddenPortAnswer C psi out (1 / 4)) :
    (p : ℝ) * Real.sqrt (k - 1 : ℕ) / 16 ≤ (QueryCount C : ℝ) := by
  classical
  have h := relation_phase_query_bound hiddenPortPhaseInput hiddenPortAnswer hiddenPortNeighbors
    (p * (k - 1)^2) ((k - 1)^3) hidden_port_degree
    (fun _ _ => ⟨fun h => mem_hidden_port_neighbors.mpr
        (hidden_port_related_symm (mem_hidden_port_neighbors.mp h)),
      fun h => mem_hidden_port_neighbors.mpr
        (hidden_port_related_symm (mem_hidden_port_neighbors.mp h))⟩)
    (fun x y h => by
      unfold hiddenPortAnswer
      rw [hidden_port_related_parity (mem_hidden_port_neighbors.mp h)]
      cases parityOf (fun j => (x j).1) <;> decide)
    (fun x y i h hc => by
      have hc' : hiddenPortList x ((Fintype.equivFin _).symm i) ≠
          hiddenPortList y ((Fintype.equivFin _).symm i) :=
        fun hh => hc (by rw [hiddenPortPhaseInput, hiddenPortPhaseInput, hh])
      have hfe : ∀ (z : HiddenPortInput p k),
          (hiddenPortPhaseInput x i ≠ hiddenPortPhaseInput z i) ↔
          (hiddenPortList x ((Fintype.equivFin _).symm i) ≠
            hiddenPortList z ((Fintype.equivFin _).symm i)) := fun z => by
        constructor
        · intro h1 h2
          exact h1 (by rw [hiddenPortPhaseInput, hiddenPortPhaseInput, h2])
        · intro h1 h2
          exact h1 ((Fintype.equivFin _).injective h2)
      have hfe' : ∀ (z : HiddenPortInput p k),
          (hiddenPortPhaseInput y i ≠ hiddenPortPhaseInput z i) ↔
          (hiddenPortList y ((Fintype.equivFin _).symm i) ≠
            hiddenPortList z ((Fintype.equivFin _).symm i)) := fun z => by
        constructor
        · intro h1 h2
          exact h1 (by rw [hiddenPortPhaseInput, hiddenPortPhaseInput, h2])
        · intro h1 h2
          exact h1 ((Fintype.equivFin _).injective h2)
      rw [Finset.filter_congr (fun z _ => hfe z), Finset.filter_congr (fun z _ => hfe' z)]
      exact hidden_port_load_product (mem_hidden_port_neighbors.mp h) _ hc')
    C psi out hrun
  let t : ℝ := ((k - 1 : ℕ) : ℝ)
  have ht : 0 < t := by dsimp [t]; exact_mod_cast Nat.sub_pos_of_lt hk
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have he : Real.sqrt (t^3) = t * Real.sqrt t := by
    rw [pow_succ, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  push_cast at h
  change (p : ℝ) * t^2 ≤ 16 * QueryCount C * Real.sqrt (t^3) at h
  change (p : ℝ) * Real.sqrt t / 16 ≤ _
  rw [he] at h
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).2
  have h4 : t * Real.sqrt t * ((p : ℝ) * Real.sqrt t) ≤
      t * Real.sqrt t * ((QueryCount C : ℝ) * 16) := by
    calc t * Real.sqrt t * ((p : ℝ) * Real.sqrt t)
        = (p : ℝ) * t^2 := by
          rw [pow_two]
          linear_combination (p : ℝ) * t * Real.sq_sqrt ht.le
      _ ≤ 16 * (QueryCount C : ℝ) * (t * Real.sqrt t) := h
      _ = t * Real.sqrt t * ((QueryCount C : ℝ) * 16) := by ring
  exact (mul_le_mul_iff_right₀ (mul_pos ht hs)).mp h4

/-- In the regime with at least half of the vertices in the layers, the list lower bound is
at least `(2 * p + k) * sqrt k / 128`. -/
theorem hidden_port_vertex_factor_le {p k : ℕ} (hk : 1 < k) (hsize : k ≤ 2 * p) :
    ((2 * p + k : ℕ) : ℝ) * Real.sqrt k / 128 ≤
      (p : ℝ) * Real.sqrt (k - 1 : ℕ) / 16 := by
  have hk' : (k : ℝ) ≤ 4 * ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show k ≤ 4 * (k - 1) by omega)
  have hs := Real.sqrt_le_sqrt hk'
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]] at hs
  have hn : ((2 * p + k : ℕ) : ℝ) ≤ 4 * (p : ℝ) := by
    exact_mod_cast (show 2 * p + k ≤ 4 * p by omega)
  linarith [mul_le_mul hn hs (Real.sqrt_nonneg _) (show (0 : ℝ) ≤ 4 * p by positivity)]

end

end Qatlib.Papers.GraphConnect03.RelationBound
