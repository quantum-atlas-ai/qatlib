/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QMatchingFlow05.LayerBfs.SparseGraph
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.WeightedAdvComp.HiddenRowParity
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.AlphabetAdversary
import Qatlib.Foundations.Information.Statistics.BornMetrics.EventProbability

@[expose] public section

/-!
# Quantum queries to padded adjacency lists

Theorem 1 in [AmbainisSpalek2006] asks for every vertex layer. In the list
model of §2 a legal address is a vertex and a slot in its array. The additive
oracle below returns the encoded neighbor or hole in one call.
-/

set_option autoImplicit false
open scoped Classical BigOperators Matrix.Norms.L2Operator
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.AdversaryBounds.AdvWitness
open Qatlib.Concepts.AdversaryBounds.WeightedAdvComp.HiddenRowParity

namespace Qatlib.Papers.QMatchingFlow05.LayerBfs
open SparseGraph

/-- A legal address in the graph's padded arrays. Their lengths are public and
independent of the hidden input. -/
abbrev ListAddress (k L : ℕ) := (u : Vertex k) × Fin (listLength k L u)

/-- A bijective code for a hole or a vertex, using the finite additive alphabet. -/
noncomputable def listValueCode (k : ℕ) : Option (Vertex k) ≃ ZMod (2*k+4) :=
  (Fintype.equivFinOfCardEq (α := Option (Vertex k)) (by simp [card_vertex])).trans
    (ZMod.finEquiv (2*k+4)).toEquiv

/-- The complete finite-alphabet neighbor oracle, using a bijective enumeration
of the legal row and column pairs and of the possible replies. -/
noncomputable def graphSlotValue {k L : ℕ} (X : Input k L)
    (q : Fin (Fintype.card (ListAddress k L))) : ZMod (2*k+4) :=
  let a := (Fintype.equivFin (ListAddress k L)).symm q
  listValueCode k (listCell X a.1 a.2)

/-- A native additive list query has a constant answer or reads one row, with
one exceptional slot of each color. Its filter has small spectral norm. -/
theorem graph_slot_filter_norm {k L : ℕ} (hk : 0 < k) (hL : 0 < L)
    (q : Fin (Fintype.card (ListAddress k L))) :
    ‖alphabetFilter graphSlotValue (layerGamma k L) q‖ ≤ Real.sqrt (2*(L:ℝ)) / L := by
  let a := (Fintype.equivFin (ListAddress k L)).symm q
  rcases list_cell_fixed_or_two_bits a.1 a.2 with ⟨v, hv⟩ | ⟨i, s, hs⟩
  · have zero : alphabetFilter graphSlotValue (layerGamma k L) q = 0 := by
      ext x y
      change (if listValueCode k (listCell x a.1 a.2) ≠ listValueCode k (listCell y a.1 a.2)
        then layerGamma k L x y else 0) = 0
      simp only [hv, ne_self_iff_false, ↓reduceIte]
    rw [zero, norm_zero]
    positivity
  · let ans : Row L → ZMod (2*k+4) := fun b =>
      listValueCode k (decodeBits i (decide (b = (s,false))) (decide (b = (s,true))))
    have he (x : Input k L) : graphSlotValue x q = ans (x i) := by
      change listValueCode k (listCell x a.1 a.2) = _
      rw [hs x]
      rfl
    have hf : alphabetFilter graphSlotValue (layerGamma k L) q =
        answerFilter (layerGamma k L) (fun x => ans (x i)) := by
      ext x y
      simp only [alphabetFilter, answerFilter, he]
    rw [hf]
    have hdef (j : Fin L) (hj : j ∉ ({s} : Finset (Fin L))) (b : Bool) :
        ans (j,b) = listValueCode k none := by
      have hne : j ≠ s := by simpa using hj
      simp [ans, decodeBits, hne]
    have hb := layer_filtered_norm_le hk hL i ans (listValueCode k none) {s} {s}
      (fun j hj => hdef j hj false) (fun j hj => hdef j hj true)
    simpa using hb

/-- A correct report of the shortest layer of every vertex yields the hidden
color parity, by inspecting the layers of just the target vertices. -/
theorem parity_of_correct_layers {k L : ℕ} (X : Input k L) (out : Vertex k → ℕ)
    (hout : ∀ u, ReachIn X (out u) .root u ∧ ∀ d < out u, ¬ ReachIn X d .root u) :
    advParity (fun i => decide (out (.target i) = 2)) = colorParity X := by
  apply congrArg advParity
  funext i
  obtain ⟨hu, hmin⟩ := hout (.target i)
  obtain ⟨ht, hmin'⟩ := target_layer_exact X i
  have eqn : out (.target i) = targetLayer X i :=
    le_antisymm (le_of_not_gt (fun h => hmin _ h ht)) (le_of_not_gt (fun h => hmin' _ h hu))
  rw [eqn]
  cases hb : (X i).2 <;> simp [targetLayer,hb]

/-- Adversary progress for a native additive list-oracle circuit reporting the
full array of shortest layers. It suffices to bound the filter at each legal slot. -/
theorem graph_list_progress_bound {k L : ℕ} (hL : 0 < L)
    {W : Type} [Fintype W] [DecidableEq W]
    (Γ : Matrix (Input k L) (Input k L) ℂ) (hΓ : Γ.IsHermitian)
    (hzero : ∀ x y, colorParity x = colorParity y → Γ x y = 0)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (hε' : ε ≤ 1/2)
    (hfilter : ∀ q, ‖alphabetFilter graphSlotValue Γ q‖ ≤ B)
    (C : Circuit ((Fin (Fintype.card (ListAddress k L)) × ZMod (2*k+4)) × W))
    (ψ : QState ((Fin (Fintype.card (ListAddress k L)) × ZMod (2*k+4)) × W))
    (report : ((Fin (Fintype.card (ListAddress k L)) × ZMod (2*k+4)) × W) → Vertex k → ℕ)
    (hC : IsUnitaryCircuit C) (hψ : Normalized ψ)
    (hsuccess : ∀ x : Input k L, 1-ε ≤ MeasureProb
      (Run (alphabetOracle (W := W) (graphSlotValue x)) C ψ)
      (Finset.univ.filter fun z => ∀ u, report z u = (Nat.find (reachable_from_root x u)))) :
    (1 - 2*Real.sqrt (ε*(1-ε)) - 2*ε) * ‖Γ‖ ≤ 2 * (QueryCount C : ℝ) * B := by
  classical
  have : Nonempty (Input k L) := ⟨fun _ => (⟨0,hL⟩,false)⟩
  let label := fun z => advParity (fun i => decide (report z (.target i) = 2))
  apply multioutput_adversary_actual_circuit_lower_bound (Input k L) W Bool _ _
    graphSlotValue Γ colorParity label C ψ ε B hΓ hzero hC hψ hε hε' hB hfilter
  intro x
  apply (hsuccess x).trans (measureProb_mono _ ?_)
  intro z hz
  have hz' := (Finset.mem_filter.mp hz).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, parity_of_correct_layers x (report z) ?_⟩
  intro u
  rw [hz' u]
  exact ⟨Nat.find_spec (reachable_from_root x u), fun d hd => Nat.find_min _ hd⟩

end Qatlib.Papers.QMatchingFlow05.LayerBfs
