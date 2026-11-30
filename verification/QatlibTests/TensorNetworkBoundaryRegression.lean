/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.TensorNetwork.TensorNetDefs.BoundaryHilbertSpace
import Qatlib.Concepts.TensorNetwork.TensorNetDefs.FixedPointTables
import Qatlib.Concepts.TensorNetwork.TensorNetDefs.LatticeAmplitudes
import Qatlib.Concepts.TensorNetwork.GaugeInvariance
import Mathlib.Tactic.NormNum

/-!
# Tensor-network boundary regression

The tests use a two-leg output with unequal physical dimensions, a dyadic table with a
negative component, a Bell pair on a lattice edge, and open and periodic matrix product
states with different boundary contractions.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.TensorNetworkBoundaryRegression

open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.TensorNetwork.GaugeInvariance
open Qatlib.Concepts.TensorNetwork.TensorNetDefs
open scoped BigOperators Matrix.Norms.L2Operator

/-- A single site with two open ports of dimensions two and three. -/
private def twoLegs (firstDim : ℕ) : TensorNet where
  nv := 1
  nh := 2
  dims h := if h = 0 then firstDim else 3
  site _ := 0
  partner _ := none
  involution _ _ h := by contradiction
  no_self_loop _ _ h := by contradiction
  dims_match _ _ h := by contradiction
  tensor _ _ := 1

/-- The indicated order of the two open legs. -/
private def layout (firstDim : ℕ) (e : Fin 2 ≃ Fin 2) : BoundaryLayout (twoLegs firstDim) 2 where
  legs := e.trans
    ⟨fun h => ⟨h, rfl⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩

/-- Independent layouts reverse physical legs of different dimensions. -/
example (x : (layout 2 (Equiv.refl _)).Config) :
    let L := layout 2 (Equiv.refl _)
    let M := layout 2 (Equiv.swap 0 1)
    orderedBoundaryState M ((L.assignment.trans M.assignment.symm) x) =
      orderedBoundaryState L x :=
  ordered_boundary_state_reindex _ _ x

/-- The constant two-by-three table has Euclidean norm squared six in reverse order. -/
example : ‖orderedBoundaryState (layout 2 (Equiv.swap 0 1))‖ ^ 2 = 6 := by
  classical
  rw [norm_ordered_boundary_state, EuclideanSpace.norm_sq_eq]
  let N := twoLegs 2
  have : IsEmpty (InternalEdge N) := ⟨fun i => by
    obtain ⟨_, _, hk, _⟩ := i
    contradiction⟩
  have : Unique ((i : InternalEdge N) → Fin (N.dims i.val)) :=
    ⟨⟨fun i => isEmptyElim i⟩, fun _ => funext fun i => isEmptyElim i⟩
  have h (x : (o : OpenLeg N) → Fin (N.dims o.val)) : boundaryState N x = 1 := by
    change netContract N x = 1
    rw [netContract, Fintype.sum_unique]
    change (∏ _ : Fin 1, (1 : ℂ)) = 1
    exact Finset.prod_const_one
  let e : OpenLeg N ≃ Fin 2 := (layout 2 (Equiv.refl _)).legs.symm
  have hcard : Fintype.card ((o : OpenLeg N) → Fin (N.dims o.val)) = 6 := by
    rw [Fintype.card_pi]
    rw [← e.symm.prod_comp (fun o => Fintype.card (Fin (N.dims o.val)))]
    simp only [Fintype.card_fin]
    change (∏ i : Fin 2, if i = 0 then 2 else 3) = 6
    norm_num [Fin.prod_univ_two]
  change (∑ x : (o : OpenLeg N) → Fin (N.dims o.val), ‖boundaryState N x‖ ^ 2) = 6
  simp [h, hcard]

/-- A zero-dimensional port makes the output vanish, even with nonzero vertex data. -/
example : boundaryState (twoLegs 0) = 0 :=
  boundary_state_eq_zero_of_zero_open_dim _ ⟨(0 : Fin 2), rfl⟩ rfl

/-- The decoded coordinates of the two's-complement words are minus one half and three halves. -/
private theorem signed_words_decode : fixedPointValue 1 (15 : BitVec 4) = -(1 / 2 : ℚ) ∧
    fixedPointValue 1 (3 : BitVec 4) = (3 / 2 : ℚ) := by
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- Decoding a concrete network entry preserves its signed dyadic coordinates. -/
example (x : (h : {h : Fin 2 // (twoLegs 2).site h = (0 : Fin 1)}) →
    Fin ((twoLegs 2).dims h.val)) :
    let T : FixedPointTables (twoLegs 2) 4 := fun _ _ => (15, 3)
    ((decodeFixedPoint 1 T).tensor (0 : Fin 1) x).re = -(1 / 2 : ℝ) ∧
      ((decodeFixedPoint 1 T).tensor (0 : Fin 1) x).im = (3 / 2 : ℝ) := by
  have h := decode_fixed_point_entry 1
    (fun _ _ => (15, 3) : FixedPointTables (twoLegs 2) 4) (0 : Fin 1) x
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · change (fixedPointValue 1 (15 : BitVec 4) : ℝ) = _
    rw [signed_words_decode.1]
    norm_num
  · change (fixedPointValue 1 (3 : BitVec 4) : ℝ) = _
    rw [signed_words_decode.2]
    norm_num

/-- Six complex entries with four bits per real coordinate require forty-eight bits. -/
example : coefficientBitCount (twoLegs 2) 4 = 48 := by decide +kernel

/-- The two site tensors of a normalized Bell pair, on one horizontal virtual edge. -/
private noncomputable def bellPair : RectangularPEPS 1 2 2 2 :=
  fun _ col physical _ _ right left =>
    if col = 0 then
      if physical = right then Complex.ofReal (1 / Real.sqrt 2) else 0
    else if physical = left then 1 else 0

/-- Both diagonal amplitudes are nonzero and both off-diagonal amplitudes vanish. -/
example (x : Fin 1 → Fin 2 → Fin 2) :
    latticePepsAmplitude bellPair x =
      if x 0 0 = x 0 1 then Complex.ofReal (1 / Real.sqrt 2) else 0 := by
  rw [lattice_peps_one_by_two, Fin.sum_univ_two]
  have hbit : ∀ i : Fin 2, i = 0 ∨ i = 1 := by simp
  rcases hbit (x 0 0) with h₀ | h₀ <;>
    rcases hbit (x 0 1) with h₁ | h₁ <;> simp [bellPair, h₀, h₁]

/-- The padded graph sums three unused binary indices in the one-by-two Bell example. -/
example (x : Fin 1 → Fin 2 → Fin 2) :
    pepsAmplitude bellPair x = 8 * latticePepsAmplitude bellPair x := by
  have h := padded_peps_amplitude_eq (r := 0) (c := 1) bellPair x
  norm_num at h
  exact h

/-- Bond dimension one gives the product of two nonunit site entries. -/
example :
    let T : RectangularPEPS 1 2 2 1 := fun _ col physical _ _ _ _ =>
      if col = physical then 2 else 3
    latticePepsAmplitude T (fun _ _ => 0) = 6 := by
  dsimp only
  rw [lattice_peps_product, Fintype.prod_prod_type, Fin.prod_univ_one, Fin.prod_univ_two]
  norm_num

/-- A one-site identity tensor yields amplitude one with pinned ports and two with a loop. -/
example :
    let A : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ => 1
    mpsAmplitude A (fun _ => 1) = 1 ∧ periodicMpsAmplitude A (fun _ => 1) = 2 := by
  dsimp
  rw [open_mps_one_site, periodic_mps_one_site_trace]
  norm_num [Matrix.trace, Fin.sum_univ_two]

/-- The published periodic graph realizes the self-loop trace at a concrete physical index. -/
example :
    let A : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ => 1
    let x : Fin 1 → Fin 2 := fun _ => 1
    netContract (perNet 1 2 2 A) (perEnc 1 2 2 A x) = 2 := by
  dsimp only
  rw [netContract_perNet_eq, periodic_mps_one_site_trace]
  norm_num [Matrix.trace, Fin.sum_univ_two]

/-- The operator/trace norm bound controls a loop with nonzero contraction. -/
example :
    let I : Matrix (Fin 2) (Fin 2) ℂ := 1
    2 ≤ ‖I‖ * I.traceNorm := by
  let I : Matrix (Fin 2) (Fin 2) ℂ := 1
  have h := norm_periodic_mps_one_site_mul_le (d := 2) (fun _ => I) (fun _ => I)
    ‖I‖ I.traceNorm (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => 1)
  rw [periodic_mps_one_site_trace] at h
  have htrace : ‖Matrix.trace (I * I)‖ = 2 := by
    norm_num [I, Matrix.trace, Fin.sum_univ_two]
  rw [htrace] at h
  exact h

/-- The published capped MPS network evaluates a three-site state with two active bonds. -/
example :
    let x : Fin 3 → Fin 2 := fun i => if i = 1 then 0 else 1
    netContract (mpsNet 3 2 2 shortChainTensors) (mpsEnc 3 2 2 shortChainTensors x) = 2 := by
  dsimp only
  rw [netContract_mpsNet_eq_mpsAmplitude, short_chain_consumer]
  norm_num

#print axioms ordered_boundary_state_reindex
#print axioms norm_boundary_state_sq_le
#print axioms boundary_state_eq_zero_of_zero_bond_dim
#print axioms decode_fixed_point_entry
#print axioms periodic_mps_one_site_trace
#print axioms norm_periodic_mps_one_site_mul_le
#print axioms lattice_peps_one_by_two
#print axioms lattice_peps_product
#print axioms padded_peps_amplitude_eq
#print axioms lattice_peps_eq_graph_contract

end QatlibTests.TensorNetworkBoundaryRegression
