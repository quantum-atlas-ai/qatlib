/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Measurement.ClusterPatterns.WireComposition.CountedClusterCZ
public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.TensorPauliRecords
public import Qatlib.Concepts.Circuit.Measurement.ClusterPatterns.AdaptiveEuler.ClusterSequenceInstrument
public import Qatlib.Concepts.Circuit.Measurement.MbqcFlow.FlowDecision.LocalClusterNetworkCore
public import Qatlib.Concepts.Circuit.Measurement.MbqcFlow.FlowDecision.LocalClusterNetworkTransport
public import Qatlib.Concepts.Circuit.Measurement.MbqcFlow.FlowDecision.LocalClusterNetworkRouting

@[expose] public section

/-!
# Physical branches of local cluster networks

This module relates lifted wire and controlled-Z measurement patterns to their logical gate
matrices in the one-way model [RaussendorfBriegel2001]. `networkPhysicalStepProgram` constructs
the physical step, while `networkActualStepBranch` embeds an arbitrary input operator and traces
out the record register after a fixed leaf.

The basis-column calculations establish exact branch formulas, including zero branches for
invalid wire records and the powers of one half determined by `networkCounts`.

## Main statements

* `networkWireStepBranch_apply`: the logical conjugation formula for a wire branch.
* `networkCzStepBranch_apply`: the logical conjugation formula for a controlled-Z branch.
* `cluster_network_actual_local_step_branches`: well-formedness and branch correctness for every
  legal single step.

## References

* [Raussendorf and Briegel, 2001][RaussendorfBriegel2001]
-/

open Qatlib.Foundations.PureStateMath
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib
open Qatlib
open Qatlib
open Qatlib
open scoped ComplexOrder
open scoped Classical

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Foundations.PureStateMath.BornBridge

open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.ClusterPatterns.WireComposition

namespace Qatlib.Concepts.MbqcFlow.FlowDecision

/-- The smaller of the two wire indices `i` and `j`. -/
def networkCzLo {n : ℕ} (i j : Fin n) : Fin n := ⟨min (i : ℕ) (j : ℕ), by omega⟩

/-- The larger of the two wire indices `i` and `j`. -/
def networkCzHi {n : ℕ} (i j : Fin n) : Fin n := ⟨max (i : ℕ) (j : ℕ), by omega⟩

/-- Distinct wire indices have strictly ordered minimum and maximum. -/
theorem networkCzLo_lt_hi {n : ℕ} (i j : Fin n) (h : (i : ℕ) ≠ (j : ℕ)) :
    (networkCzLo i j : ℕ) < (networkCzHi i j : ℕ) := by
  show min (i : ℕ) (j : ℕ) < max (i : ℕ) (j : ℕ)
  omega

/-- The observed circuit implementing a network gate on an `n + 2` qubit register. Wire gates
use the lifted wire pattern, while controlled-Z gates with distinct endpoints use the lifted
controlled-Z pattern. -/
noncomputable def networkPhysicalStepProgram {n : ℕ} :
    ClusterNetworkGate n → ObservedCircuit (Fin (2 ^ (n + 2)))
  | .inl (i, ζ) => networkStepLift (eWireFin n i) (clusterWireProgram ζ)
  | .inr (i, j) =>
      if h : (i : ℕ) ≠ (j : ℕ) then
        networkStepLift
          (eCzFin n (networkCzLo i j) (networkCzHi i j) (networkCzLo_lt_hi i j h))
          clusterCZProgram
      else .halt true

/-- A network history is valid when the second outcome bit is false at every wire step;
controlled-Z steps impose no outcome restriction. -/
def networkBranchValid {n : ℕ} (gs : List (ClusterNetworkGate n))
    (hist : Fin gs.length → Bool × Bool) : Prop :=
  ∀ k : Fin gs.length, match gs.get k with
    | .inl _ => (hist k).2 = false
    | .inr _ => True

/-- The operator of the wire-pattern leaf with outcome `a`, lifted to the network register at
wire `i`. -/
noncomputable def networkWireStepLeaf (n : ℕ) (i : Fin n) (ζ : ℂ) (a : Bool) :
    Operator (2 ^ (n + 2)) :=
  (networkStepLiftLeaf (eWireFin n i)
    (observedLeaf 1 (clusterWireProgram ζ) (clusterWireLeaf ζ a))).operator

/-- The operator of the controlled-Z leaf with outcomes `a` and `d`, lifted to the network
register at the ordered wires `lo` and `hi`. -/
noncomputable def networkCzStepLeaf (n : ℕ) (lo hi : Fin n) (h1 : (lo : ℕ) < (hi : ℕ))
    (a d : Bool) : Operator (2 ^ (n + 2)) :=
  (networkStepLiftLeaf (eCzFin n lo hi h1)
    (observedLeaf 1 clusterCZProgram (clusterCZLeaf a d))).operator

/-- The network step map for a fixed outcome, obtained by embedding the input, applying the
physical leaf, relabeling the output, and tracing out its record register. Invalid wire
outcomes and controlled-Z steps with coincident endpoints give zero. -/
noncomputable def networkActualStepCore {n : ℕ} :
    ClusterNetworkGate n → Bool × Bool → Operator (2 ^ n) → Operator (2 ^ n)
  | .inl (i, ζ), o, ρ =>
      if o.2 then 0 else
      Matrix.traceLeft (relabelGate (eWireOutFin n i).symm
        (networkWireStepLeaf n i ζ o.1 * (networkFrame n * ρ * (networkFrame n).conjTranspose)
          * (networkWireStepLeaf n i ζ o.1).conjTranspose))
  | .inr (i, j), o, ρ =>
      if h : (i : ℕ) ≠ (j : ℕ) then
        Matrix.traceLeft (relabelGate (eCzOutFin n (networkCzLo i j) (networkCzHi i j)
            (networkCzLo_lt_hi i j h)).symm
          (networkCzStepLeaf n (networkCzLo i j) (networkCzHi i j) (networkCzLo_lt_hi i j h)
              o.1 o.2
            * (networkFrame n * ρ * (networkFrame n).conjTranspose)
            * (networkCzStepLeaf n (networkCzLo i j) (networkCzHi i j)
                (networkCzLo_lt_hi i j h) o.1 o.2).conjTranspose))
      else 0

/-- The complex-linear map associated with `networkActualStepCore` for a fixed gate and outcome. -/
noncomputable def networkActualStepBranch {n : ℕ} (g : ClusterNetworkGate n) (o : Bool × Bool) :
    Operator (2 ^ n) →ₗ[ℂ] Operator (2 ^ n) where
  toFun := networkActualStepCore g o
  map_add' := by
    intro ρ σ
    cases g with
    | inl p =>
      obtain ⟨i, ζ⟩ := p
      by_cases ho : o.2
      · simp [networkActualStepCore, ho]
      · simp only [networkActualStepCore, ite_eq_right ho, Matrix.mul_add, Matrix.add_mul,
          relabelGate_add', traceLeft_add]
    | inr p =>
      obtain ⟨i, j⟩ := p
      by_cases hv : (i : ℕ) ≠ (j : ℕ)
      · simp only [networkActualStepCore, dite_eq_left hv, Matrix.mul_add, Matrix.add_mul,
          relabelGate_add', traceLeft_add]
      · simp [networkActualStepCore, hv]
  map_smul' := by
    intro r ρ
    cases g with
    | inl p =>
      obtain ⟨i, ζ⟩ := p
      by_cases ho : o.2
      · simp [networkActualStepCore, ho]
      · simp only [networkActualStepCore, ite_eq_right ho, Matrix.mul_smul, Matrix.smul_mul,
          relabelGate_smul', traceLeft_smul, RingHom.id_apply]
    | inr p =>
      obtain ⟨i, j⟩ := p
      by_cases hv : (i : ℕ) ≠ (j : ℕ)
      · simp only [networkActualStepCore, dite_eq_left hv, Matrix.mul_smul, Matrix.smul_mul,
          relabelGate_smul', traceLeft_smul, RingHom.id_apply]
      · simp [networkActualStepCore, hv]

/-- The logical matrix of a singleton gate list is the matrix of that gate. -/
theorem networkLogicalMatrix_cons {n : ℕ} (g : ClusterNetworkGate n) :
    networkLogicalMatrix [g] = networkGateMatrix g := by
  simp [networkLogicalMatrix]

/-- Relabeling a computational basis ket sends its index along the equivalence. -/
theorem networkRelabelState_ket {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (e : I ≃ J) (i : I) : relabelState e (Ket i) = Ket (e i) := by
  funext x
  show (Ket i) (e.symm x) = Ket (e i) x
  simp only [Qatlib.Foundations.PureStateMath.Ket]
  by_cases h : e.symm x = i
  · rw [ite_eq_left h, ite_eq_left ((Equiv.symm_apply_eq e).mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((Equiv.symm_apply_eq e).mpr h'))]

/-- Successive gate relabelings agree with relabeling along the composite equivalence. -/
theorem networkRelabelGate_trans {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] [Fintype K] [DecidableEq K] (e : I ≃ J) (f : J ≃ K)
    (U : Matrix I I ℂ) :
    relabelGate f (relabelGate e U) = relabelGate (e.trans f) U := by
  ext i k
  simp only [relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply]

/-- Relabeling a gate along an inverse equivalence and then the original equivalence recovers
the gate. -/
theorem networkRelabelGate_symm {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (e : I ≃ J) (U : Matrix J J ℂ) :
    relabelGate e (relabelGate e.symm U) = U := by
  have h := relabelGate_relabelGate e.symm U
  rw [Equiv.symm_symm] at h
  exact h

/-- Converting a wire output layout to the wire input layout exchanges the second local bit with
the selected register bit. -/
theorem networkWireRouteFromF_outToF (n : ℕ) (i : Fin n) (p : (Bool × Bool) × Reg n) :
    networkWireRouteFromF n i (networkWireOutToF n i p)
      = ((p.1.1, p.2 i), fun k => if k = i then p.1.2 else p.2 k) := by
  have hss : eRegSplit n (networkWireOutToF n i p)
      = ((fun k : Fin n => if k = i then p.1.1 else p.2 k), ![p.2 i, p.1.2]) :=
    (eRegSplit n).apply_symm_apply _
  unfold networkWireRouteFromF
  rw [hss]
  have h1 : (if (i : Fin n) = i then p.1.1 else p.2 i) = p.1.1 := by
    rw [ite_eq_left rfl]
  have h2 : (![p.2 i, p.1.2] : Fin 2 → Bool) 0 = p.2 i := rfl
  have h3 : ∀ k : Fin n, (if k = i then (![p.2 i, p.1.2] : Fin 2 → Bool) 1
      else (if k = i then p.1.1 else p.2 k)) = if k = i then p.1.2 else p.2 k := by
    intro k
    by_cases hk : k = i
    · rw [ite_eq_left hk, ite_eq_left hk]
      rfl
    · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk]
  exact Prod.ext (Prod.ext h1 h2) (funext fun k => h3 k)

/-- The inverse wire route separates the selected input bit and a zero ancillary bit from the
remaining embedded register. -/
theorem networkWireRoute_symm_frameVec (n : ℕ) (i : Fin n) (w : Reg n) :
    (networkWireRoute n i).symm (networkFrameVec n w)
      = ((w i, false), fun k => if k = i then false else w k) := by
  show networkWireRouteFromF n i (networkFrameVec n w) = _
  have hss : eRegSplit n (networkFrameVec n w) = (w, fun _ => false) :=
    (eRegSplit n).apply_symm_apply _
  unfold networkWireRouteFromF
  rw [hss]

/-- The four-dimensional operator of a wire-pattern leaf with phase `ζ` and outcome `a`. -/
noncomputable def networkWireSmallLeafOp (ζ : ℂ) (a : Bool) : Operator 4 :=
  (observedLeaf 1 (clusterWireProgram ζ) (clusterWireLeaf ζ a)).operator

/-- On a basis input with a zero ancillary bit, the relabeled wire leaf is supported on outcome
`a` and applies `clusterJ ζ` with amplitude `1 / √2`. -/
theorem networkWireSmallLeaf_column (ζ : ℂ) (a bb : Bool) :
    (relabelGate teleportOutcomeEquiv.symm (networkWireSmallLeafOp ζ a)) *ᵥ (Ket (bb, false))
      = (fun q : Bool × Bool =>
          if q.1 = a then ((Real.sqrt 2 : ℂ)⁻¹) * clusterJ ζ (boolEquivFin2 q.2)
            (boolEquivFin2 bb) else 0) := by
  have hm : boolEquivFin2.symm (boolEquivFin2 bb) = bb := Equiv.symm_apply_apply _ _
  have hkey := clusterWireLeafColumn ζ a (boolEquivFin2 bb)
  rw [hm, networkRelabelState_ket] at hkey
  unfold networkWireSmallLeafOp
  show ApplyGate (relabelGate teleportOutcomeEquiv.symm
      ((observedLeaf 1 (clusterWireProgram ζ) (clusterWireLeaf ζ a)).operator))
      (Ket (bb, false)) = _
  rw [applyGate_relabelGate',
    show teleportOutcomeEquiv.symm.symm = teleportOutcomeEquiv from Equiv.symm_symm _,
    networkRelabelState_ket, hkey, relabelState_relabelState]

/-- Applying the relabeled wire leaf to a basis input with a zero ancillary bit yields the
outcome-supported `clusterJ ζ` column scaled by `1 / √2`. -/
theorem networkWireSmallLeaf_apply (ζ : ℂ) (a bb : Bool) :
    ApplyGate (relabelGate teleportOutcomeEquiv.symm (networkWireSmallLeafOp ζ a))
        (Ket (bb, false))
      = (fun q : Bool × Bool =>
          if q.1 = a then ((Real.sqrt 2 : ℂ)⁻¹) * clusterJ ζ (boolEquivFin2 q.2)
            (boolEquivFin2 bb) else 0) :=
  networkWireSmallLeaf_column ζ a bb

/-- A matrix entry of the register-indexed wire gate is the selected `clusterJ ζ` entry times
equality indicators on every other wire. -/
theorem networkWireGateB_apply (n : ℕ) (i : Fin n) (ζ : ℂ) (w v : Reg n) :
    networkWireGateB i ζ w v
      = clusterJ ζ (boolEquivFin2 (w i)) (boolEquivFin2 (v i))
        * ∏ j ∈ Finset.univ.erase i, (if w j = v j then (1 : ℂ) else 0) := by
  have hne : ∀ j ∈ Finset.univ.erase i,
      (if j = i then clusterJ ζ else (1 : Operator 2)) (boolEquivFin2 (w j))
          (boolEquivFin2 (v j))
        = if w j = v j then (1 : ℂ) else 0 := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [ite_eq_right hji, Matrix.one_apply]
    by_cases hw : w j = v j
    · rw [ite_eq_left (congrArg boolEquivFin2 hw), ite_eq_left hw]
    · rw [ite_eq_right (fun h => hw (boolEquivFin2.injective h)), ite_eq_right hw]
  have h1 : (if (i : Fin n) = i then clusterJ ζ else (1 : Operator 2))
        (boolEquivFin2 (w i)) (boolEquivFin2 (v i))
      = clusterJ ζ (boolEquivFin2 (w i)) (boolEquivFin2 (v i)) := by
    rw [ite_eq_left rfl]
  show (∏ j : Fin n, (if j = i then clusterJ ζ else (1 : Operator 2)) (boolEquivFin2 (w j))
        (boolEquivFin2 (v j))) = _
  exact ((Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
      (fun j => (if j = i then clusterJ ζ else (1 : Operator 2)) (boolEquivFin2 (w j))
        (boolEquivFin2 (v j))) (Finset.mem_univ i)).symm).trans
    (congrArg₂ (· * ·) h1 (Finset.prod_congr rfl fun j hj => hne j hj))

/-- The product of equality indicators away from `i` is the indicator that the registers agree
after setting their `i`th bits to false. -/
theorem networkIndicator_prod_erase (n : ℕ) (i : Fin n) (w v : Reg n) :
    ∏ j ∈ Finset.univ.erase i, (if w j = v j then (1 : ℂ) else 0)
      = if (fun k => if k = i then false else w k)
            = (fun k => if k = i then false else v k) then (1 : ℂ) else 0 := by
  by_cases hall : ∀ j ∈ Finset.univ.erase i, w j = v j
  · have hf : (fun k => if k = i then false else w k)
        = (fun k => if k = i then false else v k) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp
      · rw [ite_eq_right hk, ite_eq_right hk]
        exact hall k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
    rw [ite_eq_left hf]
    exact Finset.prod_eq_one fun j hj => ite_eq_left (hall j hj)
  · have hdif : ¬((fun k => if k = i then false else w k)
        = (fun k => if k = i then false else v k)) := by
      intro hfun
      apply hall
      intro j hj
      have hd := congrFun hfun j
      rw [ite_eq_right (Finset.mem_erase.mp hj).1, ite_eq_right (Finset.mem_erase.mp hj).1] at hd
      exact hd
    obtain ⟨j, hjmem, hjne⟩ : ∃ j ∈ Finset.univ.erase i, w j ≠ v j := by
      by_contra hcon
      exact hall (fun j hj => by
        by_contra hjw
        exact hcon ⟨j, hj, hjw⟩)
    rw [ite_eq_right hdif, Finset.prod_eq_zero hjmem (ite_eq_right hjne)]

/-- A basis column of the register-indexed wire gate applies `clusterJ ζ` on wire `i` and
vanishes unless all other bits agree. -/
theorem networkWireGateB_mulVec_ket (n : ℕ) (i : Fin n) (ζ : ℂ) (w v : Reg n) :
    (networkWireGateB i ζ *ᵥ Ket v) w
      = clusterJ ζ (boolEquivFin2 (w i)) (boolEquivFin2 (v i))
        * (if (fun k => if k = i then false else w k)
            = (fun k => if k = i then false else v k) then (1 : ℂ) else 0) := by
  simp only [Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]
  rw [Fintype.sum_eq_single v (fun u hu => by rw [ite_eq_right hu, mul_zero]),
    ite_eq_left rfl, mul_one, networkWireGateB_apply, networkIndicator_prod_erase]

/-- The lifted wire leaf sends an embedded basis input to the routed tensor product of its
outcome-supported local column and the unchanged remaining register. -/
theorem networkWireStepLeaf_column (n : ℕ) (i : Fin n) (ζ : ℂ) (a : Bool) (x : Fin (2 ^ n)) :
    (networkWireStepLeaf n i ζ a) *ᵥ (fun r => networkFrame n r x)
      = relabelState (bitVecEquiv (n + 2)) (relabelState (networkWireRoute n i)
          (TensorState
            (fun q : Bool × Bool =>
              if q.1 = a then ((Real.sqrt 2 : ℂ)⁻¹) * clusterJ ζ (boolEquivFin2 q.2)
                (boolEquivFin2 (((bitVecEquiv n).symm x) i)) else 0)
            (Ket (fun k : Fin n => if k = i then false else ((bitVecEquiv n).symm x) k)))) := by
  have hL : networkWireStepLeaf n i ζ a
      = relabelGate (bitVecEquiv (n + 2)) (relabelGate (networkWireRoute n i)
          (TensorGate (relabelGate teleportOutcomeEquiv.symm (networkWireSmallLeafOp ζ a))
            (1 : Matrix (Reg n) (Reg n) ℂ))) := by
    simp only [networkWireStepLeaf, networkStepLiftLeaf, networkStepLiftGate, eWireFin,
      networkWireSmallLeafOp]
    rw [← networkRelabelGate_trans, ← networkRelabelGate_trans,
      relabelGate_prodCongr_tensorGate_one]
  show ApplyGate (networkWireStepLeaf n i ζ a) (fun r => networkFrame n r x) = _
  rw [hL, networkFrame_column, applyGate_relabelGate, applyGate_relabelGate',
    networkRelabelState_ket, networkWireRoute_symm_frameVec, ← tensorState_ket_ket,
    applyGate_tensorGate, applyGate_one, networkWireSmallLeaf_apply]

/-- In the wire output layout, a lifted wire leaf has record `(a, false)` and logical output
given by the wire gate, scaled by `1 / √2`. -/
theorem networkWireStepLeaf_firstFactor (n : ℕ) (i : Fin n) (ζ : ℂ) (a : Bool)
    (x : Fin (2 ^ n)) :
    relabelState (eWireOutFin n i).symm
        ((networkWireStepLeaf n i ζ a) *ᵥ (fun r => networkFrame n r x))
      = (fun q : Fin 4 × Fin (2 ^ n) =>
          if q.1 = teleportOutcomeEquiv (a, false)
          then ((Real.sqrt 2 : ℂ)⁻¹)
            * (relabelState (bitVecEquiv n) ((networkWireGateB i ζ)
                *ᵥ (Ket ((bitVecEquiv n).symm x)))) q.2
          else 0) := by
  rw [networkWireStepLeaf_column, relabelState_trans]
  funext q
  have hrr : ∀ v : Reg (n + 2),
      (networkWireRoute n i).symm v = networkWireRouteFromF n i v := fun _ => rfl
  have heq : ((bitVecEquiv (n + 2)).trans (eWireOutFin n i).symm).symm q
      = networkWireOutToF n i (teleportOutcomeEquiv.symm q.1, (bitVecEquiv n).symm q.2) := by
    have h1 : ((bitVecEquiv (n + 2)).trans (eWireOutFin n i).symm).symm q
        = (bitVecEquiv (n + 2)).symm (eWireOutFin n i q) := rfl
    have h2 : eWireOutFin n i q
        = (bitVecEquiv (n + 2)) (networkWireOutToF n i
            (teleportOutcomeEquiv.symm q.1, (bitVecEquiv n).symm q.2)) := rfl
    rw [h1, h2, Equiv.symm_apply_apply]
  show TensorState
      (fun q : Bool × Bool =>
          if q.1 = a then ((Real.sqrt 2 : ℂ)⁻¹) * clusterJ ζ (boolEquivFin2 q.2)
            (boolEquivFin2 (((bitVecEquiv n).symm x) i)) else 0)
      (Ket (fun k : Fin n => if k = i then false else ((bitVecEquiv n).symm x) k))
      ((networkWireRoute n i).symm
        (((bitVecEquiv (n + 2)).trans (eWireOutFin n i).symm).symm q))
      = _
  rw [heq, hrr, networkWireRouteFromF_outToF]
  show (if (teleportOutcomeEquiv.symm q.1).1 = a
        then ((Real.sqrt 2 : ℂ)⁻¹) * clusterJ ζ
            (boolEquivFin2 (((bitVecEquiv n).symm q.2) i))
            (boolEquivFin2 (((bitVecEquiv n).symm x) i))
        else 0)
      * (if (fun k : Fin n => if k = i then (teleportOutcomeEquiv.symm q.1).2
              else ((bitVecEquiv n).symm q.2) k)
            = (fun k : Fin n => if k = i then false else ((bitVecEquiv n).symm x) k)
          then (1 : ℂ) else 0)
      = (if q.1 = teleportOutcomeEquiv (a, false)
          then ((Real.sqrt 2 : ℂ)⁻¹)
              * ((networkWireGateB i ζ *ᵥ Ket ((bitVecEquiv n).symm x))
                  ((bitVecEquiv n).symm q.2))
          else 0)
  by_cases hq : q.1 = teleportOutcomeEquiv (a, false)
  · rw [ite_eq_left hq]
    have hsym : teleportOutcomeEquiv.symm q.1 = (a, false) := by
      rw [hq, Equiv.symm_apply_apply]
    rw [hsym, networkWireGateB_mulVec_ket, ite_eq_left rfl]
    exact mul_assoc _ _ _
  · rw [ite_eq_right hq]
    by_cases h1 : (teleportOutcomeEquiv.symm q.1).1 = a
    · have h2 : (fun k : Fin n => if k = i then (teleportOutcomeEquiv.symm q.1).2
              else ((bitVecEquiv n).symm q.2) k)
            ≠ (fun k : Fin n => if k = i then false else ((bitVecEquiv n).symm x) k) := by
        intro hf
        have hi := congrFun hf i
        simp only [] at hi
        simp only [ite_true] at hi
        exact hq ((Equiv.symm_apply_eq teleportOutcomeEquiv).mp (Prod.ext h1 hi))
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- The outer product of two relabeled states equals the relabeling of their outer product. -/
theorem relabelGate_matOuter_back {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (e : I ≃ J) (u w : QState I) :
    matOuter (relabelState e u) (relabelState e w) = relabelGate e (matOuter u w) := by
  rw [← relabelGate_matOuter e u w]
  exact (relabelGate_relabelGate e.symm
    (matOuter (relabelState e u) (relabelState e w))).symm

/-- A valid wire-step branch acts on each matrix unit as one half of conjugation by the logical
wire gate. -/
theorem networkWireStepBranch_matUnit (n : ℕ) (i : Fin n) (ζ : ℂ) (a : Bool)
    (x y : Fin (2 ^ n)) :
    networkActualStepCore (.inl (i, ζ)) (a, false) (networkMatUnit x y)
      = ((2 : ℂ)⁻¹) • (networkWireGate i ζ * networkMatUnit x y
          * (networkWireGate i ζ).conjTranspose) := by
  have hreal : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    have h := Complex.conj_ofReal ((Real.sqrt 2 : ℝ)⁻¹)
    rw [Complex.ofReal_inv] at h
    exact h
  have hsmulpw : ∀ (V : QState (Fin (2 ^ n))) (q : Fin 4 × Fin (2 ^ n)),
      (if q.1 = teleportOutcomeEquiv (a, false)
        then ((Real.sqrt 2 : ℂ)⁻¹) * V q.2 else 0)
        = ((Real.sqrt 2 : ℂ)⁻¹)
          • (if q.1 = teleportOutcomeEquiv (a, false) then V q.2 else 0) := by
    intro V q
    by_cases hq : q.1 = teleportOutcomeEquiv (a, false)
    · rw [ite_eq_left hq, ite_eq_left hq, smul_eq_mul]
    · rw [ite_eq_right hq, ite_eq_right hq, smul_eq_mul, mul_zero]
  have hsmul : ∀ V : QState (Fin (2 ^ n)),
      (fun q : Fin 4 × Fin (2 ^ n) =>
          if q.1 = teleportOutcomeEquiv (a, false)
          then ((Real.sqrt 2 : ℂ)⁻¹) * V q.2 else 0)
        = ((Real.sqrt 2 : ℂ)⁻¹) • (fun q : Fin 4 × Fin (2 ^ n) =>
          if q.1 = teleportOutcomeEquiv (a, false) then V q.2 else 0) := by
    intro V
    funext q
    exact hsmulpw V q
  have htlsmul : ∀ (c : ℂ) (M : Matrix (Fin 4 × Fin (2 ^ n)) (Fin 4 × Fin (2 ^ n)) ℂ),
      Matrix.traceLeft (c • M) = c • Matrix.traceLeft M := by
    intro c M
    ext u u'
    simp only [Matrix.traceLeft, Matrix.of_apply, Matrix.smul_apply, Finset.mul_sum,
      smul_eq_mul]
  have hAx : ∀ v : Fin (2 ^ n),
      ApplyGate (networkWireStepLeaf n i ζ a) (fun r => networkFrame n r v)
        = (networkWireStepLeaf n i ζ a) *ᵥ (fun r => networkFrame n r v) := fun _ => rfl
  have hB : ∀ v : Fin (2 ^ n), (networkWireGateB i ζ *ᵥ Ket ((bitVecEquiv n).symm v))
      = relabelState (bitVecEquiv n).symm (networkWireGate i ζ *ᵥ Ket v) := by
    intro v
    have hBB : networkWireGateB i ζ
        = relabelGate (bitVecEquiv n).symm (networkWireGate i ζ) := networkWireGateB_eq i ζ
    have hket : Ket ((bitVecEquiv n).symm v)
        = relabelState (bitVecEquiv n).symm (Ket v) := (networkRelabelState_ket _ _).symm
    rw [hBB, hket]
    show ApplyGate (relabelGate (bitVecEquiv n).symm (networkWireGate i ζ))
        (relabelState (bitVecEquiv n).symm (Ket v))
      = relabelState (bitVecEquiv n).symm (networkWireGate i ζ *ᵥ Ket v)
    rw [applyGate_relabelGate]
    rfl
  simp only [networkActualStepCore]
  rw [ite_eq_right (by simp)]
  rw [networkFrame_matUnit, matOuter_sandwich, relabelGate_matOuter_fwd,
    hAx x, hAx y,
    networkWireStepLeaf_firstFactor, networkWireStepLeaf_firstFactor,
    hsmul _, hsmul _, matOuter_smul_smul, hreal, sqrt2_inv_sq, one_div, htlsmul,
    traceLeft_matOuter_supported, relabelGate_matOuter_back, hB x, hB y,
    relabelGate_matOuter_back, networkRelabelGate_symm,
    networkMatUnit_eq_matOuter_ket x y,
    show (networkWireGate i ζ *ᵥ Ket x) = ApplyGate (networkWireGate i ζ) (Ket x) from rfl,
    show (networkWireGate i ζ *ᵥ Ket y) = ApplyGate (networkWireGate i ζ) (Ket y) from rfl,
    ← matOuter_sandwich]

/-- A wire-step branch with outcome `(a, false)` satisfies the singleton network branch formula
with the count-dependent power of one half. -/
theorem networkWireStepBranch_apply (n : ℕ) (i : Fin n) (ζ : ℂ) (a : Bool)
    (ρ : Operator (2 ^ n)) :
    networkActualStepBranch (.inl (i, ζ)) (a, false) ρ
      = (if networkBranchValid [.inl (i, ζ)] (fun _ => (a, false))
        then ((2 : ℂ)⁻¹) ^ ((networkCounts [.inl (i, ζ)]).1 + 2 * (networkCounts [.inl (i, ζ)]).2)
            • conjBranch (networkLogicalMatrix [.inl (i, ζ)]) ρ else 0) := by
  have hvalid : networkBranchValid [.inl (i, ζ)] (fun _ => (a, false)) := by
    intro k
    fin_cases k
    rfl
  have hcount : (networkCounts [.inl (i, ζ)]).1 + 2 * (networkCounts [.inl (i, ζ)]).2 = 1 := by
    simp [networkCounts]
  rw [ite_eq_left hvalid, hcount, pow_one]
  have hsmul : ∀ p : Fin (2 ^ n) × Fin (2 ^ n),
      networkActualStepBranch (.inl (i, ζ)) (a, false) (ρ p.1 p.2 • networkMatUnit p.1 p.2)
        = (((2 : ℂ)⁻¹) * ρ p.1 p.2)
          • (networkWireGate i ζ * networkMatUnit p.1 p.2
              * (networkWireGate i ζ).conjTranspose) := by
    intro p
    have h1 : networkActualStepBranch (.inl (i, ζ)) (a, false)
        (ρ p.1 p.2 • networkMatUnit p.1 p.2)
        = ρ p.1 p.2 • networkActualStepCore (.inl (i, ζ)) (a, false)
            (networkMatUnit p.1 p.2) :=
      map_smul _ _ _
    rw [h1, networkWireStepBranch_matUnit, smul_smul,
      mul_comm (ρ p.1 p.2) ((2 : ℂ)⁻¹)]
  have hsumdistr : networkActualStepBranch (.inl (i, ζ)) (a, false)
      (∑ p : Fin (2 ^ n) × Fin (2 ^ n), ρ p.1 p.2 • networkMatUnit p.1 p.2)
      = ∑ p : Fin (2 ^ n) × Fin (2 ^ n), (((2 : ℂ)⁻¹) * ρ p.1 p.2)
          • (networkWireGate i ζ * networkMatUnit p.1 p.2
              * (networkWireGate i ζ).conjTranspose) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => hsmul p
  rw [networkMatUnit_decomp ρ, hsumdistr,
    map_sum (conjBranch (networkLogicalMatrix [.inl (i, ζ)]))
      (fun p : Fin (2 ^ n) × Fin (2 ^ n) => ρ p.1 p.2 • networkMatUnit p.1 p.2) Finset.univ,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [conjBranch_apply, networkLogicalMatrix_cons]
  simp only [networkGateMatrix, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

/-- Converting a controlled-Z output layout to its input layout separates the outcome pair, the
selected logical bits, and the complementary register. -/
theorem networkCzRouteFromF_outToF (n : ℕ) (lo hi : Fin n) (h1 : (lo : ℕ) < (hi : ℕ))
    (p : (Bool × Bool) × Reg n) :
    networkCzRouteFromF n lo hi h1 (networkCzOutToF n lo hi p)
      = (((p.1.1, p.1.2), (p.2 lo, p.2 hi)),
          fun k : Fin (n - 2) =>
            p.2 ⟨networkCzSpec (lo : ℕ) (hi : ℕ) (k : ℕ),
              networkCzSpec_lt n (lo : ℕ) (hi : ℕ) (k : ℕ) h1 hi.isLt k.isLt⟩) := by
  have hss : eRegSplit n (networkCzOutToF n lo hi p)
      = ((fun m : Fin n => if m = lo then p.1.1 else if m = hi then p.1.2 else p.2 m),
          ![p.2 lo, p.2 hi]) :=
    (eRegSplit n).apply_symm_apply _
  have hnehl : ¬((hi : Fin n) = lo) := by
    intro hc
    have hv : (hi : ℕ) = (lo : ℕ) := congrArg Fin.val hc
    omega
  unfold networkCzRouteFromF
  rw [hss]
  have hA : (if (lo : Fin n) = lo then p.1.1
      else if (lo : Fin n) = hi then p.1.2 else p.2 lo) = p.1.1 := by
    rw [ite_eq_left rfl]
  have hB : (if (hi : Fin n) = lo then p.1.1
      else if (hi : Fin n) = hi then p.1.2 else p.2 hi) = p.1.2 := by
    rw [ite_eq_right hnehl, ite_eq_left rfl]
  have hS : ∀ k : Fin (n - 2),
      (if (⟨networkCzSpec (lo : ℕ) (hi : ℕ) (k : ℕ),
            networkCzSpec_lt n (lo : ℕ) (hi : ℕ) (k : ℕ) h1 hi.isLt k.isLt⟩ : Fin n) = lo
        then p.1.1
        else if (⟨networkCzSpec (lo : ℕ) (hi : ℕ) (k : ℕ),
              networkCzSpec_lt n (lo : ℕ) (hi : ℕ) (k : ℕ) h1 hi.isLt k.isLt⟩ : Fin n) = hi
          then p.1.2
          else p.2 ⟨networkCzSpec (lo : ℕ) (hi : ℕ) (k : ℕ),
            networkCzSpec_lt n (lo : ℕ) (hi : ℕ) (k : ℕ) h1 hi.isLt k.isLt⟩)
      = p.2 ⟨networkCzSpec (lo : ℕ) (hi : ℕ) (k : ℕ),
          networkCzSpec_lt n (lo : ℕ) (hi : ℕ) (k : ℕ) h1 hi.isLt k.isLt⟩ := by
    intro k
    have hne := networkCzSpec_ne (lo : ℕ) (hi : ℕ) (k : ℕ) h1
    rw [ite_eq_right (fun hc => hne.1 (congrArg Fin.val hc)),
      ite_eq_right (fun hc => hne.2 (congrArg Fin.val hc))]
  exact Prod.ext (Prod.ext (Prod.ext hA hB) (Prod.ext rfl rfl)) (funext fun k => hS k)

/-- The inverse controlled-Z route extracts the two selected input bits, two zero ancillary
bits, and the complementary register from an embedded basis input. -/
theorem networkCzRoute_symm_frameVec (n : ℕ) (lo hi : Fin n) (h1 : (lo : ℕ) < (hi : ℕ))
    (w : Reg n) :
    (networkCzRoute n lo hi h1).symm (networkFrameVec n w)
      = (((w lo, w hi), (false, false)),
          fun k : Fin (n - 2) =>
            w ⟨networkCzSpec (lo : ℕ) (hi : ℕ) (k : ℕ),
              networkCzSpec_lt n (lo : ℕ) (hi : ℕ) (k : ℕ) h1 hi.isLt k.isLt⟩) := by
  show networkCzRouteFromF n lo hi h1 (networkFrameVec n w) = _
  have hss : eRegSplit n (networkFrameVec n w) = (w, fun _ => false) :=
    (eRegSplit n).apply_symm_apply _
  unfold networkCzRouteFromF
  rw [hss]

/-- The sixteen-dimensional operator of a controlled-Z pattern leaf with outcomes `a` and `d`. -/
noncomputable def networkCzSmallLeafOp (a d : Bool) : Operator 16 :=
  (observedLeaf 1 clusterCZProgram (clusterCZLeaf a d)).operator

/-- On basis inputs with zero ancillary bits, the relabeled controlled-Z leaf has outcome `(a,
d)` and applies `clusterCZ` with amplitude `(-1)^(a d) / 2`. -/
theorem networkCzSmallLeaf_column (a d xx yy : Bool) :
    (relabelGate clusterCZRegisterEquiv.symm (networkCzSmallLeafOp a d)) *ᵥ
        (Ket ((xx, yy), (false, false)))
      = (fun q : (Bool × Bool) × (Bool × Bool) =>
          if q.1 = (a, d) then ((if a && d then (-1 : ℂ) else 1) / 2)
            * clusterCZ (teleportOutcomeEquiv q.2) (teleportOutcomeEquiv (xx, yy)) else 0) := by
  have hkey := clusterCZLeafColumn a d xx yy
  rw [networkRelabelState_ket] at hkey
  unfold networkCzSmallLeafOp
  show ApplyGate (relabelGate clusterCZRegisterEquiv.symm
      ((observedLeaf 1 clusterCZProgram (clusterCZLeaf a d)).operator))
      (Ket ((xx, yy), (false, false))) = _
  rw [applyGate_relabelGate',
    show clusterCZRegisterEquiv.symm.symm = clusterCZRegisterEquiv from Equiv.symm_symm _,
    networkRelabelState_ket, hkey, relabelState_relabelState]

/-- Applying the relabeled controlled-Z leaf to a basis input with zero ancillary bits yields
the outcome-supported controlled-Z column with its signed factor of one half. -/
theorem networkCzSmallLeaf_apply (a d xx yy : Bool) :
    ApplyGate (relabelGate clusterCZRegisterEquiv.symm (networkCzSmallLeafOp a d))
        (Ket ((xx, yy), (false, false)))
      = (fun q : (Bool × Bool) × (Bool × Bool) =>
          if q.1 = (a, d) then ((if a && d then (-1 : ℂ) else 1) / 2)
            * clusterCZ (teleportOutcomeEquiv q.2) (teleportOutcomeEquiv (xx, yy)) else 0) :=
  networkCzSmallLeaf_column a d xx yy

/-- The register-indexed controlled-Z gate multiplies a basis ket by minus one precisely when
both selected bits are true. -/
theorem networkCzGateB_mulVec_ket (n : ℕ) (lo hi : Fin n) (w v : Reg n) :
    (networkCzGateB lo hi *ᵥ Ket v) w
      = (if w = v then (if w lo && w hi then (-1 : ℂ) else 1) else 0) := by
  simp only [networkCzGateB, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Qatlib.Foundations.PureStateMath.Ket]
  rw [Fintype.sum_eq_single w (fun u hu => by rw [ite_eq_right (fun hc => hu hc.symm), zero_mul]),
    ite_eq_left rfl]
  by_cases hw : w = v
  · subst hw
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
  · rw [ite_eq_right hw, ite_eq_right hw, mul_zero]

/-- Two registers agree exactly when their bits at `lo` and `hi` agree and their complementary
registers agree. -/
theorem networkCzSupport_split (n : ℕ) (lo hi : Fin n) (h1 : (lo : ℕ) < (hi : ℕ))
    (w v : Reg n) :
    (w = v) ↔ (((w lo, w hi) = (v lo, v hi)) ∧
      (fun k : Fin (n - 2) =>
        w ⟨networkCzSpec (lo : ℕ) (hi : ℕ) (k : ℕ),
          networkCzSpec_lt n (lo : ℕ) (hi : ℕ) (k : ℕ) h1 hi.isLt k.isLt⟩)
        = (fun k : Fin (n - 2) =>
          v ⟨networkCzSpec (lo : ℕ) (hi : ℕ) (k : ℕ),
            networkCzSpec_lt n (lo : ℕ) (hi : ℕ) (k : ℕ) h1 hi.isLt k.isLt⟩)) := by
  constructor
  · intro h
    exact ⟨by rw [h], by rw [h]⟩
  · rintro ⟨hlohi, hspec⟩
    funext m
    by_cases hm : m = lo
    · subst hm
      exact congrArg Prod.fst hlohi
    · by_cases hm2 : m = hi
      · subst hm2
        exact congrArg Prod.snd hlohi
      · have hm1' : (m : ℕ) ≠ (lo : ℕ) := fun hc => hm (Fin.ext hc)
        have hm2' : (m : ℕ) ≠ (hi : ℕ) := fun hc => hm2 (Fin.ext hc)
        have hk' : networkCzSlot (lo : ℕ) (hi : ℕ) (m : ℕ) < n - 2 :=
          networkCzSlot_lt n (lo : ℕ) (hi : ℕ) (m : ℕ) h1 hi.isLt m.isLt hm1' hm2'
        have hspecm : w ⟨networkCzSpec (lo : ℕ) (hi : ℕ)
                (networkCzSlot (lo : ℕ) (hi : ℕ) (m : ℕ)),
              networkCzSpec_lt n (lo : ℕ) (hi : ℕ)
                (networkCzSlot (lo : ℕ) (hi : ℕ) (m : ℕ)) h1 hi.isLt hk'⟩
            = v ⟨networkCzSpec (lo : ℕ) (hi : ℕ)
                (networkCzSlot (lo : ℕ) (hi : ℕ) (m : ℕ)),
              networkCzSpec_lt n (lo : ℕ) (hi : ℕ)
                (networkCzSlot (lo : ℕ) (hi : ℕ) (m : ℕ)) h1 hi.isLt hk'⟩ :=
          congrFun hspec ⟨networkCzSlot (lo : ℕ) (hi : ℕ) (m : ℕ), hk'⟩
        rw [show (⟨networkCzSpec (lo : ℕ) (hi : ℕ) (networkCzSlot (lo : ℕ) (hi : ℕ) (m : ℕ)),
              networkCzSpec_lt n (lo : ℕ) (hi : ℕ)
                (networkCzSlot (lo : ℕ) (hi : ℕ) (m : ℕ)) h1 hi.isLt hk'⟩ : Fin n) = m from
            Fin.ext (networkCzSlot_spec (lo : ℕ) (hi : ℕ) (m : ℕ) h1 hm1' hm2')] at hspecm
        exact hspecm

/-- The lifted controlled-Z leaf sends an embedded basis input to its routed local controlled-Z
column tensored with the unchanged complementary register. -/
theorem networkCzStepLeaf_column (n : ℕ) (lo hi : Fin n) (h1 : (lo : ℕ) < (hi : ℕ))
    (a d : Bool) (x : Fin (2 ^ n)) :
    (networkCzStepLeaf n lo hi h1 a d) *ᵥ (fun r => networkFrame n r x)
      = relabelState (bitVecEquiv (n + 2)) (relabelState (networkCzRoute n lo hi h1)
          (TensorState
            (fun q : (Bool × Bool) × (Bool × Bool) =>
              if q.1 = (a, d) then ((if a && d then (-1 : ℂ) else 1) / 2)
                * clusterCZ (teleportOutcomeEquiv q.2)
                  (teleportOutcomeEquiv (((bitVecEquiv n).symm x) lo,
                    ((bitVecEquiv n).symm x) hi)) else 0)
            (Ket (fun k : Fin (n - 2) =>
              ((bitVecEquiv n).symm x) ⟨networkCzSpec (lo : ℕ) (hi : ℕ) (k : ℕ),
                networkCzSpec_lt n (lo : ℕ) (hi : ℕ) (k : ℕ) h1 hi.isLt k.isLt⟩)))) := by
  have hL : networkCzStepLeaf n lo hi h1 a d
      = relabelGate (bitVecEquiv (n + 2)) (relabelGate (networkCzRoute n lo hi h1)
          (TensorGate (relabelGate clusterCZRegisterEquiv.symm (networkCzSmallLeafOp a d))
            (1 : Matrix (Reg (n - 2)) (Reg (n - 2)) ℂ))) := by
    simp only [networkCzStepLeaf, networkStepLiftLeaf, networkStepLiftGate, eCzFin,
      networkCzSmallLeafOp]
    rw [← networkRelabelGate_trans, ← networkRelabelGate_trans,
      relabelGate_prodCongr_tensorGate_one]
  show ApplyGate (networkCzStepLeaf n lo hi h1 a d) (fun r => networkFrame n r x) = _
  rw [hL, networkFrame_column, applyGate_relabelGate, applyGate_relabelGate',
    networkRelabelState_ket, networkCzRoute_symm_frameVec, ← tensorState_ket_ket,
    applyGate_tensorGate, applyGate_one, networkCzSmallLeaf_apply]

/-- In the controlled-Z output layout, the lifted leaf has record `(a, d)` and the logical
controlled-Z output scaled by its signed factor of one half. -/
theorem networkCzStepLeaf_firstFactor (n : ℕ) (lo hi : Fin n) (h1 : (lo : ℕ) < (hi : ℕ))
    (a d : Bool) (x : Fin (2 ^ n)) :
    relabelState (eCzOutFin n lo hi h1).symm
        ((networkCzStepLeaf n lo hi h1 a d) *ᵥ (fun r => networkFrame n r x))
      = (fun q : Fin 4 × Fin (2 ^ n) =>
          if q.1 = teleportOutcomeEquiv (a, d)
          then ((if a && d then (-1 : ℂ) else 1) / 2)
            * (relabelState (bitVecEquiv n) ((networkCzGateB lo hi)
                *ᵥ (Ket ((bitVecEquiv n).symm x)))) q.2
          else 0) := by
  rw [networkCzStepLeaf_column, relabelState_trans]
  funext q
  have hrr : ∀ v : Reg (n + 2),
      (networkCzRoute n lo hi h1).symm v = networkCzRouteFromF n lo hi h1 v := fun _ => rfl
  have heq : ((bitVecEquiv (n + 2)).trans (eCzOutFin n lo hi h1).symm).symm q
      = networkCzOutToF n lo hi (teleportOutcomeEquiv.symm q.1, (bitVecEquiv n).symm q.2) := by
    have h1' : ((bitVecEquiv (n + 2)).trans (eCzOutFin n lo hi h1).symm).symm q
        = (bitVecEquiv (n + 2)).symm (eCzOutFin n lo hi h1 q) := rfl
    have h2' : eCzOutFin n lo hi h1 q
        = (bitVecEquiv (n + 2)) (networkCzOutToF n lo hi
            (teleportOutcomeEquiv.symm q.1, (bitVecEquiv n).symm q.2)) := rfl
    rw [h1', h2', Equiv.symm_apply_apply]
  show TensorState
      (fun q : (Bool × Bool) × (Bool × Bool) =>
          if q.1 = (a, d) then ((if a && d then (-1 : ℂ) else 1) / 2)
            * clusterCZ (teleportOutcomeEquiv q.2)
              (teleportOutcomeEquiv (((bitVecEquiv n).symm x) lo,
                ((bitVecEquiv n).symm x) hi)) else 0)
      (Ket (fun k : Fin (n - 2) =>
          ((bitVecEquiv n).symm x) ⟨networkCzSpec (lo : ℕ) (hi : ℕ) (k : ℕ),
            networkCzSpec_lt n (lo : ℕ) (hi : ℕ) (k : ℕ) h1 hi.isLt k.isLt⟩))
      ((networkCzRoute n lo hi h1).symm
        (((bitVecEquiv (n + 2)).trans (eCzOutFin n lo hi h1).symm).symm q))
      = _
  rw [heq, hrr, networkCzRouteFromF_outToF]
  show (if ((teleportOutcomeEquiv.symm q.1).1, (teleportOutcomeEquiv.symm q.1).2) = (a, d)
        then ((if a && d then (-1 : ℂ) else 1) / 2)
          * clusterCZ (teleportOutcomeEquiv
              (((bitVecEquiv n).symm q.2) lo, ((bitVecEquiv n).symm q.2) hi))
            (teleportOutcomeEquiv
              (((bitVecEquiv n).symm x) lo, ((bitVecEquiv n).symm x) hi))
        else 0)
      * (if (fun k : Fin (n - 2) =>
            ((bitVecEquiv n).symm q.2) ⟨networkCzSpec (lo : ℕ) (hi : ℕ) (k : ℕ),
              networkCzSpec_lt n (lo : ℕ) (hi : ℕ) (k : ℕ) h1 hi.isLt k.isLt⟩)
            = (fun k : Fin (n - 2) =>
              ((bitVecEquiv n).symm x) ⟨networkCzSpec (lo : ℕ) (hi : ℕ) (k : ℕ),
                networkCzSpec_lt n (lo : ℕ) (hi : ℕ) (k : ℕ) h1 hi.isLt k.isLt⟩)
          then (1 : ℂ) else 0)
      = (if q.1 = teleportOutcomeEquiv (a, d)
          then ((if a && d then (-1 : ℂ) else 1) / 2)
            * ((networkCzGateB lo hi *ᵥ Ket ((bitVecEquiv n).symm x))
                ((bitVecEquiv n).symm q.2))
          else 0)
  by_cases hq : q.1 = teleportOutcomeEquiv (a, d)
  · rw [ite_eq_left hq]
    have hsym : teleportOutcomeEquiv.symm q.1 = (a, d) := by
      rw [hq, Equiv.symm_apply_apply]
    rw [hsym, ite_eq_left rfl, clusterCZ_tele_entry, networkCzGateB_mulVec_ket]
    by_cases hc1 : (((bitVecEquiv n).symm q.2) lo, ((bitVecEquiv n).symm q.2) hi)
        = (((bitVecEquiv n).symm x) lo, ((bitVecEquiv n).symm x) hi)
    · by_cases hc2 : (fun k : Fin (n - 2) =>
          ((bitVecEquiv n).symm q.2) ⟨networkCzSpec (lo : ℕ) (hi : ℕ) (k : ℕ),
            networkCzSpec_lt n (lo : ℕ) (hi : ℕ) (k : ℕ) h1 hi.isLt k.isLt⟩)
        = (fun k : Fin (n - 2) =>
          ((bitVecEquiv n).symm x) ⟨networkCzSpec (lo : ℕ) (hi : ℕ) (k : ℕ),
            networkCzSpec_lt n (lo : ℕ) (hi : ℕ) (k : ℕ) h1 hi.isLt k.isLt⟩)
      · rw [ite_eq_left hc1, ite_eq_left hc2, mul_one]
        rw [ite_eq_left ((networkCzSupport_split n lo hi h1 _ _).mpr ⟨hc1, hc2⟩)]
      · rw [ite_eq_left hc1, ite_eq_right hc2, mul_zero]
        rw [ite_eq_right (fun hw => hc2 ((networkCzSupport_split n lo hi h1 _ _).mp hw).2), mul_zero]
    · rw [ite_eq_right hc1, mul_zero, zero_mul,
        ite_eq_right (fun hw => hc1 ((networkCzSupport_split n lo hi h1 _ _).mp hw).1), mul_zero]
  · have hpairne : ¬(((teleportOutcomeEquiv.symm q.1).1, (teleportOutcomeEquiv.symm q.1).2)
        = (a, d)) := by
      intro hp
      exact hq ((Equiv.symm_apply_eq teleportOutcomeEquiv).mp
        (Prod.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)))
    rw [ite_eq_right hpairne, zero_mul, ite_eq_right hq]

/-- Sorting the two wire indices leaves the register-indexed controlled-Z gate unchanged. -/
theorem networkCzGateB_lo_hi {n : ℕ} (i j : Fin n) :
    networkCzGateB (networkCzLo i j) (networkCzHi i j) = networkCzGateB i j := by
  ext w w'
  by_cases hww : w = w'
  · subst hww
    have hphase : (if w (networkCzLo i j) && w (networkCzHi i j) then (-1 : ℂ) else 1)
        = (if w i && w j then (-1 : ℂ) else 1) := by
      by_cases hij : (i : ℕ) < (j : ℕ)
      · have hlo : (networkCzLo i j : Fin n) = i :=
          Fin.ext (show min (i : ℕ) (j : ℕ) = (i : ℕ) by omega)
        have hhi : (networkCzHi i j : Fin n) = j :=
          Fin.ext (show max (i : ℕ) (j : ℕ) = (j : ℕ) by omega)
        rw [hlo, hhi]
      · have hlo : (networkCzLo i j : Fin n) = j :=
          Fin.ext (show min (i : ℕ) (j : ℕ) = (j : ℕ) by omega)
        have hhi : (networkCzHi i j : Fin n) = i :=
          Fin.ext (show max (i : ℕ) (j : ℕ) = (i : ℕ) by omega)
        rw [hlo, hhi, Bool.and_comm]
    simp only [networkCzGateB, Matrix.diagonal_apply, ite_true]
    exact hphase
  · simp only [networkCzGateB, Matrix.diagonal_apply]
    rw [ite_eq_right hww, ite_eq_right hww]

/-- Sorting the two wire indices leaves the finite-indexed controlled-Z gate unchanged. -/
theorem networkCzGate_lo_hi {n : ℕ} (i j : Fin n) :
    networkCzGate (networkCzLo i j) (networkCzHi i j) = networkCzGate i j := by
  show relabelGate (bitVecEquiv n) (networkCzGateB (networkCzLo i j) (networkCzHi i j))
      = relabelGate (bitVecEquiv n) (networkCzGateB i j)
  rw [networkCzGateB_lo_hi]

/-- For distinct endpoints, each controlled-Z branch acts on matrix units as one quarter of
conjugation by the logical controlled-Z gate. -/
theorem networkCzStepBranch_matUnit (n : ℕ) (i j : Fin n) (h : (i : ℕ) ≠ (j : ℕ))
    (a d : Bool) (x y : Fin (2 ^ n)) :
    networkActualStepCore (.inr (i, j)) (a, d) (networkMatUnit x y)
      = ((2 : ℂ)⁻¹) ^ 2 • (networkCzGate i j * networkMatUnit x y
          * (networkCzGate i j).conjTranspose) := by
  have hlohi : (networkCzLo i j : ℕ) < (networkCzHi i j : ℕ) := networkCzLo_lt_hi i j h
  have hεreal : (starRingEnd ℂ) ((if a && d then (-1 : ℂ) else 1) / 2)
      = (if a && d then (-1 : ℂ) else 1) / 2 := by
    cases a <;> cases d <;> simp [Complex.conj_ofNat]
  have hεsq : ((if a && d then (-1 : ℂ) else 1) / 2) * ((if a && d then (-1 : ℂ) else 1) / 2)
      = 1 / 4 := by
    cases a <;> cases d <;> norm_num
  have hq4 : (1 / 4 : ℂ) = ((2 : ℂ)⁻¹) ^ 2 := by norm_num
  have hsmulpw : ∀ (V : QState (Fin (2 ^ n))) (q : Fin 4 × Fin (2 ^ n)),
      (if q.1 = teleportOutcomeEquiv (a, d)
        then ((if a && d then (-1 : ℂ) else 1) / 2) * V q.2 else 0)
        = ((if a && d then (-1 : ℂ) else 1) / 2)
          • (if q.1 = teleportOutcomeEquiv (a, d) then V q.2 else 0) := by
    intro V q
    by_cases hq : q.1 = teleportOutcomeEquiv (a, d)
    · rw [ite_eq_left hq, ite_eq_left hq, smul_eq_mul]
    · rw [ite_eq_right hq, ite_eq_right hq, smul_eq_mul, mul_zero]
  have hsmul : ∀ V : QState (Fin (2 ^ n)),
      (fun q : Fin 4 × Fin (2 ^ n) =>
          if q.1 = teleportOutcomeEquiv (a, d)
          then ((if a && d then (-1 : ℂ) else 1) / 2) * V q.2 else 0)
        = ((if a && d then (-1 : ℂ) else 1) / 2) • (fun q : Fin 4 × Fin (2 ^ n) =>
          if q.1 = teleportOutcomeEquiv (a, d) then V q.2 else 0) := by
    intro V
    funext q
    exact hsmulpw V q
  have htlsmul : ∀ (c : ℂ) (M : Matrix (Fin 4 × Fin (2 ^ n)) (Fin 4 × Fin (2 ^ n)) ℂ),
      Matrix.traceLeft (c • M) = c • Matrix.traceLeft M := by
    intro c M
    ext u u'
    simp only [Matrix.traceLeft, Matrix.of_apply, Matrix.smul_apply, Finset.mul_sum,
      smul_eq_mul]
  have hAx : ∀ v : Fin (2 ^ n),
      ApplyGate (networkCzStepLeaf n (networkCzLo i j) (networkCzHi i j)
          (networkCzLo_lt_hi i j h) a d) (fun r => networkFrame n r v)
        = (networkCzStepLeaf n (networkCzLo i j) (networkCzHi i j)
            (networkCzLo_lt_hi i j h) a d) *ᵥ (fun r => networkFrame n r v) := fun _ => rfl
  have hBB : networkCzGateB (networkCzLo i j) (networkCzHi i j)
      = relabelGate (bitVecEquiv n).symm
          (networkCzGate (networkCzLo i j) (networkCzHi i j)) := by
    show networkCzGateB (networkCzLo i j) (networkCzHi i j)
        = relabelGate (bitVecEquiv n).symm
            (relabelGate (bitVecEquiv n) (networkCzGateB (networkCzLo i j) (networkCzHi i j)))
    exact (networkRelabelGate_symm _ _).symm
  have hB : ∀ v : Fin (2 ^ n),
      (networkCzGateB (networkCzLo i j) (networkCzHi i j) *ᵥ Ket ((bitVecEquiv n).symm v))
        = relabelState (bitVecEquiv n).symm
            (networkCzGate (networkCzLo i j) (networkCzHi i j) *ᵥ Ket v) := by
    intro v
    have hket : Ket ((bitVecEquiv n).symm v)
        = relabelState (bitVecEquiv n).symm (Ket v) := (networkRelabelState_ket _ _).symm
    rw [hBB, hket]
    show ApplyGate (relabelGate (bitVecEquiv n).symm
          (networkCzGate (networkCzLo i j) (networkCzHi i j)))
        (relabelState (bitVecEquiv n).symm (Ket v))
      = relabelState (bitVecEquiv n).symm
          (networkCzGate (networkCzLo i j) (networkCzHi i j) *ᵥ Ket v)
    rw [applyGate_relabelGate]
    rfl
  simp only [networkActualStepCore]
  rw [dite_eq_left h]
  rw [networkFrame_matUnit, matOuter_sandwich, relabelGate_matOuter_fwd,
    hAx x, hAx y,
    networkCzStepLeaf_firstFactor, networkCzStepLeaf_firstFactor,
    hsmul _, hsmul _, matOuter_smul_smul, hεreal, hεsq, hq4, htlsmul,
    traceLeft_matOuter_supported, relabelGate_matOuter_back, hB x, hB y,
    relabelGate_matOuter_back, networkRelabelGate_symm, networkCzGate_lo_hi,
    networkMatUnit_eq_matOuter_ket x y,
    show (networkCzGate i j *ᵥ Ket x) = ApplyGate (networkCzGate i j) (Ket x) from rfl,
    show (networkCzGate i j *ᵥ Ket y) = ApplyGate (networkCzGate i j) (Ket y) from rfl,
    ← matOuter_sandwich]

/-- For distinct endpoints, a controlled-Z branch is conjugation by the singleton logical matrix
scaled by the count-dependent power of one half. -/
theorem networkCzStepBranch_apply (n : ℕ) (i j : Fin n) (h : (i : ℕ) ≠ (j : ℕ))
    (a d : Bool) (ρ : Operator (2 ^ n)) :
    networkActualStepBranch (.inr (i, j)) (a, d) ρ
      = ((2 : ℂ)⁻¹) ^ ((networkCounts [.inr (i, j)]).1 + 2 * (networkCounts [.inr (i, j)]).2)
          • conjBranch (networkLogicalMatrix [.inr (i, j)]) ρ := by
  have hcount : (networkCounts [.inr (i, j)]).1 + 2 * (networkCounts [.inr (i, j)]).2 = 2 := by
    simp [networkCounts]
  rw [hcount]
  have hsmul : ∀ p : Fin (2 ^ n) × Fin (2 ^ n),
      networkActualStepBranch (.inr (i, j)) (a, d) (ρ p.1 p.2 • networkMatUnit p.1 p.2)
        = (((2 : ℂ)⁻¹) ^ 2 * ρ p.1 p.2)
          • (networkCzGate i j * networkMatUnit p.1 p.2
              * (networkCzGate i j).conjTranspose) := by
    intro p
    have h1 : networkActualStepBranch (.inr (i, j)) (a, d) (ρ p.1 p.2 • networkMatUnit p.1 p.2)
        = ρ p.1 p.2 • networkActualStepCore (.inr (i, j)) (a, d)
            (networkMatUnit p.1 p.2) :=
      map_smul _ _ _
    rw [h1, networkCzStepBranch_matUnit n i j h a d p.1 p.2, smul_smul,
      mul_comm (ρ p.1 p.2) (((2 : ℂ)⁻¹) ^ 2)]
  have hsumdistr : networkActualStepBranch (.inr (i, j)) (a, d)
      (∑ p : Fin (2 ^ n) × Fin (2 ^ n), ρ p.1 p.2 • networkMatUnit p.1 p.2)
      = ∑ p : Fin (2 ^ n) × Fin (2 ^ n), (((2 : ℂ)⁻¹) ^ 2 * ρ p.1 p.2)
          • (networkCzGate i j * networkMatUnit p.1 p.2
              * (networkCzGate i j).conjTranspose) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => hsmul p
  rw [networkMatUnit_decomp ρ, hsumdistr,
    map_sum (conjBranch (networkLogicalMatrix [.inr (i, j)]))
      (fun p : Fin (2 ^ n) × Fin (2 ^ n) => ρ p.1 p.2 • networkMatUnit p.1 p.2) Finset.univ,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [conjBranch_apply, networkLogicalMatrix_cons]
  simp only [networkGateMatrix, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

/-- Every legal singleton network gate has a well-formed physical program, and each outcome
branch is the count-weighted logical conjugation when valid and zero otherwise. -/
theorem cluster_network_actual_local_step_branches :
    ∀ (n : ℕ) (g : ClusterNetworkGate n), networkLegal [g] →
      observedWellFormed (networkPhysicalStepProgram g) ∧
      ∀ (o : Bool × Bool) (ρ : Operator (2 ^ n)),
        networkActualStepBranch g o ρ
          = (if networkBranchValid [g] (fun _ => o)
            then (((2 : ℂ)⁻¹) ^ ((networkCounts [g]).1 + 2 * (networkCounts [g]).2)
                • conjBranch (networkLogicalMatrix [g]) ρ)
            else 0) := by
  intro n g hlegal
  cases g with
  | inl p =>
    obtain ⟨i, ζ⟩ := p
    have hζ : ‖ζ‖ = 1 := hlegal _ List.mem_cons_self
    refine ⟨networkStepLift_wellFormed (eWireFin n i) (clusterWireProgram ζ)
      ((cluster_wire_actual_counts ζ hζ).1), ?_⟩
    intro o ρ
    obtain ⟨oa, ob⟩ := o
    by_cases hob : ob = false
    · subst hob
      exact networkWireStepBranch_apply n i ζ oa ρ
    · have hob' : ob = true := by
        cases ob with
        | false => exact absurd rfl hob
        | true => rfl
      subst hob'
      have hinvalid : ¬ networkBranchValid [.inl (i, ζ)] (fun _ => (oa, true)) := by
        intro hv
        have h0 : true = false := hv 0
        exact Bool.noConfusion h0
      rw [ite_eq_right hinvalid]
      show networkActualStepCore (.inl (i, ζ)) (oa, true) ρ = 0
      simp only [networkActualStepCore, ite_true]
  | inr p =>
    obtain ⟨i, j⟩ := p
    have hij : (i : Fin n) ≠ j := hlegal _ List.mem_cons_self
    have hne : (i : ℕ) ≠ (j : ℕ) := fun hc => hij (Fin.ext hc)
    refine ⟨?_, ?_⟩
    · show observedWellFormed (networkPhysicalStepProgram (.inr (i, j)))
      simp only [networkPhysicalStepProgram]
      rw [dite_eq_left hne]
      exact networkStepLift_wellFormed _ _ cluster_cz_actual_program_and_feedback_cost.1
    · intro o ρ
      have hvalid : networkBranchValid [.inr (i, j)] (fun _ => o) := by
        intro k
        fin_cases k
        trivial
      rw [ite_eq_left hvalid]
      exact networkCzStepBranch_apply n i j hne o.1 o.2 ρ
end Qatlib.Concepts.MbqcFlow.FlowDecision
