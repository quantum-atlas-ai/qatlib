/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Matrix.Block
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.UnitaryEntries
public import Qatlib.Papers.TuraevViro10.MainResults.WrtBridge

@[expose] public section

/-!
# Dehn twist words on the edge-label register

In [AlagicEtAl2010], Eqs. (6)–(8) ([arXiv](https://arxiv.org/abs/1003.0923v1)), a four-control F move and a one-control
S move change the basis before the diagonal twist phase. This module implements
both moves on the ambient edge-label register using supplied local unitary
blocks. It interprets the resulting word and counts each forward move, phase,
and inverse move. The fusion spaces, their extensions to these unitary blocks,
and the topological identification with the state-sum invariant are data outside
this construction.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.TuraevViro10.MainResults.WrtBridge

namespace Qatlib.Papers.TuraevViro10.MainResults

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- One qudit per edge, with the target and the indicated control edges separated from
the spectator edges by a layout equivalence. -/
structure LocalRecoupling (P : Type*) [Fintype P] [DecidableEq P] (m controls : ℕ) where
  edges : Fin m ≃ Unit ⊕ (Fin controls ⊕ Fin (m - (controls + 1)))
  block : (Fin controls → P) → Matrix.unitaryGroup P ℂ

/-- Split a labeling by reindexing its edges into target, controls and spectators. -/
def LocalRecoupling.layout {m controls : ℕ} (b : LocalRecoupling P m controls) :
    (Fin m → P) ≃ P × ((Fin controls → P) × (Fin (m - (controls + 1)) → P)) :=
  (Equiv.piCongrLeft' (fun _ : Fin m => P) b.edges).trans <|
    (Equiv.sumArrowEquivProdArrow Unit _ P).trans <|
      Equiv.prodCongr (Equiv.funUnique Unit P) (Equiv.sumArrowEquivProdArrow _ _ P)

/-- A local move uses the indicated block and leaves every control and spectator label fixed. -/
def LocalRecoupling.gate {m controls : ℕ} (b : LocalRecoupling P m controls) :
    Matrix.unitaryGroup (Fin m → P) ℂ := by
  let B := fun c : (Fin controls → P) × (Fin (m - (controls + 1)) → P) =>
    (b.block c.1 : Matrix P P ℂ)
  refine ⟨(Matrix.blockDiagonal B).submatrix b.layout b.layout, ?_⟩
  rw [Matrix.submatrix_equiv_mem_unitary, Matrix.mem_unitaryGroup_iff,
    Matrix.star_eq_conjTranspose, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
  have h : (fun c => B c * (B c)ᴴ) = 1 := by
    funext c
    change B c * (B c)ᴴ = (1 : Matrix P P ℂ)
    simpa only [B, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (b.block c.1).property
  exact (congrArg Matrix.blockDiagonal h).trans Matrix.blockDiagonal_one

/-- The coefficient between two edge labelings is the local symbol when the controls and
spectators agree, and zero when any such label changes. -/
theorem LocalRecoupling.gate_entry {m controls : ℕ} (b : LocalRecoupling P m controls)
    (x y : Fin m → P) :
    (b.gate : Matrix (Fin m → P) (Fin m → P) ℂ) y x =
      if (b.layout y).2 = (b.layout x).2 then
        (b.block (b.layout y).2.1 : Matrix P P ℂ) (b.layout y).1 (b.layout x).1
      else 0 :=
  rfl

/-- Data for one based Dehn-twist generator in the source's standard layout.
The signed R phase is indexed by the label on the cut in the adapted basis. -/
structure DehnTwist (P : Type*) [Fintype P] [DecidableEq P] (m : ℕ) where
  fMove : Option (LocalRecoupling P m 4)
  sMove : Option (LocalRecoupling P m 1)
  sFirst : Bool
  cut : Fin m
  phase : P → unitary ℂ

/-- Forward changes to the basis in which the twist is diagonal, in execution order. -/
def DehnTwist.basisMoves {m : ℕ} (t : DehnTwist P m) :
    List (Matrix.unitaryGroup (Fin m → P) ℂ) :=
  let f := t.fMove.toList.map LocalRecoupling.gate
  let s := t.sMove.toList.map LocalRecoupling.gate
  if t.sFirst then s ++ f else f ++ s

/-- The diagonal action multiplies by the twist phase of the label on the selected cut. -/
def DehnTwist.phaseGate {m : ℕ} (t : DehnTwist P m) :
    Matrix.unitaryGroup (Fin m → P) ℂ :=
  ⟨Matrix.diagonal fun x => (t.phase (x t.cut) : ℂ), Matrix.diagonal_mem_unitary.mpr
    (Unitary.mem_iff.mpr ⟨funext fun x => (t.phase (x t.cut)).property.1,
      funext fun x => (t.phase (x t.cut)).property.2⟩)⟩

/-- Change basis, apply the twist phase, then undo the changes in reverse order. -/
def DehnTwist.gates {m : ℕ} (t : DehnTwist P m) :
    List (Matrix.unitaryGroup (Fin m → P) ℂ) :=
  t.basisMoves ++ [t.phaseGate] ++ (t.basisMoves.reverse.map Inv.inv)

/-- The twist circuit acts by conjugating the diagonal phase into the reference basis. -/
theorem DehnTwist.gates_action {m : ℕ} (t : DehnTwist P m) :
    t.gates.reverse.prod =
      t.basisMoves.reverse.prod⁻¹ * t.phaseGate * t.basisMoves.reverse.prod := by
  have hinv := List.prod_inv_reverse t.basisMoves.reverse
  rw [← List.map_reverse, List.reverse_reverse] at hinv
  simp [DehnTwist.gates, List.reverse_append, ← List.map_reverse, List.prod_append,
    ← hinv, mul_assoc]

/-- A twist uses at most five local gate macros, including the inverse basis changes. -/
theorem DehnTwist.gates_length_le {m : ℕ} (t : DehnTwist P m) : t.gates.length ≤ 5 := by
  have hF : t.fMove.toList.length ≤ 1 := by cases t.fMove <;> simp
  have hS : t.sMove.toList.length ≤ 1 := by cases t.sMove <;> simp
  have hB : t.basisMoves.length ≤ 2 := by
    unfold DehnTwist.basisMoves
    split <;> simp only [List.length_append, List.length_map] <;> omega
  simp only [DehnTwist.gates, List.length_append, List.length_map,
    List.length_reverse, List.length_cons, List.length_nil]
  omega

/-- The local operations in a Dehn-twist word, in order of application. -/
def wordGates {m : ℕ} (w : List (DehnTwist P m)) : List (Matrix.unitaryGroup (Fin m → P) ℂ) :=
  w.flatMap DehnTwist.gates

/-- The word charges at most five local operations per input twist. -/
theorem wordGates_length_le {m : ℕ} (w : List (DehnTwist P m)) :
    (wordGates w).length ≤ 5 * w.length := by
  induction w with
  | nil => simp [wordGates]
  | cons t w ih =>
    have ht := t.gates_length_le
    simp only [wordGates, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

/-- A sequence of stored unitary gates as an executable query-free circuit. -/
def gateCircuit {I : Type*} [Fintype I] [DecidableEq I]
    (gs : List (Matrix.unitaryGroup I ℂ)) : Circuit I :=
  gs.map fun (u : Matrix.unitaryGroup I ℂ) => Step.gate u

/-- The circuit acts by the reverse matrix product, since the first gate acts first. -/
theorem gateCircuit_run {I : Type*} [Fintype I] [DecidableEq I]
    (gs : List (Matrix.unitaryGroup I ℂ)) (ψ : QState I) :
    Run 1 (gateCircuit gs) ψ = (gs.reverse.prod : Matrix I I ℂ).mulVec ψ := by
  induction gs generalizing ψ with
  | nil => simp [gateCircuit]
  | cons g gs ih =>
    change Run 1 (gateCircuit gs) ((g : Matrix I I ℂ).mulVec ψ) = _
    rw [ih, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]

/-- Each stored unitary is one gate and no oracle is used. -/
theorem gateCircuit_counts {I : Type*} [Fintype I] [DecidableEq I]
    (gs : List (Matrix.unitaryGroup I ℂ)) :
    QueryCount (gateCircuit gs) = 0 ∧ GateCount (gateCircuit gs) = gs.length := by
  induction gs with
  | nil => exact ⟨rfl, rfl⟩
  | cons g gs ih =>
    change QueryCount (gateCircuit gs) = 0 ∧ GateCount (gateCircuit gs) + 1 = gs.length + 1
    exact ⟨ih.1, congrArg (· + 1) ih.2⟩

/-- The vacuum of the source Heegaard presentation has the trivial label on each edge. -/
def vacuumLabel (p : ParticleData P) (m : ℕ) : Fin m → P := fun _ => p.trivial

/-- The Heegaard vacuum amplitude is the vacuum entry of the word's matrix product. -/
def heegaardAmplitude {m : ℕ} (p : ParticleData P) (w : List (DehnTwist P m)) : ℂ :=
  (wordGates w).reverse.prod.val (vacuumLabel p m) (vacuumLabel p m)

/-- The same circuit realizes the vacuum amplitude and has linear local-gate cost. -/
theorem heegaardAmplitude_run {m : ℕ} (p : ParticleData P) (w : List (DehnTwist P m)) :
    let circuit := gateCircuit (wordGates w)
    Run 1 circuit (Ket (vacuumLabel p m)) (vacuumLabel p m) = heegaardAmplitude p w ∧
      QueryCount circuit = 0 ∧ GateCount circuit ≤ 5 * w.length := by
  have counts := gateCircuit_counts (wordGates w)
  refine ⟨?_, counts.1, counts.2.le.trans (wordGates_length_le w)⟩
  rw [gateCircuit_run]
  simp [heegaardAmplitude, Matrix.mulVec, dotProduct, Ket]

/-- Instantiate the invariant model from the actual genus-indexed twist program. -/
def twistWordModel {X : Type*} (p : ParticleData P)
    (w : ∀ g : ℕ, X → List (DehnTwist P (3 * g - 3))) : TuraevViroModel P X where
  particles := p
  amplitude g x := heegaardAmplitude p (w g x)
  amplitude_le_one g x :=
    Qatlib.Papers.Trainability23.HaarAverages.unitaryGroup_entry_norm_le_one
      (wordGates (w g x)).reverse.prod.property _ _

/-- The model's normalized TV value is the squared vacuum output amplitude of its compiled
word, with zero oracle queries and at most five local gate macros per twist. -/
theorem twistWordModel_run {X : Type*} (p : ParticleData P)
    (w : ∀ g : ℕ, X → List (DehnTwist P (3 * g - 3))) {g : ℕ} (hg : 1 ≤ g) (x : X) :
    let v := vacuumLabel p (3 * g - 3)
    let circuit := gateCircuit (wordGates (w g x))
    (twistWordModel p w).normalizedTvInvariant g x = ‖Run 1 circuit (Ket v) v‖ ^ 2 ∧
      QueryCount circuit = 0 ∧ GateCount circuit ≤ 5 * (w g x).length := by
  have h := heegaardAmplitude_run p (w g x)
  refine ⟨?_, h.2⟩
  rw [TuraevViroModel.normalizedTvInvariant_eq_normSq _ hg, h.1]
  rfl

end Qatlib.Papers.TuraevViro10.MainResults
