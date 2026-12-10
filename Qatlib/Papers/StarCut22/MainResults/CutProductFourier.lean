/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SingleQuery97.MainResults.FourierReadout
public import Qatlib.Papers.StarCut22.MainResults.CutProductOracle

@[expose] public section

/-!
# Exact Fourier recovery of the cut product

[StarCut22], Lemma 4.11, uses a generalized Bernstein–Vazirani
procedure to read the masked adjacency response. Compute the dot product
with coherent cut rectangles, apply the modular phase, undo the computation,
then read the vector label by an inverse-sign Fourier gate.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Matrix
open Qatlib.Concepts.CircuitLang.WirePerm (permBijAct permBijUni)
open Qatlib.Concepts.GraphQuery.CoherentCutOracle
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.SingleQuery97.MainResults.FourierReadout
open Qatlib.Concepts.WalkFind.UniformThree (characterState fourierGate fourierGate_unitary)

namespace Qatlib.Papers.StarCut22.MainResults

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Conjugating a diagonal gate by a reversible computation phases each initial
basis address by the phase of its computed image. -/
theorem permutation_phase_action (p : Equiv.Perm I) (d : I → ℂ) (ψ : QState I) :
    ApplyGate (permMatrix p.symm * Matrix.diagonal d * permMatrix p) ψ =
      fun i => d (p i) * ψ i := by
  funext i
  rw [applyGate_mul, applyGate_mul, permBijAct, applyGate_diagonal]
  simp only [Equiv.symm_symm]
  rw [permBijAct, Equiv.symm_apply_apply]

/-- The modular index register for one coordinate at each vertex. -/
abbrev CutVector (n width : ℕ) := Fin n → ZMod (2 ^ width)

local instance cutVectorDecidable (n width : ℕ) : DecidableEq (CutVector n width) :=
  inferInstanceAs (DecidableEq (Fin n → ZMod (2 ^ width)))

local instance rectangleDecidable (n width : ℕ) {G : Type*} [DecidableEq G] :
    DecidableEq (RectangleRegisters (Fin n) (ZMod (2 ^ width)) G) :=
  inferInstanceAs (DecidableEq
    (((Finset (Fin n) × Finset (Fin n)) × ZMod (2 ^ width)) × (G × G × G)))

local instance (n width : ℕ) {G : Type*} [DecidableEq G] :
    DecidableEq (CutDotRegisters (CutVector n width) (Fin n) (ZMod (2 ^ width)) G) :=
  @instDecidableEqProd _ _ (cutVectorDecidable n width) (rectangleDecidable n width)

/-- Reset both temporary rectangle addresses, the phase answer, and all cut slots. -/
def dotReset (V R G : Type*) [Zero R] [Zero G] : RectangleRegisters V R G :=
  (((∅, ∅), 0), (0, 0, 0))

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

/-- Compute the phase argument using the cut word, apply the character, and uncompute. -/
noncomputable def cutProductPhase (n width : ℕ) (encode : ℕ → G) (decode : G → ℕ)
    (g : WeightedGraph (Fin n)) (s : Finset (Fin n)) :
    Matrix (CutDotRegisters (CutVector n width) (Fin n) (ZMod (2 ^ width)) G)
      (CutDotRegisters (CutVector n width) (Fin n) (ZMod (2 ^ width)) G) ℂ :=
  let p := cutDotPerm (G := G) (X := CutVector n width) (2 ^ width) encode decode g s width
    (fun z v => (z v).val) 1
  let phase : AddChar (ZMod (2 ^ width)) ℂ := -ZMod.stdAddChar
  permMatrix p.symm * Matrix.diagonal (fun t => phase t.2.1.2) * permMatrix p

/-- The compute–phase–uncompute matrix is unitary on the entire register. -/
theorem cut_product_phase_unitary (n width : ℕ) (encode : ℕ → G) (decode : G → ℕ)
    (g : WeightedGraph (Fin n)) (s : Finset (Fin n)) :
    cutProductPhase n width encode decode g s ∈
      Matrix.unitaryGroup (CutDotRegisters (CutVector n width) (Fin n) (ZMod (2 ^ width)) G) ℂ := by
  let p := cutDotPerm (G := G) (X := CutVector n width) (2 ^ width) encode decode g s width
    (fun z v => (z v).val) 1
  let d : CutDotRegisters (CutVector n width) (Fin n) (ZMod (2 ^ width)) G → ℂ :=
    fun t => (-ZMod.stdAddChar : AddChar (ZMod (2 ^ width)) ℂ) t.2.1.2
  have hd := diagonal_mem_unitaryGroup d (fun t =>
    AddChar.norm_apply (-ZMod.stdAddChar : AddChar (ZMod (2 ^ width)) ℂ) t.2.1.2)
  change permMatrix p.symm * Matrix.diagonal d * permMatrix p ∈ _
  exact mul_mem (mul_mem (permBijUni p.symm) hd) (permBijUni p)

/-- The modular vector represented by the actual masked adjacency product. -/
def modularCutProduct (n width : ℕ) (g : WeightedGraph (Fin n)) (s : Finset (Fin n)) :
    CutVector n width :=
  fun i => (cutProduct g s i : ZMod (2 ^ width))

/-- The reversible cut word generates the negative dot-product character state from
uniform input and returns the entire work register to the reset basis state. -/
theorem cut_product_phase_recovers_character (n width : ℕ) (encode : ℕ → G) (decode : G → ℕ)
    (g : WeightedGraph (Fin n)) (s : Finset (Fin n))
    (hcodec : ∀ u, decode (encode (cutValue g u)) = cutValue g u) :
    ApplyGate (cutProductPhase n width encode decode g s)
      (TensorState (Uniform (CutVector n width)) (Ket (dotReset (Fin n) (ZMod (2 ^ width)) G))) =
    TensorState (characterState (-dotCharacter (modularCutProduct n width g s)))
      (Ket (dotReset (Fin n) (ZMod (2 ^ width)) G)) := by
  rw [cutProductPhase, permutation_phase_action]
  funext t
  rcases t with ⟨x, work⟩
  by_cases h : work = dotReset (Fin n) (ZMod (2 ^ width)) G
  · subst work
    have hd : ((cutProductDot g s (fun v => (x v).val) : ℕ) : ZMod (2 ^ width)) =
        dotHom (modularCutProduct n width g s) x := by
      simp [cutProductDot, dotHom, modularCutProduct, Nat.cast_sum]
    rw [show (cutDotPerm (2 ^ width) encode decode g s width
        (fun (z : CutVector n width) v => (z v).val) 1 (x, dotReset _ _ G)) =
        (x, (((∅, ∅), (cutProductDot g s (fun v => (x v).val) : ZMod (2 ^ width))),
          (0, 0, 0))) from by
      simpa only [dotReset, zero_add, one_mul] using
        cut_dot_perm_clean (2 ^ width) encode decode g s hcodec width
          (fun (z : CutVector n width) v => (z v).val) 1 x 0
          (fun v => ZMod.val_lt (x v))]
    simp [TensorState, Qatlib.Foundations.PureStateMath.Ket, characterState, Uniform,
      Qatlib.Concepts.WalshMoment.Forrelation.fourierScale, dotCharacter, hd, mul_comm]
  · simp [TensorState, Qatlib.Foundations.PureStateMath.Ket, h]

/-- Apply the Fourier transform to the phase-encoded input register. -/
noncomputable def cutReadoutGate (n width : ℕ) (encode : ℕ → G) (decode : G → ℕ)
    (g : WeightedGraph (Fin n)) (s : Finset (Fin n)) :
    Matrix (CutDotRegisters (CutVector n width) (Fin n) (ZMod (2 ^ width)) G)
      (CutDotRegisters (CutVector n width) (Fin n) (ZMod (2 ^ width)) G) ℂ :=
  TensorGate (fourierGate (negativeDotCharacterEquiv (2 ^ width) n)) 1 *
    cutProductPhase n width encode decode g s

set_option maxHeartbeats 600000 in
/-- The readout gate before basis measurement is unitary. -/
theorem cut_readout_gate_unitary (n width : ℕ) (encode : ℕ → G) (decode : G → ℕ)
    (g : WeightedGraph (Fin n)) (s : Finset (Fin n)) :
    cutReadoutGate n width encode decode g s ∈
      Matrix.unitaryGroup (CutDotRegisters (CutVector n width) (Fin n) (ZMod (2 ^ width)) G) ℂ := by
  let W := RectangleRegisters (Fin n) (ZMod (2 ^ width)) G
  have hI : (1 : Matrix W W ℂ) ∈ Matrix.unitaryGroup W ℂ := (Matrix.unitaryGroup W ℂ).one_mem
  have hF := fourierGate_unitary (negativeDotCharacterEquiv (2 ^ width) n)
  unfold cutReadoutGate
  exact mul_mem (tensorGate_unitary hF hI) (cut_product_phase_unitary n width encode decode g s)

/-- The Fourier readout of the computed phase returns the entire masked adjacency vector,
with the auxiliary registers reset. -/
theorem coherent_cut_product_readout (n width : ℕ) (encode : ℕ → G) (decode : G → ℕ)
    (g : WeightedGraph (Fin n)) (s : Finset (Fin n))
    (hcodec : ∀ u, decode (encode (cutValue g u)) = cutValue g u) :
    ApplyGate (cutReadoutGate n width encode decode g s)
      (TensorState (Uniform (CutVector n width)) (Ket (dotReset (Fin n) (ZMod (2 ^ width)) G))) =
    TensorState (Ket (modularCutProduct n width g s))
      (Ket (dotReset (Fin n) (ZMod (2 ^ width)) G)) := by
  rw [cutReadoutGate, applyGate_mul, cut_product_phase_recovers_character n width encode decode g s hcodec,
    applyGate_tensorGate, applyGate_one]
  have hf := actual_positive_fourier_readout (2 ^ width) n (modularCutProduct n width g s)
  simpa only [Qatlib.Concepts.WalkFind.UniformThree.fourierCircuit,
    Qatlib.Foundations.QueryWordCore.Circuit.run_gate,
    Qatlib.Foundations.QueryWordCore.Circuit.run_nil] using
    congrArg (fun ψ => TensorState ψ (Ket (dotReset (Fin n) (ZMod (2 ^ width)) G))) hf

end Qatlib.Papers.StarCut22.MainResults
