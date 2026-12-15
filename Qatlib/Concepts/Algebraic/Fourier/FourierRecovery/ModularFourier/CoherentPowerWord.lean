/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.Reduction.ReversibleBandClassifier
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.Reduction.ModularReversibleWord

@[expose] public section

/-!
# Clean coherent modular exponentiation

The compiler writes a modular power into an XOR target while retaining the exponent and
returning every workspace bit to zero. Exponents use the most-significant-bit-first QFT
convention, and residues use the little-endian native arithmetic convention. The compiler
uses finite truth tables for the output bits and makes no efficiency claim for their construction.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.FourierRecovery.ModularFourier

open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

/-- A Boolean graph with a vector of selected output wires. -/
structure OutputGraph (n w : ℕ) where
  nodes : ℕ
  graph : BooleanDAG n nodes
  output : Fin w → Fin (n + nodes)

/-- Splice one single-output graph per output bit, with all graphs reading the same input. -/
def outputGraph {n : ℕ} : (w : ℕ) → (Fin w → BoolDAG n) → OutputGraph n w
  | 0, _ => ⟨0, .nil, Fin.elim0⟩
  | w + 1, f =>
      let g := outputGraph w (fun i => f i.castSucc)
      let h := f (Fin.last w)
      let input : Fin n → Fin (n + g.nodes) := Fin.castLE (Nat.le_add_right _ _)
      ⟨g.nodes + h.nodes, booleanDAGSplice g.graph input h.graph,
        Fin.lastCases (booleanSpliceSource input h.out)
          (fun i => Fin.castLE (by omega) (g.output i))⟩

/-- Appending graph nodes leaves the original input wires unchanged. -/
private theorem graph_input_value {n k : ℕ} (g : BooleanDAG n k) (x : Reg n) (i : Fin n) :
    booleanDAGValue g x (Fin.castLE (Nat.le_add_right n k) i) = x i := by
  induction g with
  | nil => rfl
  | @snoc k g node ih =>
      change booleanDAGValue (g.snoc node) x
        (Fin.castSucc (Fin.castLE (Nat.le_add_right n k) i)) = x i
      simpa only [booleanDAGValue, Fin.lastCases_castSucc] using ih

/-- The selected wires evaluate to the corresponding component functions. -/
theorem output_graph_value {n : ℕ} (w : ℕ) (f : Fin w → BoolDAG n) (x : Reg n) (i : Fin w) :
    booleanDAGValue (outputGraph w f).graph x ((outputGraph w f).output i) =
      (f i).value x := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [outputGraph, Fin.lastCases_last, BoolDAG.value]
        rw [boolean_dag_splice_value]
        simp only [graph_input_value]
      · simp only [outputGraph, Fin.lastCases_castSucc]
        rw [boolean_dag_splice_prefix]
        exact ih _ j

/-- The little-endian encoding of the modular power at a QFT-ordered exponent input. -/
def powerBits (n w a N : ℕ) (x : Reg n) : Reg w :=
  Bits.ofNat w (a ^ regValue n x % N)

/-- Decoding the power output incurs no overflow when the modulus fits the target register. -/
theorem power_bits_value (n w a N : ℕ) (hN : 0 < N) (hfit : N ≤ 2 ^ w) (x : Reg n) :
    booleanWordLSBValue w (powerBits n w a N x) = a ^ regValue n x % N := by
  rw [powerBits, Bits.ofNat_value, Nat.mod_eq_of_lt ((Nat.mod_lt _ hN).trans_le hfit)]

/-- The graph selecting the residue bits from the exponent input. -/
def powerGraph (n w a N : ℕ) : OutputGraph n w :=
  outputGraph w (fun i => BoolDAG.dnf (fun x => powerBits n w a N x i))

/-- The native one- and two-wire word with a clean workspace and an XOR target. -/
noncomputable def powerWord (n w a N : ℕ) :
    List (ReflectionGate (n + (powerGraph n w a N).nodes + w)) :=
  booleanDAGSteps (powerGraph n w a N).graph (powerGraph n w a N).output

/-- On arbitrary initial target bits the circuit XORs the modular power, preserves the
exponent, and returns the workspace to zero. -/
theorem power_word_basis (n w a N : ℕ) (x : Reg n) (y : Reg w) :
    let k := (powerGraph n w a N).nodes
    Run 1 (reflectionCompile (powerWord n w a N)) (Ket (booleanDAGInput n k w x y)) =
      Ket (booleanDAGInput n k w x (fun i => y i ^^ powerBits n w a N x i)) := by
  dsimp only
  rw [powerWord, boolean_dag_basis]
  congr 2
  funext i
  simp [booleanDAGOutput, powerGraph, output_graph_value]

/-- The same XOR action holds coherently on joint exponent and target states, including
entangled states, with all workspace bits reset. -/
theorem power_word_coherent (n w a N : ℕ) (ψ : QState (Reg n × Reg w)) :
    let k := (powerGraph n w a N).nodes
    Run 1 (reflectionCompile (powerWord n w a N)) (booleanDAGEmbed n k w ψ) =
      ∑ xy, ψ xy • Ket (booleanDAGInput n k w xy.1 (fun i => xy.2 i ^^ powerBits n w a N xy.1 i)) := by
  dsimp only
  rw [powerWord, boolean_dag_coherent]
  apply Finset.sum_congr rfl
  intro xy _
  congr 3
  funext i
  simp [booleanDAGOutput, powerGraph, output_graph_value]

/-- Every compiled gate is legal and the reverse-adjoint word is a left inverse on the
whole register, including inputs outside the initialized workspace. -/
theorem power_word_legal_inverse (n w a N : ℕ) :
    reflectionLegal (powerWord n w a N) ∧
      reflectionProgramMatrix (reflectionAdjoint (powerWord n w a N)) *
        reflectionProgramMatrix (powerWord n w a N) = 1 := by
  have h : reflectionLegal (powerWord n w a N) :=
    (boolean_dag_resources (powerGraph n w a N).graph (powerGraph n w a N).output).1
  refine ⟨h, ?_⟩
  rw [reflectionAdjoint_matrix _ h, ← Matrix.star_eq_conjTranspose]
  exact (Matrix.mem_unitaryGroup_iff').mp (reflectionProgramMatrix_unitary _ h)

end Qatlib.Concepts.FourierRecovery.ModularFourier
