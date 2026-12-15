/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Synthesis.GateArtifacts.Ledger
public import Qatlib.Concepts.Circuit.Synthesis.GateArtifacts.CleanReset
public import Qatlib.Papers.QAlgorithms97.MainResults.DeutschJozsa
public import Qatlib.Concepts.Execution.Cost.CostModels.Budget

@[expose] public section

/-!
# The compiled Deutsch–Jozsa artifact and its ledger

The public Deutsch–Jozsa word runs one black-box bit oracle between two register Hadamard
layers and proves the constant-versus-balanced readout [CleveEtAl1998], Section 3. This module
replaces the oracle step by a compiled artifact on located wires: every gate carries its wires
and its elementary cost, so the depth, width, and gate counts of the artifact are read off the
same list that produces the final state.

An oracle block is a list of reversible gates realising the Boolean XOR oracle with a clean
scratch register. Two blocks are supplied: a direct chain of CNOTs into the answer wire for the
XOR of address bits, and a compute–copy–uncompute block for the AND of two address bits, whose
Toffoli gates are deliberately left outside the one-qubit and two-qubit vocabulary.

## Main statements

* `djProgram_run`: the compiled program reproduces the public final state on the address
  register, with the phase ancilla and a reset scratch register.
* `djProgram_constant`, `djProgram_balanced`: the compiled program inherits the deterministic
  constant-versus-balanced readout at every address width.
* `djProgram_scratch_clean`: the scratch register measures its reset value with certainty.
* `chain_ledger`, `chain_wires`, `chain_depth_of_ne_nil`: the ledger of the chain artifact.
* `chain_cert`: the chain ledger fits its source budget as a public compilation certificate.

## Boundary

The deterministic readout requires the constant-or-balanced promise. The two-distinct-input
AND example certifies the oracle block and scratch reset. If the control indices coincide,
the AND permutation is a single-controlled flip with its elementary cost left unspecified.
Depth is computed for the given list of located gates and grouped Hadamard layers.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery (BitOracleOn)
open Qatlib.Concepts.CostModels.Profile (CostProfile optAdd optAddAssoc)
open Qatlib.Concepts.CostModels.Budget (BudgetLe CompileCert)
open Qatlib.Concepts.GateArtifacts.Ledger
open Qatlib.Concepts.GateArtifacts.CleanReset

namespace Qatlib.Papers.QAlgorithms97.MainResults.CompiledOracle.DJArtifact

open Qatlib.Papers.QAlgorithms97.MainResults.DeutschJozsa
  (djFinalState djAfterH DJConstant DJBalanced djCircuit dj_circuit_run deutschJozsa_single_query
    dj_afterH_apply djFinalState_normalized)

/-- The wires of the compiled Deutsch–Jozsa register. -/
inductive DJWire (n : ℕ) where
  /-- An address wire. -/
  | addr (i : Fin n) : DJWire n
  /-- The answer wire, prepared in the minus state. -/
  | ans : DJWire n
  /-- The scratch wire of the reversible oracle block. -/
  | scr : DJWire n
deriving Fintype, DecidableEq

/-- The register of the compiled artifact: address and answer, then scratch and a trivial
ancilla, in the layout of the clean-reset oracle with no extra ancilla. -/
abbrev DJReg (n : ℕ) : Type := OraReg (Reg n) PUnit

/-- The address wires. -/
def addrWires (n : ℕ) : Finset (DJWire n) := Finset.univ.image DJWire.addr

/-- Located gates of the compiled Deutsch–Jozsa vocabulary. -/
inductive DJGate (n : ℕ) where
  /-- Parallel Hadamard layer on all address wires. -/
  | haddr : DJGate n
  /-- Pauli X on the answer wire. -/
  | xans : DJGate n
  /-- Hadamard on the answer wire. -/
  | hans : DJGate n
  /-- CNOT with control address wire `i` and target the answer wire. -/
  | cx (i : Fin n) : DJGate n
  /-- A scratch flip controlled by the conjunction of address bits `a` and `b`. -/
  | ccx (a b : Fin n) : DJGate n
  /-- CNOT with control the scratch wire and target the answer wire. -/
  | copy : DJGate n

/-- The wires a gate touches. -/
def DJGate.wires (n : ℕ) : DJGate n → Finset (DJWire n)
  | haddr => addrWires n
  | xans => {DJWire.ans}
  | hans => {DJWire.ans}
  | cx i => {DJWire.addr i, DJWire.ans}
  | ccx a b => {DJWire.addr a, DJWire.addr b, DJWire.scr}
  | copy => {DJWire.scr, DJWire.ans}

/-- The located cost of a gate. The Hadamard layer counts one one-qubit gate per address wire
and every Clifford gate has T-count zero. A Toffoli is not decomposed into the one-qubit and
two-qubit vocabulary, so all of its counts stay unmodeled. -/
def DJGate.located (n : ℕ) : DJGate n → LocatedGate (DJWire n)
  | haddr => ⟨addrWires n, some n, some 0, some 0⟩
  | xans => ⟨{DJWire.ans}, some 1, some 0, some 0⟩
  | hans => ⟨{DJWire.ans}, some 1, some 0, some 0⟩
  | cx i => ⟨{DJWire.addr i, DJWire.ans}, some 0, some 1, some 0⟩
  | ccx a b => ⟨{DJWire.addr a, DJWire.addr b, DJWire.scr}, none, none, none⟩
  | copy => ⟨{DJWire.scr, DJWire.ans}, some 0, some 1, some 0⟩

/-- The located cost records exactly the wires of its gate. -/
theorem DJGate.wires_located (n : ℕ) (g : DJGate n) :
    (DJGate.located n g).wires = DJGate.wires n g := by
  cases g <;> rfl

/-- CNOT from address wire `i` into the answer wire. -/
def cxE (n : ℕ) (i : Fin n) : DJReg n ≃ DJReg n where
  toFun u := ((u.1.1, u.1.2 ^^ u.1.1 i), u.2)
  invFun u := ((u.1.1, u.1.2 ^^ u.1.1 i), u.2)
  left_inv u := by
    rcases u with ⟨⟨x, b⟩, s, t⟩
    simp
  right_inv u := by
    rcases u with ⟨⟨x, b⟩, s, t⟩
    simp

/-- Flip the scratch wire by the conjunction of the two specified address bits. -/
def ccxE (n : ℕ) (a b : Fin n) : DJReg n ≃ DJReg n where
  toFun u := (u.1, (u.2.1 ^^ (u.1.1 a && u.1.1 b), u.2.2))
  invFun u := (u.1, (u.2.1 ^^ (u.1.1 a && u.1.1 b), u.2.2))
  left_inv u := by
    rcases u with ⟨⟨x, y⟩, s, t⟩
    simp
  right_inv u := by
    rcases u with ⟨⟨x, y⟩, s, t⟩
    simp

/-- CNOT from the scratch wire into the answer wire. -/
def copyE (n : ℕ) : DJReg n ≃ DJReg n := copyStep (Reg n) PUnit

/-- Whether a gate belongs to the oracle block's permutation vocabulary. -/
def DJGate.isClassical {n : ℕ} : DJGate n → Bool
  | haddr | xans | hans => false
  | cx _ | ccx _ _ | copy => true

/-- The bijection of an oracle-block gate. Preparation and readout gates are assigned the
identity here; their action in the full program is given by the gate matrix. -/
def DJGate.permOf (n : ℕ) : DJGate n → DJReg n ≃ DJReg n
  | haddr | xans | hans => Equiv.refl _
  | cx i => cxE n i
  | ccx a b => ccxE n a b
  | copy => copyE n

/-- The matrix of a gate on the artifact register. -/
noncomputable def DJGate.matrix (n : ℕ) : DJGate n → Matrix (DJReg n) (DJReg n) ℂ
  | haddr => TensorGate (LiftGate (HadamardN n)) 1
  | xans => TensorGate (TensorGate 1 PauliX) 1
  | hans => TensorGate (TensorGate 1 Hadamard) 1
  | cx i => permMatrix (cxE n i)
  | ccx a b => permMatrix (ccxE n a b)
  | copy => permMatrix (copyE n)

/-- A reversible gate is realized by the permutation matrix of its bijection. -/
theorem DJGate.matrix_eq_permOf (n : ℕ) (g : DJGate n) (hg : DJGate.isClassical g = true) :
    DJGate.matrix n g = permMatrix (DJGate.permOf n g) := by
  cases g with
  | haddr | xans | hans => simp [DJGate.isClassical] at hg
  | cx i | ccx a b | copy => rfl

/-- The artifact of a compiled program. -/
def artifact (n : ℕ) (p : List (DJGate n)) : Artifact (DJWire n) := p.map (DJGate.located n)

/-- Realizing one more gate prepends its located cost. -/
theorem artifact_cons (n : ℕ) (g : DJGate n) (p : List (DJGate n)) :
    artifact n (g :: p) = DJGate.located n g :: artifact n p := rfl

/-- The composite bijection of a reversible gate block, in execution order. -/
def blockPerm (n : ℕ) (block : List (DJGate n)) : DJReg n ≃ DJReg n :=
  wordPerm (block.map (DJGate.permOf n))

/-- A block realises the Boolean oracle `f` cleanly when, from a reset scratch register, it
flips the answer bit by `f x` and returns the scratch register to its reset value. -/
def BlockSpec (n : ℕ) (f : Reg n → Bool) (block : List (DJGate n)) : Prop :=
  ∀ (x : Reg n) (b : Bool),
    blockPerm n block ((x, b), (false, PUnit.unit)) = ((x, b ^^ f x), (false, PUnit.unit))

/-- Realizing a reversible block gives the word of permutation gates of its bijections. -/
theorem toCircuit_eq_permWord (n : ℕ) (block : List (DJGate n))
    (hcl : ∀ g ∈ block, DJGate.isClassical g = true) :
    toCircuit (DJReg n) (DJGate.matrix n) block = permWord (block.map (DJGate.permOf n)) := by
  induction block with
  | nil => rfl
  | cons g block ih =>
      rw [toCircuit_cons, List.map_cons, permWord_cons,
        DJGate.matrix_eq_permOf n g (hcl g List.mem_cons_self),
        ih (fun g' hg' => hcl g' (by simp [hg']))]

/-- A reversible block runs as the permutation matrix of its composite bijection. -/
theorem block_run (n : ℕ) (oracle : Matrix (DJReg n) (DJReg n) ℂ) (block : List (DJGate n))
    (hcl : ∀ g ∈ block, DJGate.isClassical g = true) (ψ : QState (DJReg n)) :
    Run oracle (toCircuit (DJReg n) (DJGate.matrix n) block) ψ =
      ApplyGate (permMatrix (blockPerm n block)) ψ := by
  rw [toCircuit_eq_permWord n block hcl]
  exact run_permWord oracle (block.map (DJGate.permOf n)) ψ

/-- XOR of the listed address bits. -/
def xorSel {n : ℕ} : List (Fin n) → Reg n → Bool
  | [], _ => false
  | j :: js, x => x j ^^ xorSel js x

/-- The direct chain block: a CNOT from each listed address wire into the answer wire. -/
def chainBlock (n : ℕ) (js : List (Fin n)) : List (DJGate n) := js.map DJGate.cx

/-- Every gate of the direct chain block is a reversible permutation gate. -/
theorem chainBlock_isClassical (n : ℕ) (js : List (Fin n)) :
    ∀ g ∈ chainBlock n js, DJGate.isClassical g = true := by
  simp [chainBlock, DJGate.isClassical]

/-- The direct chain block realises the XOR of its address bits with an untouched scratch. -/
theorem chainBlock_spec (n : ℕ) (js : List (Fin n)) :
    BlockSpec n (xorSel js) (chainBlock n js) := by
  intro x b
  induction js generalizing b with
  | nil => simp [blockPerm, chainBlock, wordPerm, xorSel]
  | cons j js ih =>
      have hstep : blockPerm n (chainBlock n (j :: js)) ((x, b), (false, PUnit.unit)) =
          blockPerm n (chainBlock n js) ((x, b ^^ x j), (false, PUnit.unit)) := by
        simp only [chainBlock, List.map_cons, blockPerm, wordPerm]
        rfl
      rw [hstep, ih (b ^^ x j)]
      simp [xorSel]

/-- The reversible computation of the AND of two address bits into the scratch wire of the
compute register. -/
def ccxComp (n : ℕ) (a b : Fin n) : CompReg (Reg n) PUnit ≃ CompReg (Reg n) PUnit where
  toFun v := (v.1, (v.2.1 ^^ (v.1 a && v.1 b), v.2.2))
  invFun v := (v.1, (v.2.1 ^^ (v.1 a && v.1 b), v.2.2))
  left_inv v := by
    rcases v with ⟨x, s, t⟩
    simp
  right_inv v := by
    rcases v with ⟨x, s, t⟩
    simp

/-- From a reset scratch bit, the computation stores the AND there and preserves the address
and the ancilla. -/
theorem ccxComp_computes (n : ℕ) (a b : Fin n) :
    ComputesClean (ccxComp n a b) (fun x => x a && x b) PUnit.unit := by
  intro x
  simp [ccxComp]

/-- Lifting the Toffoli computation to the oracle register is the located Toffoli gate. -/
theorem liftComp_ccx (n : ℕ) (a b : Fin n) : liftComp (ccxComp n a b) = ccxE n a b := by
  refine Equiv.ext (fun u => ?_)
  rcases u with ⟨⟨x, y⟩, s, t⟩
  rfl

/-- Lifting the inverse Toffoli computation is the same gate, the Toffoli being an involution. -/
theorem liftComp_ccx_symm (n : ℕ) (a b : Fin n) :
    liftComp (ccxComp n a b).symm = ccxE n a b := by
  refine Equiv.ext (fun u => ?_)
  rcases u with ⟨⟨x, y⟩, s, t⟩
  rfl

/-- Compute–copy–uncompute block realising the AND oracle from the Toffoli computation. -/
def andBlock (n : ℕ) (a b : Fin n) : List (DJGate n) :=
  [DJGate.ccx a b, DJGate.copy, DJGate.ccx a b]

/-- Every gate of the compute–copy–uncompute block is a reversible permutation gate. -/
theorem andBlock_isClassical (n : ℕ) (a b : Fin n) :
    ∀ g ∈ andBlock n a b, DJGate.isClassical g = true := by
  simp [andBlock, DJGate.isClassical]

/-- The composite bijection of the block is the compute–copy–uncompute construction of the
Toffoli computation. -/
theorem andBlock_perm (n : ℕ) (a b : Fin n) :
    blockPerm n (andBlock n a b) = bennett (ccxComp n a b) := by
  simp only [andBlock, blockPerm, List.map_cons, List.map_nil, wordPerm, DJGate.permOf,
    Equiv.trans_refl]
  rw [bennett, copyE, liftComp_ccx, liftComp_ccx_symm, Equiv.trans_assoc]

/-- The compute–copy–uncompute block realises the AND oracle with a clean scratch register. -/
theorem andBlock_spec (n : ℕ) (a b : Fin n) :
    BlockSpec n (fun x => x a && x b) (andBlock n a b) := by
  intro x y
  rw [andBlock_perm]
  exact bennett_apply (ccxComp_computes n a b) x y

/-- The compiled Deutsch–Jozsa program: the address Hadamard layer, the preparation of the
phase ancilla, the reversible oracle block, and the final address Hadamard layer. -/
def djProgram (n : ℕ) (block : List (DJGate n)) : List (DJGate n) :=
  [DJGate.haddr, DJGate.xans, DJGate.hans] ++ block ++ [DJGate.haddr]

/-- The reset register: all address wires, the answer wire and the scratch wire at zero. -/
noncomputable def djInit (n : ℕ) : QState (DJReg n) :=
  TensorState (TensorState (Ket (ZeroStr n)) (Ket false)) (Ket (false, PUnit.unit))

/-- The address Hadamard layer acts as the lifted register Hadamard on the address factor. -/
theorem apply_haddr_left (n : ℕ) (ψ : QState (Reg n × Bool)) (χ : QState (Bool × PUnit)) :
    ApplyGate (DJGate.matrix n DJGate.haddr) (TensorState ψ χ) =
      TensorState (ApplyGate (LiftGate (HadamardN n)) ψ) χ := by
  simp only [DJGate.matrix]
  rw [applyGate_tensorGate]
  simp only [applyGate_one]

/-- The address Hadamard layer acts as the register Hadamard on the address wires. -/
theorem apply_haddr (n : ℕ) (φ : QState (Reg n)) (b : QState Bool) (χ : QState (Bool × PUnit)) :
    ApplyGate (DJGate.matrix n DJGate.haddr) (TensorState (TensorState φ b) χ) =
      TensorState (TensorState (ApplyGate (HadamardN n) φ) b) χ := by
  rw [apply_haddr_left, applyGate_liftGate]

/-- Pauli X on the answer wire acts on the answer factor only. -/
theorem apply_xans (n : ℕ) (φ : QState (Reg n)) (b : QState Bool) (χ : QState (Bool × PUnit)) :
    ApplyGate (DJGate.matrix n DJGate.xans) (TensorState (TensorState φ b) χ) =
      TensorState (TensorState φ (ApplyGate PauliX b)) χ := by
  simp only [DJGate.matrix]
  rw [applyGate_tensorGate, applyGate_tensorGate]
  simp only [applyGate_one]

/-- Hadamard on the answer wire acts on the answer factor only. -/
theorem apply_hans (n : ℕ) (φ : QState (Reg n)) (b : QState Bool) (χ : QState (Bool × PUnit)) :
    ApplyGate (DJGate.matrix n DJGate.hans) (TensorState (TensorState φ b) χ) =
      TensorState (TensorState φ (ApplyGate Hadamard b)) χ := by
  simp only [DJGate.matrix]
  rw [applyGate_tensorGate, applyGate_tensorGate]
  simp only [applyGate_one]

/-- Running the compiled program from the reset register reproduces the public Deutsch–Jozsa
final state on the address register, leaves the phase ancilla, and returns the scratch register
to its reset value. -/
theorem djProgram_run (n : ℕ) (block : List (DJGate n))
    (hcl : ∀ g ∈ block, DJGate.isClassical g = true) (f : Reg n → Bool)
    (hspec : BlockSpec n f block) (oracle : Matrix (DJReg n) (DJReg n) ℂ) :
    Run oracle (toCircuit (DJReg n) (DJGate.matrix n) (djProgram n block)) (djInit n) =
      TensorState (TensorState (djFinalState f) Minus) (Ket (false, PUnit.unit)) := by
  have hpre :
      Run oracle (toCircuit (DJReg n) (DJGate.matrix n) [DJGate.haddr, DJGate.xans, DJGate.hans])
        (djInit n) =
      TensorState (TensorState (djAfterH n) Minus) (Ket (false, PUnit.unit)) := by
    rw [show Run oracle
          (toCircuit (DJReg n) (DJGate.matrix n) [DJGate.haddr, DJGate.xans, DJGate.hans])
          (djInit n) =
        ApplyGate (DJGate.matrix n DJGate.hans)
          (ApplyGate (DJGate.matrix n DJGate.xans)
            (ApplyGate (DJGate.matrix n DJGate.haddr) (djInit n))) from rfl, djInit]
    rw [apply_haddr, apply_xans, apply_hans, applyGate_pauliX_ket, Bool.not_false,
      applyGate_hadamard_ket_true, dj_afterH_apply]
  have hpub : Run (BitOracleOn f) (djCircuit n) (TensorState (Ket (ZeroStr n)) Minus) =
      TensorState (djFinalState f) Minus := (dj_circuit_run f).1
  simp only [djCircuit, Run, applyGate_liftGate, dj_afterH_apply] at hpub
  rw [djProgram, toCircuit_append, toCircuit_append, run_append, run_append, hpre]
  rw [block_run n oracle block hcl]
  rw [clean_oracle_run (blockPerm n block) f PUnit.unit (fun x b => hspec x b)]
  show ApplyGate (DJGate.matrix n DJGate.haddr)
      (TensorState (ApplyGate (BitOracleOn f) (TensorState (djAfterH n) Minus))
        (Ket (false, PUnit.unit))) = _
  rw [apply_haddr_left, hpub]

/-- Outcomes whose address register lies in `S`. -/
def addrEvent (n : ℕ) (S : Finset (Reg n)) : Finset (DJReg n) :=
  (S ×ˢ (Finset.univ : Finset Bool)) ×ˢ (Finset.univ : Finset (Bool × PUnit))

/-- The readout of the compiled program on the address register is the public final-state
readout. -/
theorem djProgram_measure (n : ℕ) (block : List (DJGate n))
    (hcl : ∀ g ∈ block, DJGate.isClassical g = true) (f : Reg n → Bool)
    (hspec : BlockSpec n f block) (oracle : Matrix (DJReg n) (DJReg n) ℂ)
    (S : Finset (Reg n)) :
    MeasureProb
      (Run oracle (toCircuit (DJReg n) (DJGate.matrix n) (djProgram n block)) (djInit n))
      (addrEvent n S) = MeasureProb (djFinalState f) S := by
  rw [djProgram_run n block hcl f hspec oracle, addrEvent,
    measureProb_tensorState_left (normalized_ket (false, PUnit.unit)),
    measureProb_tensorState_left normalized_minus]

/-- A constant oracle sends the compiled program to the all-zero address with certainty. -/
theorem djProgram_constant (n : ℕ) (block : List (DJGate n))
    (hcl : ∀ g ∈ block, DJGate.isClassical g = true) (f : Reg n → Bool)
    (hspec : BlockSpec n f block) (hf : DJConstant f)
    (oracle : Matrix (DJReg n) (DJReg n) ℂ) :
    MeasureProb
      (Run oracle (toCircuit (DJReg n) (DJGate.matrix n) (djProgram n block)) (djInit n))
      (addrEvent n {ZeroStr n}) = 1 := by
  rw [djProgram_measure n block hcl f hspec oracle]
  exact (deutschJozsa_single_query f).1 hf

/-- A balanced oracle never returns the all-zero address and returns a nonzero address with
certainty. -/
theorem djProgram_balanced (n : ℕ) (block : List (DJGate n))
    (hcl : ∀ g ∈ block, DJGate.isClassical g = true) (f : Reg n → Bool)
    (hspec : BlockSpec n f block) (hf : DJBalanced f)
    (oracle : Matrix (DJReg n) (DJReg n) ℂ) :
    MeasureProb
      (Run oracle (toCircuit (DJReg n) (DJGate.matrix n) (djProgram n block)) (djInit n))
      (addrEvent n {ZeroStr n}) = 0 ∧
    MeasureProb
      (Run oracle (toCircuit (DJReg n) (DJGate.matrix n) (djProgram n block)) (djInit n))
      (addrEvent n ((Finset.univ : Finset (Reg n)).erase (ZeroStr n))) = 1 := by
  have h := (deutschJozsa_single_query f).2.1 hf
  exact ⟨by rw [djProgram_measure n block hcl f hspec oracle]; exact h.1,
    by rw [djProgram_measure n block hcl f hspec oracle]; exact h.2⟩

/-- The scratch register is returned to its reset value with certainty. -/
theorem djProgram_scratch_clean (n : ℕ) (block : List (DJGate n))
    (hcl : ∀ g ∈ block, DJGate.isClassical g = true) (f : Reg n → Bool)
    (hspec : BlockSpec n f block) (oracle : Matrix (DJReg n) (DJReg n) ℂ) :
    MeasureProb
      (Run oracle (toCircuit (DJReg n) (DJGate.matrix n) (djProgram n block)) (djInit n))
      ((Finset.univ : Finset (Reg n × Bool)) ×ˢ
        ({(false, PUnit.unit)} : Finset (Bool × PUnit))) = 1 := by
  rw [djProgram_run n block hcl f hspec oracle, measureProb_tensorState_prod,
    measureProb_univ (normalized_tensorState (djFinalState_normalized f) normalized_minus)]
  simp [MeasureProb, Qatlib.Foundations.PureStateMath.BornProb]

/-- The artifact of the program compiled with the direct chain block. -/
def chainArtifact (n : ℕ) (js : List (Fin n)) : Artifact (DJWire n) :=
  artifact n (djProgram n (chainBlock n js))

/-- The artifact of an appended program is the concatenation of the part artifacts. -/
theorem artifact_append (n : ℕ) (p q : List (DJGate n)) :
    artifact n (p ++ q) = artifact n p ++ artifact n q := List.map_append

/-- A modeled count of the chain artifact splits over the program parts. -/
theorem chain_split (n : ℕ) (js : List (Fin n)) (F : LocatedGate (DJWire n) → Option ℕ) :
    gateSum F (chainArtifact n js) =
      optAdd (gateSum F (artifact n [DJGate.haddr, DJGate.xans, DJGate.hans]))
        (optAdd (gateSum F (artifact n (chainBlock n js)))
          (gateSum F (artifact n [DJGate.haddr]))) := by
  rw [chainArtifact, djProgram, artifact_append, artifact_append, gateSum_append, gateSum_append,
    optAddAssoc]

/-- The direct chain block contains no one-qubit gate. -/
theorem gateSum_chain_oneQ (n : ℕ) (js : List (Fin n)) :
    gateSum (fun g : LocatedGate (DJWire n) => g.oneQ) (artifact n (chainBlock n js)) =
      some 0 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
      rw [show chainBlock n (j :: js) = DJGate.cx j :: chainBlock n js from rfl, artifact_cons,
        gateSum_cons, DJGate.located, ih]
      rfl

/-- The direct chain block contains exactly one CNOT per chain link. -/
theorem gateSum_chain_twoQ (n : ℕ) (js : List (Fin n)) :
    gateSum (fun g : LocatedGate (DJWire n) => g.twoQ) (artifact n (chainBlock n js)) =
      some js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
      rw [show chainBlock n (j :: js) = DJGate.cx j :: chainBlock n js from rfl, artifact_cons,
        gateSum_cons, DJGate.located, ih, List.length_cons]
      exact congrArg some (Nat.add_comm 1 js.length)

/-- The direct chain block has zero T-count. -/
theorem gateSum_chain_tCount (n : ℕ) (js : List (Fin n)) :
    gateSum (fun g : LocatedGate (DJWire n) => g.tCount) (artifact n (chainBlock n js)) =
      some 0 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
      rw [show chainBlock n (j :: js) = DJGate.cx j :: chainBlock n js from rfl, artifact_cons,
        gateSum_cons, DJGate.located, ih]
      rfl

/-- The counts of the chain artifact: no query, no macro gate, `2n + 2` one-qubit gates, one
CNOT per chain link, and zero T-count. -/
theorem chain_ledger (n : ℕ) (js : List (Fin n)) :
    (ledgerOf (chainArtifact n js)).queries = some 0 ∧
      (ledgerOf (chainArtifact n js)).macroGates = some 0 ∧
      (ledgerOf (chainArtifact n js)).oneQ = some (2 * n + 2) ∧
      (ledgerOf (chainArtifact n js)).twoQ = some js.length ∧
      (ledgerOf (chainArtifact n js)).tCount = some 0 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · show gateSum (fun g : LocatedGate (DJWire n) => g.oneQ) (chainArtifact n js) = _
    rw [chain_split, gateSum_chain_oneQ]
    simp only [artifact, List.map_cons, List.map_nil, gateSum_cons, gateSum_nil, DJGate.located,
      optAdd]
    exact congrArg some (by omega)
  · show gateSum (fun g : LocatedGate (DJWire n) => g.twoQ) (chainArtifact n js) = _
    rw [chain_split, gateSum_chain_twoQ]
    simp only [artifact, List.map_cons, List.map_nil, gateSum_cons, gateSum_nil, DJGate.located,
      optAdd]
    exact congrArg some (by omega)
  · show gateSum (fun g : LocatedGate (DJWire n) => g.tCount) (chainArtifact n js) = _
    rw [chain_split, gateSum_chain_tCount]
    simp only [artifact, List.map_cons, List.map_nil, gateSum_cons, gateSum_nil, DJGate.located,
      optAdd]

/-- The chain block touches only address wires and the answer wire. -/
theorem chain_wires_subset (n : ℕ) (js : List (Fin n)) :
    wiresOf (artifact n (chainBlock n js)) ⊆ addrWires n ∪ {DJWire.ans} := by
  induction js with
  | nil => simp [artifact, chainBlock, wiresOf]
  | cons j js ih =>
      rw [show chainBlock n (j :: js) = DJGate.cx j :: chainBlock n js from rfl, artifact_cons,
        wiresOf, DJGate.wires_located, DJGate.wires]
      exact Finset.union_subset
        (Finset.insert_subset
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
          (by simp))
        ih

/-- The chain artifact touches exactly the address wires and the answer wire. -/
theorem chain_wires (n : ℕ) (js : List (Fin n)) :
    wiresOf (chainArtifact n js) = addrWires n ∪ {DJWire.ans} := by
  have hsub := chain_wires_subset n js
  have h1 : wiresOf (artifact n [DJGate.haddr, DJGate.xans, DJGate.hans]) =
      addrWires n ∪ {DJWire.ans} := by
    simp [artifact, wiresOf, DJGate.located]
  have h2 : wiresOf (artifact n [DJGate.haddr]) = addrWires n := by
    simp [artifact, wiresOf, DJGate.located]
  rw [chainArtifact, djProgram, artifact_append, artifact_append, wiresOf_append, wiresOf_append,
    h1, h2, Finset.union_assoc]
  exact Finset.union_eq_left.mpr (Finset.union_subset hsub Finset.subset_union_left)

/-- There is one address wire per address bit. -/
theorem card_addrWires (n : ℕ) : (addrWires n).card = n := by
  rw [addrWires, Finset.card_image_of_injective _ (fun a b h => DJWire.addr.inj h),
    Finset.card_univ, Fintype.card_fin]

/-- The answer wire is not an address wire. -/
theorem disjoint_ans_addrWires (n : ℕ) : Disjoint (addrWires n) {DJWire.ans} := by
  simp [addrWires, Finset.disjoint_singleton_right]

/-- The address wires together with the answer wire count `n + 1` wires. -/
theorem card_addr_ans (n : ℕ) : ((addrWires n) ∪ {DJWire.ans}).card = n + 1 := by
  rw [Finset.card_union_of_disjoint (disjoint_ans_addrWires n), card_addrWires,
    Finset.card_singleton]

/-- The chain artifact uses exactly the address wires and the answer wire. -/
theorem chain_width (n : ℕ) (js : List (Fin n)) :
    (ledgerOf (chainArtifact n js)).width = some (n + 1) := by
  simp only [ledgerOf, chain_wires, card_addr_ans]

/-- Trail baseline above the final address Hadamard layer. -/
abbrev chainTrail (n : ℕ) (js : List (Fin n)) (w : DJWire n) : ℕ :=
  trailFrom (artifact n (chainBlock n js)) (trail (artifact n [DJGate.haddr])) w

/-- The final address Hadamard layer leaves trail one on every address wire and zero
elsewhere. -/
theorem trail_haddr (n : ℕ) (w : DJWire n) :
    trail (artifact n [DJGate.haddr]) w = if w ∈ addrWires n then 1 else 0 := by
  unfold trail
  simp only [artifact, List.map_cons, List.map_nil, trailFrom_cons, DJGate.located, trailFrom_nil]
  by_cases hw : w ∈ addrWires n
  · rw [ite_eq_left hw, ite_eq_left hw, sup_zero]
  · rw [ite_eq_right hw, ite_eq_right hw]

/-- Above the final layer, the answer wire of the empty chain has zero trail. -/
theorem chainTrail_nil_ans (n : ℕ) : chainTrail n [] DJWire.ans = 0 := by
  simp only [chainTrail, chainBlock, List.map_nil, artifact, trailFrom_nil]
  exact (trail_haddr n DJWire.ans).trans (ite_eq_right (by simp [addrWires]))

/-- Above the final layer, every address wire of the empty chain has trail one. -/
theorem chainTrail_nil_addr (n : ℕ) (j : Fin n) : chainTrail n [] (DJWire.addr j) = 1 := by
  simp only [chainTrail, chainBlock, List.map_nil, artifact, trailFrom_nil]
  exact (trail_haddr n (DJWire.addr j)).trans (ite_eq_left (by simp [addrWires]))

/-- Longest remaining gate trail of the chain block above the final-layer baseline: the answer
wire carries one link more than the rest of the chain, and no address wire is longer. -/
theorem chain_trail (n : ℕ) (js : List (Fin n)) :
    chainTrail n js DJWire.ans ≤ 1 + js.length ∧
      (js ≠ [] → chainTrail n js DJWire.ans = 1 + js.length) ∧
    ∀ v : Fin n, chainTrail n js (DJWire.addr v) ≤ 1 + js.length := by
  induction js with
  | nil =>
      refine ⟨?_, fun h => absurd rfl h, fun v => ?_⟩
      · rw [chainTrail_nil_ans n]; exact Nat.zero_le _
      · rw [chainTrail_nil_addr n v, List.length_nil]
  | cons j js ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hstep (w : DJWire n) :
          chainTrail n (j :: js) w =
            if w ∈ ({DJWire.addr j, DJWire.ans} : Finset (DJWire n)) then
              1 + ({DJWire.addr j, DJWire.ans} : Finset (DJWire n)).sup (chainTrail n js)
            else chainTrail n js w := by
        show trailFrom (artifact n (chainBlock n (j :: js)))
          (trail (artifact n [DJGate.haddr])) w = _
        rw [show chainBlock n (j :: js) = DJGate.cx j :: chainBlock n js from rfl, artifact_cons,
          trailFrom_cons, DJGate.located]
      have hsup_le : ({DJWire.addr j, DJWire.ans} : Finset (DJWire n)).sup (chainTrail n js) ≤
          1 + js.length :=
        Finset.sup_le_iff.mpr fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact h3 j
          · exact h1
      have hmem_ans : DJWire.ans ∈ ({DJWire.addr j, DJWire.ans} : Finset (DJWire n)) := by simp
      have hmem_addr : DJWire.addr j ∈ ({DJWire.addr j, DJWire.ans} : Finset (DJWire n)) := by simp
      rw [List.length_cons]
      refine ⟨?_, fun _ => ?_, fun v => ?_⟩
      · rw [hstep DJWire.ans, ite_eq_left hmem_ans]
        omega
      · rw [hstep DJWire.ans, ite_eq_left hmem_ans]
        by_cases hjs : js = []
        · subst hjs
          have ha := chainTrail_nil_ans n
          have hj := chainTrail_nil_addr n j
          have hle := Finset.le_sup (f := chainTrail n []) hmem_addr
          simp only [List.length_nil] at hle hsup_le ⊢
          omega
        · have ha := h2 hjs
          have hle := Finset.le_sup (f := chainTrail n js) hmem_ans
          omega
      · by_cases hv : DJWire.addr v = DJWire.addr j
        · rw [hstep (DJWire.addr v), ite_eq_left (by simp [hv])]
          omega
        · rw [hstep (DJWire.addr v), ite_eq_right (by simp [hv])]
          have := h3 v
          omega

/-- The trail of the chain artifact schedules the program prefix over the chain trail. -/
theorem chain_artifact_trail (n : ℕ) (js : List (Fin n)) (w : DJWire n) :
    trail (chainArtifact n js) w =
      trailFrom (artifact n [DJGate.haddr, DJGate.xans, DJGate.hans]) (chainTrail n js) w := by
  simp only [chainArtifact, artifact, djProgram, List.map_append, trail_append, trailFrom_append]
  rfl

/-- The answer preparation leaves the trail of every address wire unchanged. -/
theorem trail_xans_hans_addr (n : ℕ) (t : DJWire n → ℕ) {w : DJWire n} (hw : w ∈ addrWires n) :
    trailFrom (artifact n [DJGate.xans, DJGate.hans]) t w = t w := by
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hw
  simp [artifact, List.map_cons, List.map_nil, trailFrom, DJGate.located]

/-- The answer preparation adds two gates to the trail of the answer wire. -/
theorem trail_xans_hans_ans (n : ℕ) (t : DJWire n → ℕ) :
    trailFrom (artifact n [DJGate.xans, DJGate.hans]) t DJWire.ans = t DJWire.ans + 2 := by
  simp [artifact, trailFrom, DJGate.located, Finset.sup_singleton]
  omega

/-- Trail of the chain artifact at the answer wire: two gates more than the chain baseline. -/
theorem chain_trail_ans (n : ℕ) (js : List (Fin n)) :
    trail (chainArtifact n js) DJWire.ans = chainTrail n js DJWire.ans + 2 := by
  rw [chain_artifact_trail]
  show (if DJWire.ans ∈ (DJGate.located n DJGate.haddr).wires then _
    else trailFrom (artifact n [DJGate.xans, DJGate.hans]) (chainTrail n js) DJWire.ans) = _
  rw [ite_eq_right (by simp [DJGate.located, addrWires]), trail_xans_hans_ans]

/-- Trail of the chain artifact at an address wire: the first Hadamard layer above the longest
chain trail over the address wires. -/
theorem chain_trail_addr (n : ℕ) (js : List (Fin n)) (v : Fin n) :
    trail (chainArtifact n js) (DJWire.addr v) = 1 + (addrWires n).sup (chainTrail n js) := by
  rw [chain_artifact_trail]
  show (if DJWire.addr v ∈ (DJGate.located n DJGate.haddr).wires then
      1 + (DJGate.located n DJGate.haddr).wires.sup
        (trailFrom (artifact n [DJGate.xans, DJGate.hans]) (chainTrail n js))
    else _) = _
  rw [ite_eq_left (by simp [DJGate.located, addrWires])]
  exact congrArg (fun k => 1 + k)
    (Finset.sup_congr rfl fun w hw => trail_xans_hans_addr n (chainTrail n js) hw)

/-- The chain artifact never touches the scratch wire. -/
theorem chain_trail_scr (n : ℕ) (js : List (Fin n)) :
    trail (chainArtifact n js) DJWire.scr = 0 := by
  apply trail_of_not_mem
  rw [chain_wires]
  simp [addrWires]

/-- The depth of the chain artifact is at least the trail of its answer wire, and no wire
exceeds the larger of the answer wire and the final address layer. -/
theorem chain_depth_bounds (n : ℕ) (js : List (Fin n)) :
    chainTrail n js DJWire.ans + 2 ≤ depth (chainArtifact n js) ∧
    ∀ w ∈ wiresOf (chainArtifact n js),
      trail (chainArtifact n js) w ≤
        max (chainTrail n js DJWire.ans + 2) (1 + (addrWires n).sup (chainTrail n js)) := by
  refine ⟨?_, ?_⟩
  · calc chainTrail n js DJWire.ans + 2 = trail (chainArtifact n js) DJWire.ans :=
          (chain_trail_ans n js).symm
      _ ≤ depth (chainArtifact n js) := trail_le_depth _ _
  · intro w hw
    rw [chain_wires] at hw
    simp only [Finset.mem_union, Finset.mem_singleton] at hw
    rcases hw with hw' | rfl
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hw'
      rw [chain_trail_addr]; exact le_max_right _ _
    · rw [chain_trail_ans]; exact le_max_left _ _

/-- No address wire carries a chain trail longer than one plus the chain length. -/
theorem chain_addr_sup_le (n : ℕ) (js : List (Fin n)) :
    (addrWires n).sup (chainTrail n js) ≤ 1 + js.length :=
  Finset.sup_le_iff.mpr fun w hw' => by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hw'
    exact (chain_trail n js).2.2 v

/-- No wire of the chain artifact has trail longer than three plus the chain length. -/
theorem chain_depth_le (n : ℕ) (js : List (Fin n)) :
    depth (chainArtifact n js) ≤ js.length + 3 := by
  obtain ⟨-, hbound⟩ := chain_depth_bounds n js
  have h1 := (chain_trail n js).1
  have hsup := chain_addr_sup_le n js
  exact Finset.sup_le_iff.mpr fun w hw =>
    (hbound w hw).trans (max_le (by omega) (by omega))

/-- The empty chain has depth two, with the address layers and answer preparation on
disjoint wires. -/
theorem chain_depth_empty (n : ℕ) : depth (chainArtifact n []) = 2 := by
  obtain ⟨hge, hbound⟩ := chain_depth_bounds n []
  have h0 : chainTrail n [] DJWire.ans = 0 := chainTrail_nil_ans n
  have hsup := chain_addr_sup_le n []
  simp only [List.length_nil] at hsup
  apply le_antisymm
  · exact Finset.sup_le_iff.mpr fun w hw => (hbound w hw).trans (max_le (by omega) (by omega))
  · omega

/-- A nonempty chain has depth three plus its length. -/
theorem chain_depth_of_ne_nil (n : ℕ) (js : List (Fin n)) (hne : js ≠ []) :
    depth (chainArtifact n js) = js.length + 3 := by
  obtain ⟨hge, hbound⟩ := chain_depth_bounds n js
  have h1 : chainTrail n js DJWire.ans = 1 + js.length := (chain_trail n js).2.1 hne
  have hsup := chain_addr_sup_le n js
  apply le_antisymm
  · exact Finset.sup_le_iff.mpr fun w hw => (hbound w hw).trans (max_le (by omega) (by omega))
  · omega

/-- The source budget met exactly by the ledger of a nonempty chain artifact. -/
def chainBudget (n : ℕ) (js : List (Fin n)) : CostProfile where
  queries := some 0
  macroGates := some 0
  oneQ := some (2 * n + 2)
  twoQ := some js.length
  tCount := some 0
  depth := some (js.length + 3)
  width := some (n + 1)

/-- The chain artifact carries a public compilation certificate against its source budget. -/
theorem chain_cert (n : ℕ) (js : List (Fin n)) (hne : js ≠ []) :
    BudgetLe (ledgerOf (chainArtifact n js)) (chainBudget n js) := by
  obtain ⟨hq, hm, h1, h2, ht⟩ := chain_ledger n js
  have hd : (ledgerOf (chainArtifact n js)).depth = some (js.length + 3) := by
    simp only [ledgerOf, chain_depth_of_ne_nil n js hne]
  have hw : (ledgerOf (chainArtifact n js)).width = some (n + 1) := chain_width n js
  exact ⟨⟨0, hq, le_refl _⟩, ⟨0, hm, le_refl _⟩, ⟨_, h1, le_refl _⟩, ⟨_, h2, le_refl _⟩,
    ⟨_, ht, le_refl _⟩, ⟨_, hd, le_refl _⟩, ⟨_, hw, le_refl _⟩⟩

/-- A Toffoli occurrence leaves every elementary count of its artifact unmodeled. -/
theorem and_counts_unknown (n : ℕ) (a b : Fin n) :
    (ledgerOf (artifact n (djProgram n (andBlock n a b)))).oneQ = none ∧
      (ledgerOf (artifact n (djProgram n (andBlock n a b)))).twoQ = none ∧
      (ledgerOf (artifact n (djProgram n (andBlock n a b)))).tCount = none := by
  simp only [ledgerOf, andBlock, djProgram, artifact, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, gateSum_cons, DJGate.located, optAdd]
  exact ⟨trivial, trivial, trivial⟩

end Qatlib.Papers.QAlgorithms97.MainResults.CompiledOracle.DJArtifact
