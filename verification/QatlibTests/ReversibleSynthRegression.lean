module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Foundations.QueryWordCore.Circuit
public import Qatlib.Concepts.CostModels.Profile
public import Qatlib.Concepts.CostModels.Budget
public import Qatlib.Papers.QAlgorithms97.MainResults.DeutschJozsa
public import Qatlib.Concepts.GateArtifacts.Ledger
public import Qatlib.Concepts.GateArtifacts.ReversibleSynth

@[expose] public section

/-!
# Consumer regression for reversible synthesis and its Clifford+T ledger

An ordinary-module consumer of the reversible synthesis. It instantiates the majority of
three wires, a two-wire conjunction with a negated control, and a balanced oracle, checks
their reversible oracle blocks on concrete register states, and reads concrete T-counts,
one-qubit and two-qubit counts, gate counts, depth, and width off the compiled Clifford+T
artifacts, together with a compilation certificate against a concrete budget.
-/

namespace QatlibTests.ReversibleSynthRegression

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit (Run)
open Qatlib.Concepts.CostModels.Profile (CostProfile)
open Qatlib.Concepts.CostModels.Budget (BudgetLe CompileCert certQueryBound)
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates (reflectionCompile)
open Qatlib.Concepts.GateArtifacts.Ledger
open Qatlib.Concepts.GateArtifacts.ReversibleSynth
open Qatlib.Papers.QAlgorithms97.MainResults.DeutschJozsa (DJBalanced djBalanced_iff_counts)

local notation "Ket" => Qatlib.Foundations.PureStateMath.Ket

/-! ### The majority of three wires -/

/-- The majority of wires `0`, `1`, and `2`, written as the exclusive disjunction of the three
pairwise conjunctions. -/
def majExpr : BExpr 11 :=
  .xor (.xor (.and (.lit false 0) (.lit false 1)) (.and (.lit false 0) (.lit false 2)))
    (.and (.lit false 1) (.lit false 2))

/-- The six ancilla wires allocated to the three conjunctions; wire `3` receives the computed
value and wire `4` is the answer wire. -/
def majSupply : List (Fin 11) := [5, 6, 7, 8, 9, 10]

/-- The majority expression has three conjunctions, six positive literals, and needs six
ancilla wires. -/
theorem majExpr_counts :
    andNodes majExpr = 3 ∧ litNodes majExpr = 6 ∧ negLitNodes majExpr = 0 ∧ ancNeeded majExpr = 6 := by
  decide


/-- Wire `3` and the supply are fresh for the majority expression. -/
theorem majExpr_fresh : Fresh majExpr 3 majSupply := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem majExpr_supply : ancNeeded majExpr ≤ majSupply.length := by decide

/-- The synthesized reversible gate list has three Toffolis, six CNOTs, and no negated
control. -/
theorem majGate_counts :
    ccxCount (synth majExpr 3 majSupply) = 3 ∧ cxCount (synth majExpr 3 majSupply) = 6 ∧
      negCount (synth majExpr 3 majSupply) = 0 := by
  decide


/-- Three-bit inputs embedded into the eleven-wire register. -/
def lift3 (x : Fin 3 → Bool) : Reg 11 := fun i => if h : i.val < 3 then x ⟨i.val, h⟩ else false

/-- The expression evaluates to the majority of the three embedded bits. -/
theorem majExpr_eval (x : Fin 3 → Bool) :
    bval majExpr (lift3 x) = (x 0 && x 1 || x 0 && x 2 || x 1 && x 2) := by
  have h0 : lift3 x 0 = x 0 := rfl
  have h1 : lift3 x 1 = x 1 := rfl
  have h2 : lift3 x 2 = x 2 := rfl
  simp only [majExpr, bval]
  rw [h0, h1, h2]
  by_cases a : x 0 <;> by_cases b : x 1 <;> by_cases c : x 2 <;> simp [a, b, c]

/-- On the input with wires `1` and `2` set, the reversible oracle block of the majority flips
the answer wire `4` and returns every other wire, including all six ancilla wires, to its
initial state. -/
theorem maj_block_concrete :
    runGates (oracleBlock majExpr 3 4 majSupply) (fun i : Fin 11 => decide (i.val = 1 || i.val = 2)) =
      (fun i : Fin 11 => decide (i.val = 1 || i.val = 2 || i.val = 4)) := by
  rw [oracleBlock_run majExpr 3 4 majSupply majExpr_fresh majExpr_supply (by decide) (by decide)
    (by decide) _ (by decide) (by decide)]
  have hv : bval majExpr (fun i : Fin 11 => (decide (i.val = 1 || i.val = 2) : Bool)) = true := by
    decide
  funext i
  by_cases hi : i = 4
  · subst hi
    rw [oracleUpd, Function.update_self, hv]
    decide
  · rw [oracleUpd, Function.update_of_ne hi]
    have hne : (i.val : ℕ) ≠ 4 := fun h => hi (Fin.ext h)
    simp [hne]

/-- The Clifford+T ledger of the majority block: T-count `42`, fifty-four one-qubit gates,
and forty-nine CNOTs. -/
theorem maj_block_ledger :
    (ledgerOf ((compileBlock majExpr 3 4 majSupply).map CTGate.located)).tCount = some 42 ∧
    (ledgerOf ((compileBlock majExpr 3 4 majSupply).map CTGate.located)).oneQ = some 54 ∧
    (ledgerOf ((compileBlock majExpr 3 4 majSupply).map CTGate.located)).twoQ = some 49 := by
  obtain ⟨c, x, n⟩ := majGate_counts
  refine ⟨?_, ?_, ?_⟩
  · show gateSum (fun g : LocatedGate (Fin 11) => g.tCount)
      ((compileBlock majExpr 3 4 majSupply).map CTGate.located) = some 42
    rw [compileBlock_eq, blockWord_tCount, c]

  · show gateSum (fun g : LocatedGate (Fin 11) => g.oneQ)
      ((compileBlock majExpr 3 4 majSupply).map CTGate.located) = some 54
    rw [compileBlock_eq, blockWord_oneQ, c, n]

  · show gateSum (fun g : LocatedGate (Fin 11) => g.twoQ)
      ((compileBlock majExpr 3 4 majSupply).map CTGate.located) = some 49
    rw [compileBlock_eq, blockWord_twoQ, c, x]


/-- The majority block compiles to `103` Clifford+T gates, and its depth is at most that
number. -/
theorem maj_block_length_depth :
    (compileBlock majExpr 3 4 majSupply).length = 103 ∧
    (ledgerOf ((compileBlock majExpr 3 4 majSupply).map CTGate.located)).depth ≤ some 103 := by
  obtain ⟨c, x, n⟩ := majGate_counts
  refine ⟨?_, ?_⟩
  · rw [compileBlock_eq, blockWord_length, c, x, n]

  · show depth ((compileBlock majExpr 3 4 majSupply).map CTGate.located) ≤ 103
    refine le_trans (depth_le_length _) ?_
    rw [List.length_map, compileBlock_eq, blockWord_length, c, x, n]


/-- The majority block touches at most the eleven wires of its register. -/
theorem maj_block_width :
    (wiresOf ((compileBlock majExpr 3 4 majSupply).map CTGate.located)).card ≤ 11 := by
  calc (wiresOf ((compileBlock majExpr 3 4 majSupply).map CTGate.located)).card
      ≤ Fintype.card (Fin 11) := Finset.card_le_univ _
    _ = 11 := Fintype.card_fin _

/-- The source budget met exactly by the ledger of the majority block. -/
def majBudget : CostProfile where
  queries := some 0
  macroGates := some 0
  oneQ := some 54
  twoQ := some 49
  tCount := some 42
  depth := some 103
  width := some 11

/-- The ledger of the majority block fits its source budget. -/
theorem maj_block_cert :
    BudgetLe (ledgerOf ((compileBlock majExpr 3 4 majSupply).map CTGate.located)) majBudget := by
  obtain ⟨ht, h1, h2⟩ := maj_block_ledger
  obtain ⟨-, hd⟩ := maj_block_length_depth
  refine ⟨⟨0, rfl, le_refl _⟩, ⟨0, rfl, le_refl _⟩, ⟨_, h1, le_refl _⟩, ⟨_, h2, le_refl _⟩,
    ⟨_, ht, le_refl _⟩, ⟨_, rfl, hd⟩, ⟨_, rfl, maj_block_width⟩⟩

/-- The compilation certificate of the majority block. -/
def majCert : CompileCert (fun q : Artifact (Fin 11) => ledgerOf q) majBudget :=
  ⟨(compileBlock majExpr 3 4 majSupply).map CTGate.located, maj_block_cert⟩

/-- The public certificate yields the measured zero-query bound read off the artifact. -/
theorem maj_cert_queries :
    ∃ a, (ledgerOf majCert.out).queries = some a ∧ a ≤ 0 :=
  certQueryBound majCert rfl

/-- For every assignment to the input bits and answer wire with a clean workspace, the full
Clifford+T majority oracle performs the XOR update on basis kets. -/
theorem maj_compiled_block_run (y : Reg 11) (hout : y 3 = false)
    (hzero : ∀ w ∈ majSupply, y w = false) :
    Run (1 : Matrix (Reg 11) (Reg 11) ℂ)
      (reflectionCompile ((compileBlock majExpr 3 4 majSupply).map toRefl)) (Ket y) =
      Ket (oracleUpd majExpr 4 y) :=
  compileBlock_run _ _ _ _ majExpr_fresh majExpr_supply (by decide) (by decide)
    (by decide) y hout hzero

/-- The full majority circuit flips the answer and restores every other wire on a concrete
input with two true bits. -/
theorem maj_compiled_block_concrete :
    Run (1 : Matrix (Reg 11) (Reg 11) ℂ)
      (reflectionCompile ((compileBlock majExpr 3 4 majSupply).map toRefl))
      (Ket (fun i : Fin 11 => decide (i.val = 1 || i.val = 2))) =
      Ket (fun i : Fin 11 => decide (i.val = 1 || i.val = 2 || i.val = 4)) := by
  rw [maj_compiled_block_run _ (by decide) (by decide), ← oracleBlock_run _ _ _ _
    majExpr_fresh majExpr_supply (by decide) (by decide) (by decide) _ (by decide) (by decide),
    maj_block_concrete]

/-! ### The two-wire conjunction with a negated control -/

/-- The conjunction of wire `0` and the negation of wire `1`. -/
def andNotExpr : BExpr 6 := .and (.lit false 0) (.lit true 1)

/-- Two ancilla wires for the conjunction; wire `2` receives the value and wire `3` is the
answer wire. -/
def andNotSupply : List (Fin 6) := [4, 5]

/-- The conjunction uses two literal leaves and requires two ancillary wires. -/
theorem andNotExpr_counts :
    andNodes andNotExpr = 1 ∧ litNodes andNotExpr = 2 ∧ negLitNodes andNotExpr = 1 ∧
      ancNeeded andNotExpr = 2 := by
  decide


/-- The supplied wires and output satisfy freshness for the conjunction. -/
theorem andNotExpr_fresh : Fresh andNotExpr 2 andNotSupply := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The supply has enough wires for both operands. -/
theorem andNotExpr_supply : ancNeeded andNotExpr ≤ andNotSupply.length := by decide

/-- The synthesized list has one Toffoli, two CNOTs, and one negated control. -/
theorem andNotGate_counts :
    ccxCount (synth andNotExpr 2 andNotSupply) = 1 ∧ cxCount (synth andNotExpr 2 andNotSupply) = 2 ∧
      negCount (synth andNotExpr 2 andNotSupply) = 1 := by
  decide

/-- Two-bit inputs embedded into the six-wire register. -/
def lift2 (x : Fin 2 → Bool) : Reg 6 := fun i => if h : i.val < 2 then x ⟨i.val, h⟩ else false

/-- The expression evaluates to `x₀ ∧ ¬x₁`. -/
theorem andNotExpr_eval (x : Fin 2 → Bool) :
    bval andNotExpr (lift2 x) = (x 0 && !x 1) := by
  have h0 : lift2 x 0 = x 0 := rfl
  have h1 : lift2 x 1 = x 1 := rfl
  simp only [andNotExpr, bval]
  rw [h0, h1]
  by_cases a : x 0 <;> by_cases b : x 1 <;> simp [a, b]

/-- The ledger of the block: one Toffoli per pass gives T-count `14`; the negated control
costs two Pauli X gates per pass, so there are twenty-two one-qubit gates, and the two literal
CNOTs plus the six Toffoli CNOTs per pass with one copy CNOT give seventeen two-qubit gates. -/
theorem andNot_block_ledger :
    (ledgerOf ((compileBlock andNotExpr 2 3 andNotSupply).map CTGate.located)).tCount = some 14 ∧
    (ledgerOf ((compileBlock andNotExpr 2 3 andNotSupply).map CTGate.located)).oneQ = some 22 ∧
    (ledgerOf ((compileBlock andNotExpr 2 3 andNotSupply).map CTGate.located)).twoQ = some 17 := by
  obtain ⟨c, x, n⟩ := andNotGate_counts
  refine ⟨?_, ?_, ?_⟩
  · show gateSum (fun g : LocatedGate (Fin 6) => g.tCount)
      ((compileBlock andNotExpr 2 3 andNotSupply).map CTGate.located) = some 14
    rw [compileBlock_eq, blockWord_tCount, c]

  · show gateSum (fun g : LocatedGate (Fin 6) => g.oneQ)
      ((compileBlock andNotExpr 2 3 andNotSupply).map CTGate.located) = some 22
    rw [compileBlock_eq, blockWord_oneQ, c, n]

  · show gateSum (fun g : LocatedGate (Fin 6) => g.twoQ)
      ((compileBlock andNotExpr 2 3 andNotSupply).map CTGate.located) = some 17
    rw [compileBlock_eq, blockWord_twoQ, c, x]


/-- On the input `x₀ = 1`, `x₁ = 0`, the block flips the answer wire `3`; on the input
`x₀ = 1`, `x₁ = 1` it leaves the answer wire unchanged and still returns the ancilla wires. -/
theorem andNot_block_concrete :
    runGates (oracleBlock andNotExpr 2 3 andNotSupply) (fun i : Fin 6 => decide (i.val = 0)) =
      (fun i : Fin 6 => decide (i.val = 0 || i.val = 3)) ∧
    runGates (oracleBlock andNotExpr 2 3 andNotSupply) (fun i : Fin 6 => decide (i.val = 0 || i.val = 1)) =
      (fun i : Fin 6 => decide (i.val = 0 || i.val = 1)) := by
  have h1 : bval andNotExpr (fun i : Fin 6 => (decide (i.val = 0) : Bool)) = true := by decide
  have h2 : bval andNotExpr (fun i : Fin 6 => (decide (i.val = 0 || i.val = 1) : Bool)) = false := by
    decide
  constructor
  · rw [oracleBlock_run andNotExpr 2 3 andNotSupply andNotExpr_fresh andNotExpr_supply (by decide)
      (by decide) (by decide) _ (by decide) (by decide)]
    funext i
    by_cases hi : i = 3
    · subst hi
      rw [oracleUpd, Function.update_self, h1]
      decide
    · rw [oracleUpd, Function.update_of_ne hi]
      have hne : (i.val : ℕ) ≠ 3 := fun h => hi (Fin.ext h)
      simp [hne]
  · rw [oracleBlock_run andNotExpr 2 3 andNotSupply andNotExpr_fresh andNotExpr_supply (by decide)
      (by decide) (by decide) _ (by decide) (by decide)]
    funext i
    by_cases hi : i = 3
    · subst hi
      rw [oracleUpd, Function.update_self, h2]
      decide
    · rw [oracleUpd, Function.update_of_ne hi]

/-! ### A balanced oracle with one Toffoli -/

/-- The balanced oracle `x₀ ⊕ (x₁ ∧ x₂)` on a seven-wire register with output wire `3`, answer
wire `4`, and two ancilla wires. -/
def balExpr : BExpr 7 := .xor (.lit false 0) (.and (.lit false 1) (.lit false 2))

def balSupply : List (Fin 7) := [5, 6]

theorem balExpr_fresh : Fresh balExpr 3 balSupply := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem balExpr_supply : ancNeeded balExpr ≤ balSupply.length := by decide

/-- The oracle is balanced: exactly half of the eight inputs are mapped to true. -/
theorem balExpr_balanced : DJBalanced (fun x : Fin 3 → Bool => x 0 ^^ (x 1 && x 2)) := by
  rw [djBalanced_iff_counts]
  have hcard : (Finset.univ.filter (fun x : Reg 3 => x 0 ^^ (x 1 && x 2))).card = 4 := by decide
  rw [hcard]
  norm_num

/-- Three-bit inputs embedded into the seven-wire register. -/
def lift3_7 (x : Fin 3 → Bool) : Reg 7 := fun i => if h : i.val < 3 then x ⟨i.val, h⟩ else false

/-- The expression evaluates to `x₀ ⊕ (x₁ ∧ x₂)`. -/
theorem balExpr_eval (x : Fin 3 → Bool) :
    bval balExpr (lift3_7 x) = (x 0 ^^ (x 1 && x 2)) := by
  have h0 : lift3_7 x 0 = x 0 := rfl
  have h1 : lift3_7 x 1 = x 1 := rfl
  have h2 : lift3_7 x 2 = x 2 := rfl
  simp only [balExpr, bval]
  rw [h0, h1, h2]
  by_cases a : x 0 <;> by_cases b : x 1 <;> by_cases c : x 2 <;> simp [a, b, c]

/-- The balanced oracle block has one Toffoli and T-count `14`. -/
theorem bal_block_tCount :
    ccxCount (synth balExpr 3 balSupply) = 1 ∧
    (ledgerOf ((compileBlock balExpr 3 4 balSupply).map CTGate.located)).tCount = some 14 := by
  have hc : ccxCount (synth balExpr 3 balSupply) = 1 := by decide
  refine ⟨hc, ?_⟩
  show gateSum (fun g : LocatedGate (Fin 7) => g.tCount)
    ((compileBlock balExpr 3 4 balSupply).map CTGate.located) = some 14
  rw [compileBlock_eq, blockWord_tCount, hc]


/-! ### The Toffoli word and the axiom audit -/

/-- One Toffoli word carries T-count seven, nine one-qubit gates, and six CNOTs. -/
theorem toffoli_ledger :
    gateSum (fun g : LocatedGate (Fin 11) => g.oneQ) ((toffoliCT 0 1 3).map CTGate.located) =
      some 9 ∧
    gateSum (fun g : LocatedGate (Fin 11) => g.twoQ) ((toffoliCT 0 1 3).map CTGate.located) =
      some 6 ∧
    gateSum (fun g : LocatedGate (Fin 11) => g.tCount) ((toffoliCT 0 1 3).map CTGate.located) =
      some 7 :=
  toffoliCT_ledger 0 1 3

/-- Depth never exceeds the gate count. -/
theorem depth_le_length_check (p : Artifact (Fin 11)) : depth p ≤ p.length :=
  depth_le_length p

#print axioms maj_block_ledger
#print axioms maj_block_cert
#print axioms maj_compiled_block_run
#print axioms andNot_block_ledger
#print axioms bal_block_tCount
#print axioms compileBlock_run
#print axioms oracleBlock_run
#print axioms synth_run
#print axioms toffoliCT_ledger
#print axioms blockWord_tCount

end QatlibTests.ReversibleSynthRegression
