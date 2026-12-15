/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates
public import Qatlib.Concepts.Execution.Cost.CostModels.Profile
public import Qatlib.Concepts.Execution.Cost.CostModels.Budget
public import Qatlib.Concepts.Circuit.Synthesis.GateArtifacts.Ledger

@[expose] public section

/-!
# Reversible synthesis of Boolean expressions and its Clifford+T ledger

A Boolean expression over the wires of an `N`-wire register is synthesized into a list of
reversible gates, CNOTs whose control wire is XORed with a polarity bit and Toffolis, that XOR
its value into a target wire. A conjunction computes each operand into a fresh ancilla wire
and combines the two by a Toffoli; an exclusive disjunction XORs both operands into the target
directly, and ancilla wires are allocated from the front of a supply list. The synthesized list
is legal, leaves every wire that is neither the target nor an allocated supply wire unchanged,
and XORs the value of the expression into its target. Compute, copy, uncompute then gives the
XOR oracle: the answer wire is flipped by the value and every other wire, including all ancilla
wires, returns to its initial state.

Every reversible gate is compiled into Clifford+T: a Toffoli by the public fifteen-gate exact
word `Qatlib.Concepts.GateVocabulary.LocalReflectionGates.toffoliLocalSteps` (four T, three T†,
two Hadamards, six CNOTs), and a polarity bit by Pauli X conjugation. The emitted block has
T-count `14` per forward Toffoli, exact one-qubit and two-qubit counts, and depth at most its
gate count. The compiled block realizes the XOR action of [CleveEtAl1998], Eq. (3.3), on basis
kets with initially zero output and ancilla wires.

## Main statements

* `synth_legal`, `synth_targets`, `synth_targets_take`: legality and targets of a synthesized
  list.
* `synth_run`: running a synthesized list XORs the value of the expression into its target.
* `synth_frame`, `synth_frame_take`: wires outside the target and the supply, respectively the
  allocated supply, are left unchanged.
* `oracleBlock_run`: the compute–copy–uncompute block is the XOR oracle update.
* `toffoliCT_ledger`, `compileGate_ledger`, `compiled_ledger`: the Clifford+T ledger of a
  Toffoli word and of a compiled reversible gate list.
* `compiled_length`, `blockWord_length`: the gate counts of a compiled list and block.
* `blockWord_tCount`, `blockWord_oneQ`, `blockWord_twoQ`: the ledger of a compiled block in
  terms of the Toffoli, CNOT, and negated-control counts of its reversible gate list.
* `compileGate_run`, `compiled_run`: a compiled legal reversible list realizes its register
  update on basis kets.
* `compileBlock_run`: the full Clifford+T block realizes the clean XOR oracle on basis kets.

## Boundary

The construction gives each operand of a conjunction a separate ancilla and uses the exact
Toffoli word. The ledger counts the emitted gates in terms of the reversible list, with an
upper bound on depth. The input is a Boolean expression and the semantics is stated on basis
kets. Measurement and approximate synthesis are outside this scope.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
local notation "Ket" => Qatlib.Foundations.PureStateMath.Ket
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CostModels.Profile (CostProfile optAdd optAddAssoc)
open Qatlib.Concepts.CostModels.Budget (BudgetLe)
open Qatlib.Concepts.GateArtifacts.Ledger

namespace Qatlib.Concepts.GateArtifacts.ReversibleSynth

variable {N : ℕ}

/-! ## Boolean expressions over register wires -/

/-- A Boolean expression over the wires of an `N`-wire register: the constant false, a wire
XORed with a polarity bit, a conjunction, and an exclusive disjunction. -/
inductive BExpr (N : ℕ) where
  /-- The constant false. -/
  | fls : BExpr N
  /-- Wire `w`, negated when `b` is true. -/
  | lit (b : Bool) (w : Fin N) : BExpr N
  /-- Conjunction. -/
  | and (e₁ e₂ : BExpr N) : BExpr N
  /-- Exclusive disjunction. -/
  | xor (e₁ e₂ : BExpr N) : BExpr N

/-- The value of an expression on a register state. -/
def bval : BExpr N → Reg N → Bool
  | .fls, _ => false
  | .lit b w, x => b ^^ x w
  | .and e₁ e₂, x => bval e₁ x && bval e₂ x
  | .xor e₁ e₂, x => bval e₁ x ^^ bval e₂ x

/-- The wires an expression reads. -/
def readWires : BExpr N → Finset (Fin N)
  | .fls => ∅
  | .lit _ w => {w}
  | .and e₁ e₂ => readWires e₁ ∪ readWires e₂
  | .xor e₁ e₂ => readWires e₁ ∪ readWires e₂

/-- The value of an expression depends only on the wires it reads. -/
theorem bval_congr (e : BExpr N) {x y : Reg N} (h : ∀ w ∈ readWires e, x w = y w) :
    bval e x = bval e y := by
  induction e with
  | fls => rfl
  | lit b w => exact congrArg (fun v => b ^^ v) (h w (by simp [readWires]))
  | and e₁ e₂ ih₁ ih₂ =>
      simp only [bval]
      rw [ih₁ (fun w hw => h w (by simp [readWires, hw])),
        ih₂ (fun w hw => h w (by simp [readWires, hw]))]
  | xor e₁ e₂ ih₁ ih₂ =>
      simp only [bval]
      rw [ih₁ (fun w hw => h w (by simp [readWires, hw])),
        ih₂ (fun w hw => h w (by simp [readWires, hw]))]

/-- The number of conjunction nodes of an expression. -/
def andNodes : BExpr N → ℕ
  | .fls => 0
  | .lit _ _ => 0
  | .and e₁ e₂ => andNodes e₁ + andNodes e₂ + 1
  | .xor e₁ e₂ => andNodes e₁ + andNodes e₂

/-- The number of literal nodes of an expression. -/
def litNodes : BExpr N → ℕ
  | .fls => 0
  | .lit _ _ => 1
  | .and e₁ e₂ => litNodes e₁ + litNodes e₂
  | .xor e₁ e₂ => litNodes e₁ + litNodes e₂

/-- The number of negated literal nodes of an expression. -/
def negLitNodes : BExpr N → ℕ
  | .fls => 0
  | .lit true _ => 1
  | .lit false _ => 0
  | .and e₁ e₂ => negLitNodes e₁ + negLitNodes e₂
  | .xor e₁ e₂ => negLitNodes e₁ + negLitNodes e₂

/-- The number of ancilla wires the synthesis of an expression allocates: a conjunction
computes each operand into a wire of its own, in addition to the operands' allocations. -/
def ancNeeded : BExpr N → ℕ
  | .fls => 0
  | .lit _ _ => 0
  | .and e₁ e₂ => 2 + ancNeeded e₁ + ancNeeded e₂
  | .xor e₁ e₂ => ancNeeded e₁ + ancNeeded e₂

/-! ## Reversible gates on a register -/

/-- A reversible gate: a controlled-NOT whose control wire is XORed with a polarity bit, or a
Toffoli with two wire controls. Every gate flips its target wire. -/
inductive RGate (N : ℕ) where
  /-- Flip `t` when wire `w` differs from `b`. -/
  | cx (b : Bool) (w t : Fin N) : RGate N
  /-- Flip `t` when wires `w₁` and `w₂` both carry true. -/
  | ccx (w₁ w₂ t : Fin N) : RGate N

/-- The target wire a gate flips. -/
def RGate.target : RGate N → Fin N
  | .cx _ _ t => t
  | .ccx _ _ t => t

/-- The wires a gate reads. -/
def RGate.ctrls : RGate N → Finset (Fin N)
  | .cx _ w _ => {w}
  | .ccx w₁ w₂ _ => {w₁, w₂}

/-- The condition under which a gate flips its target. -/
def RGate.cond : RGate N → Reg N → Bool
  | .cx b w _, x => b ^^ x w
  | .ccx w₁ w₂ _, x => x w₁ && x w₂

/-- The register update of a gate: the target is XORed with the gate's condition. -/
def gateUpd : RGate N → Reg N → Reg N
  | .cx b w t, x => Function.update x t (x t ^^ (b ^^ x w))
  | .ccx w₁ w₂ t, x => Function.update x t (x t ^^ (x w₁ && x w₂))

/-- Run a list of reversible gates, the first gate first. -/
def runGates : List (RGate N) → Reg N → Reg N
  | [], x => x
  | g :: gs, x => runGates gs (gateUpd g x)

/-- A gate is legal when its target differs from every control and its controls differ. -/
def GateLegal : RGate N → Prop
  | .cx _ w t => w ≠ t
  | .ccx w₁ w₂ t => w₁ ≠ w₂ ∧ w₁ ≠ t ∧ w₂ ≠ t

/-- Every gate of the list is legal. -/
def GatesLegal (gs : List (RGate N)) : Prop := ∀ g ∈ gs, GateLegal g

/-- The register update of a gate rewrites its target with the XOR of the gate's condition. -/
theorem gateUpd_eq (g : RGate N) (x : Reg N) :
    gateUpd g x = Function.update x g.target (x g.target ^^ g.cond x) := by
  cases g <;> rfl

/-- A gate XORs its condition into its target. -/
theorem gateUpd_target (g : RGate N) (x : Reg N) :
    gateUpd g x g.target = (x g.target ^^ g.cond x) := by
  rw [gateUpd_eq]
  exact Function.update_self _ _ _

/-- A gate leaves every other wire unchanged. -/
theorem gateUpd_of_ne (g : RGate N) (x : Reg N) {v : Fin N} (hv : v ≠ g.target) :
    gateUpd g x v = x v := by
  rw [gateUpd_eq, Function.update_of_ne hv]

/-- The condition of a gate depends only on the wires it reads. -/
theorem cond_congr (g : RGate N) {x y : Reg N} (h : ∀ w ∈ g.ctrls, x w = y w) :
    g.cond x = g.cond y := by
  cases g with
  | cx b w t =>
      show (b ^^ x w) = (b ^^ y w)
      exact congrArg (fun v => b ^^ v) (h w (by simp [RGate.ctrls]))
  | ccx w₁ w₂ t =>
      show (x w₁ && x w₂) = (y w₁ && y w₂)
      rw [h w₁ (by simp [RGate.ctrls]), h w₂ (by simp [RGate.ctrls])]

/-- A legal gate reads no wire it flips. -/
theorem ctrls_ne_target (g : RGate N) (hg : GateLegal g) {w : Fin N} (hw : w ∈ g.ctrls) :
    w ≠ g.target := by
  cases g with
  | cx b w t =>
      simp only [RGate.ctrls, Finset.mem_singleton] at hw
      subst hw
      simp only [RGate.target]
      exact hg
  | ccx w₁ w₂ t =>
      simp only [RGate.ctrls, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · simp only [RGate.target]; exact hg.2.1
      · simp only [RGate.target]; exact hg.2.2

/-- A legal gate is an involution. -/
theorem gateUpd_involutive (g : RGate N) (hg : GateLegal g) (x : Reg N) :
    gateUpd g (gateUpd g x) = x := by
  ext v
  by_cases hv : v = g.target
  · subst hv
    rw [gateUpd_target, gateUpd_target,
      cond_congr g (x := gateUpd g x) (y := x)
        (fun w hw => gateUpd_of_ne g x (ctrls_ne_target g hg hw))]
    simp
  · rw [gateUpd_of_ne _ _ hv, gateUpd_of_ne _ _ hv]

/-- The empty list leaves the register unchanged. -/
theorem runGates_nil (x : Reg N) : runGates [] x = x := rfl

/-- Running one more gate applies it first. -/
theorem runGates_cons (g : RGate N) (gs : List (RGate N)) (x : Reg N) :
    runGates (g :: gs) x = runGates gs (gateUpd g x) := rfl

/-- Running an appended list runs its first part, then its second. -/
theorem runGates_append (p q : List (RGate N)) (x : Reg N) :
    runGates (p ++ q) x = runGates q (runGates p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons g p ih => rw [List.cons_append, runGates_cons, runGates_cons, ih _]

/-- A wire no gate targets is left unchanged. -/
theorem runGates_frame (gs : List (RGate N)) (x : Reg N) {v : Fin N}
    (hv : ∀ g ∈ gs, v ≠ g.target) : runGates gs x v = x v := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
      rw [runGates_cons, ih _ (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg')),
        gateUpd_of_ne g x (hv g List.mem_cons_self)]

/-- Running a legal list backwards undoes it. -/
theorem runGates_involutive (gs : List (RGate N)) (hg : GatesLegal gs) (x : Reg N) :
    runGates gs.reverse (runGates gs x) = x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
      rw [List.reverse_cons, runGates_append]
      simp only [runGates_cons]
      rw [ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) _, runGates_nil]
      exact gateUpd_involutive g (hg g List.mem_cons_self) x

/-- A concatenated list is legal exactly when both parts are. -/
theorem GatesLegal_append (p q : List (RGate N)) :
    GatesLegal (p ++ q) ↔ GatesLegal p ∧ GatesLegal q := by
  simp only [GatesLegal, List.mem_append, or_imp, forall_and]

/-- Changing a wire a gate neither reads nor targets commutes with the gate. -/
theorem gateUpd_update (g : RGate N) (x : Reg N) {u : Fin N} {c : Bool}
    (hu1 : u ≠ g.target) (hu2 : u ∉ g.ctrls) :
    gateUpd g (Function.update x u c) = Function.update (gateUpd g x) u c := by
  rw [gateUpd_eq, gateUpd_eq,
    cond_congr g (x := Function.update x u c) (y := x)
      (fun w hw => Function.update_of_ne (a := w) (a' := u)
        (fun hc => by subst hc; exact hu2 hw) c x),
    Function.update_of_ne hu1.symm]
  ext z
  by_cases hz : z = g.target
  · rw [hz]
    simp only [Function.update_self, Function.update_of_ne hu1.symm]
  · by_cases hzu : z = u
    · rw [hzu, Function.update_self, Function.update_of_ne hu1, Function.update_self]
    · simp only [Function.update_of_ne hzu, Function.update_of_ne hz]

/-- Changing a wire no gate reads or targets commutes with running the list. -/
theorem runGates_update (gs : List (RGate N)) (x : Reg N) {v : Fin N} {c : Bool}
    (hv : ∀ g ∈ gs, v ≠ g.target ∧ v ∉ g.ctrls) :
    runGates gs (Function.update x v c) = Function.update (runGates gs x) v c := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
      rw [runGates_cons, runGates_cons, ← ih _ (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg')),
        gateUpd_update g x (hv g List.mem_cons_self).1 (hv g List.mem_cons_self).2]

/-! ## Synthesis -/

/-- Synthesize an expression into reversible gates that XOR its value into the target wire
`t`, allocating ancilla wires from the front of the supply `ws`. A conjunction computes each
operand into its own fresh wire and combines them by a Toffoli; an exclusive disjunction XORs
both operands into the target directly. When the supply is shorter than `ancNeeded e`, the
gates of the nodes it cannot supply are omitted. -/
def synth : (e : BExpr N) → (t : Fin N) → (ws : List (Fin N)) → List (RGate N)
  | .fls, _, _ => []
  | .lit b w, t, _ => [.cx b w t]
  | .and e₁ e₂, t, w₁ :: w₂ :: ws =>
      synth e₁ w₁ ws ++ synth e₂ w₂ (ws.drop (ancNeeded e₁)) ++ [.ccx w₁ w₂ t]
  | .xor e₁ e₂, t, ws => synth e₁ t ws ++ synth e₂ t (ws.drop (ancNeeded e₁))
  | _, _, _ => []

/-- The target wire and the supply wires are fresh for an expression: the supply lists each
wire once, the target is not a supply wire, and the expression reads neither. -/
structure Fresh (e : BExpr N) (t : Fin N) (ws : List (Fin N)) : Prop where
  /-- The supply lists each wire at most once. -/
  nodup : ws.Nodup
  /-- The target is not a supply wire. -/
  target_not_mem : t ∉ ws
  /-- The expression does not read the target wire. -/
  read_ne_target : ∀ w ∈ readWires e, w ≠ t
  /-- The expression reads no supply wire. -/
  read_not_mem : ∀ w ∈ readWires e, w ∉ ws

/-- The left operand of a conjunction is fresh for the same target and supply. -/
theorem Fresh.andLeft {e₁ e₂ : BExpr N} {t : Fin N} {ws : List (Fin N)}
    (h : Fresh (.and e₁ e₂) t ws) : Fresh e₁ t ws :=
  ⟨h.nodup, h.target_not_mem, fun w hw => h.read_ne_target w (by simp [readWires, hw]),
    fun w hw => h.read_not_mem w (by simp [readWires, hw])⟩

/-- The right operand of a conjunction is fresh for the same target and supply. -/
theorem Fresh.andRight {e₁ e₂ : BExpr N} {t : Fin N} {ws : List (Fin N)}
    (h : Fresh (.and e₁ e₂) t ws) : Fresh e₂ t ws :=
  ⟨h.nodup, h.target_not_mem, fun w hw => h.read_ne_target w (by simp [readWires, hw]),
    fun w hw => h.read_not_mem w (by simp [readWires, hw])⟩

/-- The left operand of an exclusive disjunction is fresh for the same target and supply. -/
theorem Fresh.xorLeft {e₁ e₂ : BExpr N} {t : Fin N} {ws : List (Fin N)}
    (h : Fresh (.xor e₁ e₂) t ws) : Fresh e₁ t ws :=
  ⟨h.nodup, h.target_not_mem, fun w hw => h.read_ne_target w (by simp [readWires, hw]),
    fun w hw => h.read_not_mem w (by simp [readWires, hw])⟩

/-- The right operand of an exclusive disjunction is fresh for the same target and supply. -/
theorem Fresh.xorRight {e₁ e₂ : BExpr N} {t : Fin N} {ws : List (Fin N)}
    (h : Fresh (.xor e₁ e₂) t ws) : Fresh e₂ t ws :=
  ⟨h.nodup, h.target_not_mem, fun w hw => h.read_ne_target w (by simp [readWires, hw]),
    fun w hw => h.read_not_mem w (by simp [readWires, hw])⟩

/-- Dropping the first supply wire keeps the remaining ones fresh. -/
theorem Fresh.tail {e : BExpr N} {t w : Fin N} {ws : List (Fin N)} (h : Fresh e t (w :: ws)) :
    Fresh e t ws :=
  ⟨h.nodup.tail, fun hc => h.target_not_mem (List.mem_cons_of_mem _ hc),
    fun w' hw' => h.read_ne_target w' hw',
    fun w' hw' hc => h.read_not_mem w' hw' (List.mem_cons_of_mem _ hc)⟩

/-- The first supply wire is a fresh target for the remaining supply. -/
theorem Fresh.head {e : BExpr N} {t w : Fin N} {ws : List (Fin N)} (h : Fresh e t (w :: ws)) :
    Fresh e w ws :=
  ⟨h.nodup.tail, (List.nodup_cons.mp h.nodup).1,
    fun w' hw' hc => h.read_not_mem w' hw' (by simp [hc]),
    fun w' hw' hc => h.read_not_mem w' hw' (List.mem_cons_of_mem _ hc)⟩

/-- Dropping a prefix of the supply keeps the rest fresh. -/
theorem Fresh.drop {e : BExpr N} {t : Fin N} {ws : List (Fin N)} (k : ℕ) (h : Fresh e t ws) :
    Fresh e t (ws.drop k) :=
  ⟨(List.drop_sublist k ws).nodup h.nodup,
    fun hc => h.target_not_mem (List.Sublist.mem hc (List.drop_sublist k ws)),
    fun w' hw' => h.read_ne_target w' hw',
    fun w' hw' hc => h.read_not_mem w' hw' (List.Sublist.mem hc (List.drop_sublist k ws))⟩

/-- Every gate of a synthesized list targets the target wire or a supply wire. -/
theorem synth_targets (e : BExpr N) (t : Fin N) (ws : List (Fin N)) :
    ∀ g ∈ synth e t ws, g.target = t ∨ g.target ∈ ws := by
  induction e generalizing t ws with
  | fls => simp [synth]
  | lit b w => simp [synth, RGate.target]
  | and e₁ e₂ ih₁ ih₂ =>
      cases ws with
      | nil => simp [synth]
      | cons w₁ ws₁ =>
          cases ws₁ with
          | nil => simp [synth]
          | cons w₂ ws₂ =>
              intro g hg
              simp only [synth] at hg
              rcases List.mem_append.mp hg with hg | hg
              · rcases List.mem_append.mp hg with hg | hg
                · rcases ih₁ w₁ ws₂ g hg with rfl | h
                  · exact Or.inr (by simp)
                  · exact Or.inr (by simp [h])
                · rcases ih₂ w₂ _ g hg with rfl | h
                  · exact Or.inr (by simp)
                  · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.Sublist.mem h (List.drop_sublist _ _))))
              · rcases List.mem_singleton.mp hg with rfl
                exact Or.inl rfl
  | xor e₁ e₂ ih₁ ih₂ =>
      intro g hg
      simp only [synth] at hg
      rcases List.mem_append.mp hg with hg | hg
      · rcases ih₁ t ws g hg with rfl | h
        · exact Or.inl rfl
        · exact Or.inr h
      · rcases ih₂ t _ g hg with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (List.Sublist.mem h (List.drop_sublist _ _))

/-- Every wire a synthesized gate reads is read by the expression or is a supply wire. -/
theorem synth_ctrls (e : BExpr N) (t : Fin N) (ws : List (Fin N)) :
    ∀ g ∈ synth e t ws, ∀ w ∈ g.ctrls, w ∈ readWires e ∨ w ∈ ws := by
  induction e generalizing t ws with
  | fls => simp [synth]
  | lit b v =>
      intro g hg w hw
      simp only [synth] at hg
      rcases List.mem_singleton.mp hg with rfl
      simp only [RGate.ctrls, Finset.mem_singleton] at hw
      subst hw
      exact Or.inl (by simp [readWires])
  | and e₁ e₂ ih₁ ih₂ =>
      cases ws with
      | nil => simp [synth]
      | cons w₁ ws₁ =>
          cases ws₁ with
          | nil => simp [synth]
          | cons w₂ ws₂ =>
              intro g hg w hw
              simp only [synth] at hg
              rcases List.mem_append.mp hg with hg | hg
              · rcases List.mem_append.mp hg with hg | hg
                · rcases ih₁ w₁ ws₂ g hg w hw with h | h
                  · exact Or.inl (by simp [readWires, h])
                  · exact Or.inr (by simp [h])
                · rcases ih₂ w₂ _ g hg w hw with h | h
                  · exact Or.inl (by simp [readWires, h])
                  · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.Sublist.mem h (List.drop_sublist _ _))))
              · rcases List.mem_singleton.mp hg with rfl
                simp only [RGate.ctrls, Finset.mem_insert, Finset.mem_singleton] at hw
                exact Or.elim hw (fun h => Or.inr (by simp [h])) (fun h => Or.inr (by simp [h]))
  | xor e₁ e₂ ih₁ ih₂ =>
      intro g hg w hw
      simp only [synth] at hg
      rcases List.mem_append.mp hg with hg | hg
      · rcases ih₁ t ws g hg w hw with h | h
        · exact Or.inl (by simp [readWires, h])
        · exact Or.inr h
      · rcases ih₂ t _ g hg w hw with h | h
        · exact Or.inl (by simp [readWires, h])
        · exact Or.inr (List.Sublist.mem h (List.drop_sublist _ _))

/-- A wire that is neither the target nor a supply wire is left unchanged by the synthesis. -/
theorem synth_frame (e : BExpr N) (t : Fin N) (ws : List (Fin N)) (x : Reg N) {v : Fin N}
    (hv : v ≠ t ∧ v ∉ ws) : runGates (synth e t ws) x v = x v :=
  runGates_frame _ x fun g hg =>
    (synth_targets e t ws g hg).elim (fun h h' => hv.1 (h'.trans h))
      (fun h h' => hv.2 (by rw [h']; exact h))

/-- A wire that is read by the expression is not a supply wire and differs from the target. -/
theorem read_ne_supply {e : BExpr N} {t : Fin N} {ws : List (Fin N)} (h : Fresh e t ws)
    {w : Fin N} (hw : w ∈ readWires e) : w ≠ t ∧ w ∉ ws :=
  ⟨h.read_ne_target w hw, h.read_not_mem w hw⟩

/-- A synthesized list is legal. -/
theorem synth_legal (e : BExpr N) (t : Fin N) (ws : List (Fin N)) (hf : Fresh e t ws)
    (hl : ancNeeded e ≤ ws.length) : GatesLegal (synth e t ws) := by
  induction e generalizing t ws with
  | fls => simp [synth, GatesLegal]
  | lit b w =>
      intro g hg
      simp only [synth] at hg
      rcases List.mem_singleton.mp hg with rfl
      exact (read_ne_supply hf (by simp [readWires]) : w ≠ t ∧ w ∉ ws).1
  | and e₁ e₂ ih₁ ih₂ =>
      cases ws with
      | nil => simp only [ancNeeded, List.length_nil] at hl; omega
      | cons w₁ ws₁ =>
          cases ws₁ with
          | nil => simp only [ancNeeded, List.length_cons, List.length_nil] at hl; omega
          | cons w₂ ws₂ =>
              have hl₁ : ancNeeded e₁ ≤ ws₂.length := by
                simp only [ancNeeded, List.length_cons] at hl; omega
              have hl₂ : ancNeeded e₂ ≤ (ws₂.drop (ancNeeded e₁)).length := by
                simp only [ancNeeded, List.length_cons, List.length_drop] at hl ⊢
                omega
              simp only [synth]
              rw [GatesLegal_append, GatesLegal_append]
              refine ⟨⟨ih₁ _ _ hf.andLeft.head.tail hl₁,
                ih₂ _ _ (hf.andRight.tail.head.drop _) hl₂⟩, ?_⟩
              intro g hg
              rcases List.mem_singleton.mp hg with rfl
              refine ⟨fun h => (List.nodup_cons.mp hf.nodup).1 (by simp [h]), fun h => ?_,
                fun h => ?_⟩
              · exact hf.target_not_mem (by simp [h])
              · exact hf.target_not_mem (by simp [h])
  | xor e₁ e₂ ih₁ ih₂ =>
      have hl₁ : ancNeeded e₁ ≤ ws.length := by simp only [ancNeeded] at hl; omega
      have hl₂ : ancNeeded e₂ ≤ (ws.drop (ancNeeded e₁)).length := by
        simp only [ancNeeded, List.length_drop] at hl ⊢
        omega
      simp only [synth]
      rw [GatesLegal_append]
      exact ⟨ih₁ _ _ hf.xorLeft hl₁, ih₂ _ _ (hf.xorRight.drop _) hl₂⟩

/-- Every gate of a synthesized list targets the target wire or one of the first
`ancNeeded e` supply wires. -/
theorem synth_targets_take (e : BExpr N) (t : Fin N) (ws : List (Fin N))
    (hl : ancNeeded e ≤ ws.length) :
    ∀ g ∈ synth e t ws, g.target = t ∨ g.target ∈ ws.take (ancNeeded e) := by
  induction e generalizing t ws with
  | fls => simp [synth]
  | lit b w => simp [synth, RGate.target]
  | and e₁ e₂ ih₁ ih₂ =>
      cases ws with
      | nil => simp [synth]
      | cons w₁ ws₁ =>
          cases ws₁ with
          | nil => simp [synth]
          | cons w₂ ws₂ =>
              have hl₁ : ancNeeded e₁ ≤ ws₂.length := by
                simp only [ancNeeded, List.length_cons] at hl; omega
              have hl₂ : ancNeeded e₂ ≤ (ws₂.drop (ancNeeded e₁)).length := by
                simp only [ancNeeded, List.length_cons, List.length_drop] at hl ⊢
                omega
              have htake : ws₂.take (ancNeeded e₁ + ancNeeded e₂) =
                  ws₂.take (ancNeeded e₁) ++ (ws₂.drop (ancNeeded e₁)).take (ancNeeded e₂) :=
                List.take_add (l := ws₂)
              have hsub : ∀ a ∈ (ws₂.drop (ancNeeded e₁)).take (ancNeeded e₂),
                  a ∈ ws₂.take (ancNeeded e₁ + ancNeeded e₂) := fun a ha => by
                rw [htake]; exact List.mem_append_right _ ha
              have htwo : ancNeeded (BExpr.and e₁ e₂) = (ancNeeded e₁ + ancNeeded e₂ + 1) + 1 := by
                simp only [ancNeeded]; omega
              intro g hg
              simp only [synth] at hg
              rcases List.mem_append.mp hg with hg | hg
              · rcases List.mem_append.mp hg with hg | hg
                · rcases ih₁ w₁ ws₂ hl₁ g hg with rfl | h
                  · exact Or.inr (by rw [htwo, List.take_succ_cons, List.take_succ_cons]; simp)
                  · exact Or.inr (by
                      rw [htwo, List.take_succ_cons, List.take_succ_cons, List.take_add (l := ws₂)]
                      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_append_left _ h)))
                · rcases ih₂ w₂ _ hl₂ g hg with rfl | h
                  · exact Or.inr (by rw [htwo, List.take_succ_cons, List.take_succ_cons]; simp)
                  · exact Or.inr (by
                      rw [htwo, List.take_succ_cons, List.take_succ_cons]
                      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub _ h)))
              · rcases List.mem_singleton.mp hg with rfl
                exact Or.inl rfl
  | xor e₁ e₂ ih₁ ih₂ =>
      have hl₁ : ancNeeded e₁ ≤ ws.length := by simp only [ancNeeded] at hl; omega
      have hl₂ : ancNeeded e₂ ≤ (ws.drop (ancNeeded e₁)).length := by
        simp only [ancNeeded, List.length_drop] at hl ⊢
        omega
      intro g hg
      simp only [synth] at hg
      have htake : ws.take (ancNeeded e₁ + ancNeeded e₂) =
          ws.take (ancNeeded e₁) ++ (ws.drop (ancNeeded e₁)).take (ancNeeded e₂) :=
        List.take_add (l := ws)
      rcases List.mem_append.mp hg with hg | hg
      · rcases ih₁ t ws hl₁ g hg with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (by simp only [ancNeeded, htake]; exact List.mem_append_left _ h)
      · rcases ih₂ t _ hl₂ g hg with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (by
            simp only [ancNeeded, htake]
            exact List.mem_append_right _ h)

/-- A wire of a list without duplicates that lies in the dropped suffix does not lie in the
taken prefix. -/
theorem not_mem_take_of_mem_drop {l : List (Fin N)} (h : l.Nodup) {k : ℕ} {a : Fin N}
    (ha : a ∈ l.drop k) : a ∉ l.take k := by
  intro htake
  have hn : (l.take k ++ l.drop k).Nodup := by rw [List.take_append_drop]; exact h
  obtain ⟨-, -, hd⟩ := List.nodup_append.mp hn
  exact hd _ htake _ ha rfl

/-- A wire that is neither the target nor one of the allocated supply wires is left unchanged
by the synthesis. -/
theorem synth_frame_take (e : BExpr N) (t : Fin N) (ws : List (Fin N))
    (hl : ancNeeded e ≤ ws.length) (x : Reg N) {v : Fin N}
    (hv : v ≠ t ∧ v ∉ ws.take (ancNeeded e)) : runGates (synth e t ws) x v = x v :=
  runGates_frame _ x fun g hg =>
    (synth_targets_take e t ws hl g hg).elim (fun h h' => hv.1 (h'.trans h))
      (fun h h' => hv.2 (by rw [h']; exact h))

/-- Running the synthesis XORs the value of the expression into its target wire. -/
theorem synth_run (e : BExpr N) (t : Fin N) (ws : List (Fin N)) (hf : Fresh e t ws)
    (hl : ancNeeded e ≤ ws.length) (x : Reg N) (hws : ∀ w ∈ ws, x w = false) :
    runGates (synth e t ws) x t = (x t ^^ bval e x) := by
  induction e generalizing hws x ws t with
  | fls => simp [synth, runGates_nil, bval]
  | lit b w =>
      simp only [synth, runGates_cons, runGates_nil, gateUpd_eq, RGate.target, RGate.cond,
        Function.update_self, bval]
  | and e₁ e₂ ih₁ ih₂ =>
      cases ws with
      | nil => simp only [ancNeeded, List.length_nil] at hl; omega
      | cons w₁ ws₁ =>
          cases ws₁ with
          | nil => simp only [ancNeeded, List.length_cons, List.length_nil] at hl; omega
          | cons w₂ ws₂ =>
              have hl₁ : ancNeeded e₁ ≤ ws₂.length := by
                simp only [ancNeeded, List.length_cons] at hl; omega
              have hl₂ : ancNeeded e₂ ≤ (ws₂.drop (ancNeeded e₁)).length := by
                simp only [ancNeeded, List.length_cons, List.length_drop] at hl ⊢
                omega
              have hsub : ∀ w ∈ ws₂.drop (ancNeeded e₁), w ∈ ws₂ :=
                fun w hw => List.Sublist.mem hw (List.drop_sublist _ _)
              have hhead : w₁ ∉ w₂ :: ws₂ := (List.nodup_cons.mp hf.nodup).1
              have hw₁₂ : w₁ ≠ w₂ := fun h => hhead (by simp [h])
              have hw₁ : w₁ ∉ ws₂ := fun h => hhead (List.mem_cons_of_mem _ h)
              have hw₂ : w₂ ∉ ws₂ := (List.nodup_cons.mp (List.nodup_cons.mp hf.nodup).2).1
              have ht₁ : t ≠ w₁ := fun h => hf.target_not_mem (by simp [h])
              have ht₂ : t ≠ w₂ := fun h => hf.target_not_mem (by simp [h])
              have htw : t ∉ ws₂ := fun h =>
                hf.target_not_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
              have hfr₁ : ∀ v : Fin N, v ≠ w₁ → v ∉ ws₂ → runGates (synth e₁ w₁ ws₂) x v = x v :=
                fun v h1 h2 => synth_frame e₁ w₁ ws₂ x (And.intro h1 h2)
              have hfr₂ : ∀ v : Fin N, v ≠ w₂ → v ∉ ws₂.drop (ancNeeded e₁) →
                  runGates (synth e₂ w₂ (ws₂.drop (ancNeeded e₁))) (runGates (synth e₁ w₁ ws₂) x) v =
                    runGates (synth e₁ w₁ ws₂) x v :=
                fun v h1 h2 => synth_frame e₂ w₂ _ _ (And.intro h1 h2)
              have hfalse₁ : x w₁ = false := hws w₁ (by simp)
              have hval₁ : runGates (synth e₁ w₁ ws₂) x w₁ = (x w₁ ^^ bval e₁ x) :=
                ih₁ w₁ ws₂ hf.andLeft.head.tail hl₁ x (fun w hw => hws w (by simp [hw]))
              have hval₂ : runGates (synth e₂ w₂ (ws₂.drop (ancNeeded e₁)))
                  (runGates (synth e₁ w₁ ws₂) x) w₂ =
                  (runGates (synth e₁ w₁ ws₂) x w₂ ^^ bval e₂ (runGates (synth e₁ w₁ ws₂) x)) := by
                refine ih₂ w₂ _ (hf.andRight.tail.head.drop _) hl₂ (runGates (synth e₁ w₁ ws₂) x) ?_
                intro w hw
                have hmem : w ∈ ws₂ := hsub w hw
                rw [synth_frame_take e₁ w₁ ws₂ hl₁ x (And.intro (fun h => hw₁ (by rw [← h]; exact hmem))
                  (fun h => not_mem_take_of_mem_drop hf.nodup.tail.tail hw h))]
                exact hws w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
              have heval : bval e₂ (runGates (synth e₁ w₁ ws₂) x) = bval e₂ x :=
                bval_congr e₂ (fun w hw => hfr₁ w (fun h => hf.andRight.read_not_mem w hw (by simp [h]))
                  (fun h => hf.andRight.read_not_mem w hw (by simp [h])))
              simp only [synth, runGates_append, runGates_cons, runGates_nil, RGate.target,
                gateUpd_eq, RGate.cond, Function.update_self]
              rw [hfr₂ t ht₂ (fun h => htw (hsub t h)), hfr₁ t ht₁ htw,
                hfr₂ w₁ (fun h => hhead (by simp [h])) (fun h => hw₁ (hsub w₁ h)),
                hval₁, hfalse₁, Bool.false_xor, hval₂, hfr₁ w₂ hw₁₂.symm hw₂, hws w₂ (by simp),
                Bool.false_xor, heval]
              rfl
  | xor e₁ e₂ ih₁ ih₂ =>
      have hl₁ : ancNeeded e₁ ≤ ws.length := by simp only [ancNeeded] at hl; omega
      have hl₂ : ancNeeded e₂ ≤ (ws.drop (ancNeeded e₁)).length := by
        simp only [ancNeeded, List.length_drop] at hl ⊢
        omega
      have hfr₁ : ∀ v : Fin N, v ≠ t → v ∉ ws → runGates (synth e₁ t ws) x v = x v := fun v h1 h2 =>
        synth_frame e₁ t ws x (And.intro h1 h2)
      have hval₁ : runGates (synth e₁ t ws) x t = (x t ^^ bval e₁ x) :=
        ih₁ t ws hf.xorLeft hl₁ x hws
      have hval₂ : runGates (synth e₂ t (ws.drop (ancNeeded e₁))) (runGates (synth e₁ t ws) x) t =
          (runGates (synth e₁ t ws) x t ^^ bval e₂ (runGates (synth e₁ t ws) x)) := by
        refine ih₂ t _ (hf.xorRight.drop _) hl₂ (runGates (synth e₁ t ws) x) ?_
        intro w hw
        have hmem : w ∈ ws := List.Sublist.mem hw (List.drop_sublist _ _)
        rw [synth_frame_take e₁ t ws hl₁ x (And.intro (fun h => hf.target_not_mem (by rw [← h]; exact hmem))
          (fun h => not_mem_take_of_mem_drop hf.nodup hw h))]
        exact hws w hmem
      have heval : bval e₂ (runGates (synth e₁ t ws) x) = bval e₂ x :=
        bval_congr e₂ (fun w hw => hfr₁ w (hf.xorRight.read_ne_target w hw)
          (hf.xorRight.read_not_mem w hw))
      simp only [synth, runGates_append, bval]
      rw [hval₂, heval, hval₁, Bool.xor_assoc]

/-! ## The compute–copy–uncompute oracle block -/

/-- Compute, copy, uncompute: the reversible oracle block for `e`. -/
def oracleBlock (e : BExpr N) (out ans : Fin N) (ws : List (Fin N)) : List (RGate N) :=
  synth e out ws ++ [.cx false out ans] ++ (synth e out ws).reverse

/-- The register update of the XOR oracle: flip the answer wire by the value of `e`. -/
def oracleUpd (e : BExpr N) (ans : Fin N) (x : Reg N) : Reg N :=
  Function.update x ans (x ans ^^ bval e x)

/-- The XOR oracle update is an involution. -/
theorem oracleUpd_involutive (e : BExpr N) (ans : Fin N) (hans : ans ∉ readWires e) :
    Function.Involutive (oracleUpd e ans) := by
  intro x
  have hb : bval e (Function.update x ans (x ans ^^ bval e x)) = bval e x :=
    bval_congr e (fun v hv => Function.update_of_ne (a := v) (a' := ans)
      (fun hc => hans (by rw [← hc]; exact hv)) _ x)
  ext w
  by_cases hw : w = ans
  · rw [hw]
    show Function.update (Function.update x ans (x ans ^^ bval e x)) ans
        ((Function.update x ans (x ans ^^ bval e x)) ans ^^
          bval e (Function.update x ans (x ans ^^ bval e x))) ans = x ans
    rw [Function.update_self, Function.update_self, hb, Bool.xor_assoc, Bool.xor_self,
      Bool.xor_false]
  · show Function.update (Function.update x ans (x ans ^^ bval e x)) ans _ w = x w
    rw [Function.update_of_ne hw, Function.update_of_ne hw]

/-- The oracle block flips the answer wire by the value of `e` and returns every other wire,
in particular the output wire and all ancilla wires, to their initial state. -/
theorem oracleBlock_run (e : BExpr N) (out ans : Fin N) (ws : List (Fin N)) (hf : Fresh e out ws)
    (hl : ancNeeded e ≤ ws.length) (hans : ans ∉ readWires e) (hans2 : ans ∉ ws)
    (hans3 : ans ≠ out) (x : Reg N) (ht : x out = false) (hws : ∀ w ∈ ws, x w = false) :
    runGates (oracleBlock e out ans ws) x = oracleUpd e ans x := by
  have hg : GatesLegal (synth e out ws) := synth_legal e out ws hf hl
  have hnoans : ∀ g ∈ synth e out ws, ans ≠ g.target ∧ ans ∉ g.ctrls := by
    intro g ghg
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases synth_targets e out ws g ghg with h' | h'
      · exact hans3 (h.trans h')
      · exact hans2 (h ▸ h')
    · rcases synth_ctrls e out ws g ghg ans h with h' | h'
      · exact hans h'
      · exact hans2 h'
  have hframe (v : Fin N) (hv : v ≠ out ∧ v ∉ ws) : runGates (synth e out ws) x v = x v :=
    synth_frame e out ws x hv
  have hval : runGates (synth e out ws) x out = (x out ^^ bval e x) :=
    synth_run e out ws hf hl x hws
  simp only [oracleBlock, runGates_append, runGates_cons, runGates_nil]
  rw [gateUpd_eq]
  simp only [RGate.target, RGate.cond, Bool.false_xor]
  rw [runGates_update (synth e out ws).reverse _ (fun g ghg => hnoans g (List.mem_reverse.mp ghg)),
    runGates_involutive _ hg, hframe ans (And.intro hans3 hans2), hval, ht, Bool.false_xor]
  rfl


/-! ## Clifford+T compilation -/

/-- A gate of the Clifford+T vocabulary on an `N`-wire register. -/
inductive CTGate (N : ℕ) where
  /-- Hadamard on wire `w`. -/
  | h (w : Fin N) : CTGate N
  /-- Pauli X on wire `w`. -/
  | x (w : Fin N) : CTGate N
  /-- T on wire `w`. -/
  | t (w : Fin N) : CTGate N
  /-- T† on wire `w`. -/
  | tdag (w : Fin N) : CTGate N
  /-- CNOT from control `c` to target `t`. -/
  | cx (c t : Fin N) : CTGate N

/-- The local gate that realizes a Clifford+T gate. -/
noncomputable def toRefl : CTGate N → ReflectionGate N
  | .h w => .inl (w, Hadamard)
  | .x w => .inl (w, PauliX)
  | .t w => .inl (w, tGate)
  | .tdag w => .inl (w, tGateAdj)
  | .cx c u => .inr (c, u)

/-- The adjoint of a Clifford+T gate. -/
def adjCT : CTGate N → CTGate N
  | .h w => .h w
  | .x w => .x w
  | .t w => .tdag w
  | .tdag w => .t w
  | .cx c u => .cx c u

/-- The adjoint of a phase rotation is the rotation by the negated angle. -/
theorem rz_conjTranspose (θ : ℝ) : Matrix.conjTranspose (Rz θ) = Rz (-θ) := by
  simp only [Rz, Matrix.diagonal_conjTranspose]
  apply congrArg Matrix.diagonal
  funext a
  cases a with
  | false => simp
  | true =>
      show starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) =
        Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.ofReal_neg]
      congr 1
      ring

/-- The adjoint of the T gate is T†. -/
theorem tGate_conjTranspose : Matrix.conjTranspose tGate = tGateAdj := rz_conjTranspose _

/-- The adjoint of T† is the T gate. -/
theorem tGateAdj_conjTranspose : Matrix.conjTranspose tGateAdj = tGate := by
  have h := rz_conjTranspose (-(Real.pi / 4))
  rw [neg_neg] at h
  exact h

/-- The Pauli X gate is self-adjoint. -/
theorem pauliX_conjTranspose : Matrix.conjTranspose PauliX = PauliX := by
  have h : Function.Involutive (Bool.not) := fun b => by simp
  simpa only [PauliX] using permMatrix_conjTranspose (σ := Bool.not) h

/-- The adjoint Clifford+T gate realizes the adjoint local gate. -/
theorem toRefl_adjCT (g : CTGate N) : toRefl (adjCT g) = reflectionGateAdjoint (toRefl g) := by
  cases g <;>
    simp [adjCT, toRefl, reflectionGateAdjoint, hadamard_conjTranspose, pauliX_conjTranspose,
      tGate_conjTranspose, tGateAdj_conjTranspose]

/-- The fifteen-gate Clifford+T word of a Toffoli gate: six CNOTs, two Hadamards, four T and
three T† gates. -/
def toffoliCT (a b t : Fin N) : List (CTGate N) :=
  [.h t, .cx b t, .tdag t, .cx a t, .t t, .cx b t, .tdag t, .cx a t, .t b, .t t, .h t,
    .cx a b, .t a, .tdag b, .cx a b]

/-- The Clifford+T Toffoli word realizes the public fifteen-gate exact Toffoli word. -/
theorem toffoliCT_toRefl (a b t : Fin N) :
    (toffoliCT a b t).map toRefl = toffoliLocalSteps a b t := rfl

/-- The located cost of a Clifford+T gate: one single-qubit gate or one CNOT, and one T gate
for each T and T† occurrence. -/
def CTGate.located : CTGate N → LocatedGate (Fin N)
  | CTGate.h w => ⟨{w}, some 1, some 0, some 0⟩
  | CTGate.x w => ⟨{w}, some 1, some 0, some 0⟩
  | CTGate.t w => ⟨{w}, some 1, some 0, some 1⟩
  | CTGate.tdag w => ⟨{w}, some 1, some 0, some 1⟩
  | CTGate.cx c u => ⟨{c, u}, some 0, some 1, some 0⟩

/-- The adjoint of a Clifford+T gate has the same located cost. -/
theorem CTGate.located_adjCT (g : CTGate N) : (adjCT g).located = g.located := by
  cases g <;> rfl

/-- The located wires are the wires of the realized local gate. -/
theorem CTGate.wires_located (g : CTGate N) :
    g.located.wires = reflectionGateWires (toRefl g) := by
  cases g <;> rfl

/-- Number of CNOT gates in a reversible gate list. -/
def cxCount : List (RGate N) → ℕ
  | [] => 0
  | .cx _ _ _ :: gs => cxCount gs + 1
  | .ccx _ _ _ :: gs => cxCount gs

/-- Number of Toffoli gates in a reversible gate list. -/
def ccxCount : List (RGate N) → ℕ
  | [] => 0
  | .cx _ _ _ :: gs => ccxCount gs
  | .ccx _ _ _ :: gs => ccxCount gs + 1

/-- Number of negated controls in a reversible gate list. -/
def negCount : List (RGate N) → ℕ
  | [] => 0
  | .cx true _ _ :: gs => negCount gs + 1
  | .cx false _ _ :: gs => negCount gs
  | .ccx _ _ _ :: gs => negCount gs

/-- CNOT counts add over concatenation. -/
theorem cxCount_append (p q : List (RGate N)) : cxCount (p ++ q) = cxCount p + cxCount q := by
  induction p with
  | nil => simp [cxCount]
  | cons g p ih =>
      cases g <;> (simp only [cxCount, List.cons_append, ih]; try omega)

/-- Toffoli counts add over concatenation. -/
theorem ccxCount_append (p q : List (RGate N)) : ccxCount (p ++ q) = ccxCount p + ccxCount q := by
  induction p with
  | nil => simp [ccxCount]
  | cons g p ih =>
      cases g <;> (simp only [ccxCount, List.cons_append, ih]; try omega)

/-- Negated-control counts add over concatenation. -/
theorem negCount_append (p q : List (RGate N)) : negCount (p ++ q) = negCount p + negCount q := by
  induction p with
  | nil => simp [negCount]
  | cons g p ih =>
      cases g with
      | cx b w t =>
          cases b <;> (simp only [negCount, List.cons_append, ih]; try omega)
      | ccx w₁ w₂ t => simp only [negCount, List.cons_append, ih]

/-- Compile a reversible gate into Clifford+T gates: a negated control bit is conjugated by
Pauli X gates, and a Toffoli is realized by its fifteen-gate word. -/
def compileGate : RGate N → List (CTGate N)
  | .cx false w t => [.cx w t]
  | .cx true w t => [.x w, .cx w t, .x w]
  | .ccx w₁ w₂ t => toffoliCT w₁ w₂ t

/-- The Clifford+T word of a reversible gate list. -/
def compileGates (gs : List (RGate N)) : List (CTGate N) := gs.flatMap compileGate

/-- The Clifford+T word of the oracle block: compute, copy, then uncompute. -/
def compileBlock (e : BExpr N) (out ans : Fin N) (ws : List (Fin N)) : List (CTGate N) :=
  compileGates (synth e out ws) ++ [.cx out ans] ++ (compileGates (synth e out ws)).reverse.map adjCT

/-- The ledger of one Toffoli word: nine one-qubit gates, six CNOTs, and T-count seven. -/
theorem toffoliCT_ledger (a b t : Fin N) :
    gateSum (fun g : LocatedGate (Fin N) => g.oneQ) ((toffoliCT a b t).map CTGate.located) =
      some 9 ∧
    gateSum (fun g : LocatedGate (Fin N) => g.twoQ) ((toffoliCT a b t).map CTGate.located) =
      some 6 ∧
    gateSum (fun g : LocatedGate (Fin N) => g.tCount) ((toffoliCT a b t).map CTGate.located) =
      some 7 := by
  simp [toffoliCT, gateSum, optAdd, CTGate.located]

/-- The ledger of one compiled reversible gate. -/
theorem compileGate_ledger (g : RGate N) :
    gateSum (fun c : LocatedGate (Fin N) => c.oneQ) ((compileGate g).map CTGate.located) =
      some (9 * ccxCount [g] + 2 * negCount [g]) ∧
    gateSum (fun c : LocatedGate (Fin N) => c.twoQ) ((compileGate g).map CTGate.located) =
      some (6 * ccxCount [g] + cxCount [g]) ∧
    gateSum (fun c : LocatedGate (Fin N) => c.tCount) ((compileGate g).map CTGate.located) =
      some (7 * ccxCount [g]) := by
  cases g with
  | cx b w t =>
      cases b <;>
        simp [compileGate, gateSum, optAdd, ccxCount, cxCount, negCount, CTGate.located]
  | ccx w₁ w₂ t =>
      obtain ⟨h1, h2, h3⟩ := toffoliCT_ledger w₁ w₂ t
      simp only [compileGate, ccxCount, cxCount, negCount]
      refine ⟨?_, ?_, ?_⟩
      · rw [h1]
      · rw [h2]
      · rw [h3]

/-- The number of Clifford+T gates of one compiled reversible gate. -/
theorem compileGate_length (g : RGate N) :
    (compileGate g).length = 15 * ccxCount [g] + cxCount [g] + 2 * negCount [g] := by
  cases g with
  | cx b w t => cases b <;> simp [compileGate, ccxCount, cxCount, negCount]
  | ccx w₁ w₂ t => simp [compileGate, toffoliCT, ccxCount, cxCount, negCount]

/-- The ledger of a compiled reversible gate list: every Toffoli contributes nine one-qubit
gates, six CNOTs, and T-count seven; every CNOT contributes one two-qubit gate, and every
negated control two Pauli X gates. -/
theorem compiled_ledger (gs : List (RGate N)) :
    gateSum (fun c : LocatedGate (Fin N) => c.oneQ) ((compileGates gs).map CTGate.located) =
      some (9 * ccxCount gs + 2 * negCount gs) ∧
    gateSum (fun c : LocatedGate (Fin N) => c.twoQ) ((compileGates gs).map CTGate.located) =
      some (6 * ccxCount gs + cxCount gs) ∧
    gateSum (fun c : LocatedGate (Fin N) => c.tCount) ((compileGates gs).map CTGate.located) =
      some (7 * ccxCount gs) := by
  induction gs with
  | nil => simp [compileGates, gateSum, ccxCount, cxCount, negCount]
  | cons g gs ih =>
      obtain ⟨h1, h2, h3⟩ := compileGate_ledger g
      obtain ⟨i1, i2, i3⟩ := ih
      simp only [compileGates] at i1 i2 i3
      cases g with
      | cx b w t =>
          cases b with
          | false =>
              refine ⟨?_, ?_, ?_⟩ <;>
              simp only [compileGates, List.flatMap_cons, List.map_append, gateSum_append,
                ccxCount, cxCount, negCount, h1, h2, h3, i1, i2, i3, optAdd] <;>
              congr 1 <;> omega
          | true =>
              refine ⟨?_, ?_, ?_⟩ <;>
              simp only [compileGates, List.flatMap_cons, List.map_append, gateSum_append,
                ccxCount, cxCount, negCount, h1, h2, h3, i1, i2, i3, optAdd] <;>
              congr 1 <;> omega
      | ccx w₁ w₂ t =>
          refine ⟨?_, ?_, ?_⟩ <;>
          simp only [compileGates, List.flatMap_cons, List.map_append, gateSum_append,
            ccxCount, cxCount, negCount, h1, h2, h3, i1, i2, i3, optAdd] <;>
          congr 1 <;> omega

/-- The number of Clifford+T gates of a compiled reversible gate list. -/
theorem compiled_length (gs : List (RGate N)) :
    (compileGates gs).length = 15 * ccxCount gs + cxCount gs + 2 * negCount gs := by
  induction gs with
  | nil => simp [compileGates, ccxCount, cxCount, negCount]
  | cons g gs ih =>
      simp only [compileGates] at ih
      cases g with
      | cx b w t =>
          cases b <;>
            (simp only [compileGates, List.flatMap_cons, List.length_append, compileGate,
              List.length_cons, List.length_nil, ccxCount, cxCount, negCount, ih]; try omega)
      | ccx w₁ w₂ t =>
          simp only [compileGates, List.flatMap_cons, List.length_append, compileGate, toffoliCT,
            List.length_cons, List.length_nil, ccxCount, cxCount, negCount, ih]
          try omega

/-- Modeled addition is commutative. -/
theorem optAdd_comm (a b : Option ℕ) : optAdd a b = optAdd b a := by
  cases a <;> cases b <;> simp [optAdd, Nat.add_comm]

/-- Appending one gate adds its cost to the modeled sum. -/
theorem gateSum_snoc (F : LocatedGate (Fin N) → Option ℕ) (p : List (LocatedGate (Fin N)))
    (g : LocatedGate (Fin N)) : gateSum F (p ++ [g]) = optAdd (gateSum F p) (F g) := by
  induction p with
  | nil => simp only [List.nil_append, gateSum_cons, gateSum_nil, optAdd_comm]
  | cons h p ih =>
      rw [List.cons_append, gateSum_cons, ih, ← optAddAssoc, ← gateSum_cons]

/-- The modeled sum does not depend on the order of the gates. -/
theorem gateSum_reverse (F : LocatedGate (Fin N) → Option ℕ) (p : List (LocatedGate (Fin N))) :
    gateSum F p.reverse = gateSum F p := by
  induction p with
  | nil => rfl
  | cons g p ih => rw [List.reverse_cons, gateSum_snoc, ih, gateSum_cons, optAdd_comm]

/-- The located costs of the adjoint word are those of the original word. -/
theorem gateSum_map_adjCT (F : LocatedGate (Fin N) → Option ℕ) (A : List (CTGate N)) :
    gateSum F ((A.reverse.map adjCT).map CTGate.located) = gateSum F (A.map CTGate.located) := by
  have h : (A.reverse.map adjCT).map CTGate.located = (A.map CTGate.located).reverse := by
    rw [List.map_map, List.map_reverse]
    exact congrArg List.reverse (List.map_congr_left (fun a _ => CTGate.located_adjCT a))
  rw [h, gateSum_reverse]

/-- The Clifford+T word of a compute–copy–uncompute block over a reversible gate list. -/
def blockWord (gs : List (RGate N)) (out ans : Fin N) : List (CTGate N) :=
  compileGates gs ++ [.cx out ans] ++ (compileGates gs).reverse.map adjCT

/-- The compiled block of an expression is the block word of its synthesized gate list. -/
theorem compileBlock_eq (e : BExpr N) (out ans : Fin N) (ws : List (Fin N)) :
    compileBlock e out ans ws = blockWord (synth e out ws) out ans := rfl

/-- The T-count of a compiled block is fourteen per Toffoli of its reversible gate list. -/
theorem blockWord_tCount (gs : List (RGate N)) (out ans : Fin N) :
    gateSum (fun c : LocatedGate (Fin N) => c.tCount) ((blockWord gs out ans).map CTGate.located) =
      some (14 * ccxCount gs) := by
  obtain ⟨-, -, h3⟩ := compiled_ledger gs
  simp only [blockWord, List.map_append, List.map_cons, List.map_nil, gateSum_append, optAdd]
  rw [gateSum_map_adjCT, h3]
  exact congrArg some (by omega)

/-- The one-qubit count of a compiled block is twice that of its compute word. -/
theorem blockWord_oneQ (gs : List (RGate N)) (out ans : Fin N) :
    gateSum (fun c : LocatedGate (Fin N) => c.oneQ) ((blockWord gs out ans).map CTGate.located) =
      some (2 * (9 * ccxCount gs + 2 * negCount gs)) := by
  obtain ⟨h1, -, -⟩ := compiled_ledger gs
  simp only [blockWord, List.map_append, List.map_cons, List.map_nil, gateSum_append, optAdd]
  rw [gateSum_map_adjCT, h1]
  exact congrArg some (by omega)

/-- The two-qubit count of a compiled block is twice that of its compute word plus the copy
CNOT. -/
theorem blockWord_twoQ (gs : List (RGate N)) (out ans : Fin N) :
    gateSum (fun c : LocatedGate (Fin N) => c.twoQ) ((blockWord gs out ans).map CTGate.located) =
      some (2 * (6 * ccxCount gs + cxCount gs) + 1) := by
  obtain ⟨-, h2, -⟩ := compiled_ledger gs
  simp only [blockWord, List.map_append, List.map_cons, List.map_nil, gateSum_append, optAdd]
  rw [gateSum_map_adjCT, h2]
  exact congrArg some (by omega)

/-- The number of Clifford+T gates of a compiled block. -/
theorem blockWord_length (gs : List (RGate N)) (out ans : Fin N) :
    (blockWord gs out ans).length =
      2 * (15 * ccxCount gs + cxCount gs + 2 * negCount gs) + 1 := by
  simp only [blockWord, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_reverse, compiled_length]
  omega

section DepthWidth

variable {W : Type*} [DecidableEq W]

/-- No wire carries a trail longer than the number of gates plus the largest baseline trail. -/
theorem trailFrom_le_length (p : Artifact W) (a : W → ℕ) (k : ℕ) (hk : ∀ v, a v ≤ k) (w : W) :
    trailFrom p a w ≤ p.length + k := by
  induction p generalizing a w with
  | nil => simp only [trailFrom, List.length_nil]; simpa using hk w
  | cons g p ih =>
      rw [trailFrom_cons]
      by_cases hw : w ∈ g.wires
      · rw [ite_eq_left hw, List.length_cons]
        have hsup : g.wires.sup (trailFrom p a) ≤ p.length + k :=
          Finset.sup_le_iff.mpr fun v hv => ih a hk v
        omega
      · rw [ite_eq_right hw, List.length_cons]
        exact le_trans (ih a hk w) (by omega)

/-- The depth of an artifact never exceeds its number of gates. -/
theorem depth_le_length (p : Artifact W) : depth p ≤ p.length := by
  unfold depth
  refine Finset.sup_le_iff.mpr fun w _ => ?_
  have h := trailFrom_le_length p (fun _ => (0 : ℕ)) 0 (fun _ => le_refl _) w
  simpa [trail] using h

/-- If every gate of an artifact touches only wires in `S`, the artifact touches only wires
in `S`. -/
theorem wiresOf_mono (p : Artifact W) {S : Finset W} (h : ∀ g ∈ p, g.wires ⊆ S) :
    wiresOf p ⊆ S := by
  induction p with
  | nil => simp [wiresOf]
  | cons g p ih =>
      show g.wires ∪ wiresOf p ⊆ S
      exact Finset.union_subset_iff.mpr
        ⟨h g List.mem_cons_self, ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))⟩

end DepthWidth

/-- Every gate of a compiled reversible gate list touches only wires the reversible list
reads or targets. -/
theorem compileGate_wires (g : RGate N) :
    ∀ c ∈ compileGate g, c.located.wires ⊆ g.ctrls ∪ {g.target} := by
  cases g with
  | cx b w t =>
      intro c hc
      cases b <;>
        simp only [compileGate, List.mem_cons, List.not_mem_nil, or_false, CTGate.located,
          RGate.ctrls, RGate.target] at hc ⊢ <;>
        rcases hc with rfl | rfl | rfl <;> simp
  | ccx w₁ w₂ t =>
      intro c hc
      simp only [compileGate, toffoliCT, List.mem_cons, List.not_mem_nil, or_false,
        RGate.ctrls, RGate.target] at hc ⊢
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [CTGate.located]

/-! ## Quantum semantics of the compiled block -/

/-- Flipping wire `w` is an involution. -/
theorem flip_involutive (w : Fin N) :
    Function.Involutive (fun x : Reg N => Function.update x w !(x w)) := by
  intro x
  funext v
  by_cases hv : v = w
  · subst hv; simp
  · simp [Function.update_of_ne hv]

/-- The Pauli X gate on a wire is the permutation matrix of the wire flip. -/
theorem wireGate_pauliX (w : Fin N) :
    wireGate N w PauliX = permMatrix (fun x : Reg N => Function.update x w !(x w)) := by
  ext y z
  rw [wireGate_apply]
  by_cases h : ∀ k : Fin N, k ≠ w → y k = z k
  · rw [ite_eq_left h]
    have hy : y = Function.update z w (y w) := by
      funext k
      by_cases hk : k = w
      · subst hk; simp
      · rw [Function.update_of_ne hk]
        exact h k hk
    rw [hy]
    simp only [Function.update_self, permMatrix, PauliX, Matrix.of_apply]
    by_cases hw : y w = Bool.not (z w)
    · rw [ite_eq_left hw, ite_eq_left (by rw [hw])]
    · rw [ite_eq_right hw, ite_eq_right (fun hc => hw (by
        have h2 := congrFun hc w
        simpa using h2))]
  · rw [ite_eq_right h, permMatrix, Matrix.of_apply, ite_eq_right]
    intro hc
    apply h
    intro k hk
    have h2 := congrFun hc k
    rw [Function.update_of_ne hk] at h2
    exact h2

/-- A legal reversible gate, compiled to Clifford+T, acts on basis kets as its register
update. -/
theorem compileGate_run (g : RGate N) (hg : GateLegal g) (x : Reg N) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (reflectionCompile ((compileGate g).map toRefl)) (Ket x) =
      Ket (gateUpd g x) := by
  cases g with
  | cx b w t =>
      cases b with
      | false =>
          have h1 : reflectionCompile ((compileGate (RGate.cx false w t)).map toRefl) =
              [Step.gate (cnotGate N w t)] := rfl
          have h2 : Run (1 : Matrix (Reg N) (Reg N) ℂ) [Step.gate (cnotGate N w t)] (Ket x) =
              ApplyGate (cnotGate N w t) (Ket x) := rfl
          rw [h1, h2, applyGate_cnotGate_ket N w t hg x]
          show Ket (Function.update x t (x t ^^ x w)) =
            Ket (Function.update x t (x t ^^ (false ^^ x w)))
          rw [Bool.false_xor]
      | true =>
          have h1 : reflectionCompile ((compileGate (RGate.cx true w t)).map toRefl) =
              [Step.gate (wireGate N w PauliX), Step.gate (cnotGate N w t),
                Step.gate (wireGate N w PauliX)] := rfl
          have h2 : Run (1 : Matrix (Reg N) (Reg N) ℂ)
              [Step.gate (wireGate N w PauliX), Step.gate (cnotGate N w t),
                Step.gate (wireGate N w PauliX)] (Ket x) =
              ApplyGate (wireGate N w PauliX)
                (ApplyGate (cnotGate N w t) (ApplyGate (wireGate N w PauliX) (Ket x))) := rfl
          rw [h1, h2, wireGate_pauliX, applyGate_permMatrix_ket (flip_involutive w) x,
            applyGate_cnotGate_ket N w t hg _, applyGate_permMatrix_ket (flip_involutive w)]
          congr 1
          funext v
          have htw : t ≠ w := fun h => hg h.symm
          by_cases hvt : v = t
          · rw [hvt, Function.update_of_ne htw, Function.update_self, Function.update_of_ne htw,
              Function.update_self]
            rw [gateUpd_eq, RGate.target, Function.update_self]
            show (x t ^^ !x w) = (x t ^^ RGate.cond (RGate.cx true w t) x)
            rw [RGate.cond, Bool.true_xor]
          · by_cases hvw : v = w
            · rw [hvw, Function.update_self, Function.update_of_ne htw.symm,
                Function.update_self, Bool.not_not, gateUpd_eq, RGate.target,
                Function.update_of_ne htw.symm]
            · rw [Function.update_of_ne hvw, Function.update_of_ne hvt, Function.update_of_ne hvw,
                gateUpd_eq, RGate.target, Function.update_of_ne hvt]
  | ccx w₁ w₂ t =>
      rw [compileGate, toffoliCT_toRefl]
      exact (local_toffoli_fifteen_exact N w₁ w₂ t hg.1 hg.2.1 hg.2.2).2.2 x

/-- A legal reversible gate list, compiled to Clifford+T, acts on basis kets as its register
update. -/
theorem compiled_run (gs : List (RGate N)) (hg : GatesLegal gs) (x : Reg N) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (reflectionCompile ((compileGates gs).map toRefl)) (Ket x) =
      Ket (runGates gs x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
      rw [show compileGates (g :: gs) = compileGate g ++ compileGates gs from rfl,
        List.map_append, reflectionCompile_append, run_append,
        compileGate_run g (hg g List.mem_cons_self) x,
        ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) _]
      rfl

/-- Every gate of a compiled legal reversible gate is legal. -/
theorem compileGate_legal (g : RGate N) (hg : GateLegal g) :
    reflectionLegal ((compileGate g).map toRefl) := by
  cases g with
  | cx b w t =>
      cases b with
      | false =>
          intro c hc
          simp only [compileGate, List.map_cons, List.map_nil, toRefl, List.mem_cons,
            List.not_mem_nil, or_false] at hc
          rcases hc with rfl
          exact hg
      | true =>
          intro c hc
          simp only [compileGate, List.map_cons, List.map_nil, toRefl, List.mem_cons,
            List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl
          · exact pauliX_unitary
          · exact hg
          · exact pauliX_unitary
  | ccx w₁ w₂ t =>
      intro c hc
      rw [compileGate, toffoliCT_toRefl] at hc
      exact toffoliLocalSteps_legal w₁ w₂ t hg.1 hg.2.1 hg.2.2 c hc

/-- Every Clifford+T gate of a compiled legal reversible gate list is legal. -/
theorem compileGates_legal (gs : List (RGate N)) (hg : GatesLegal gs) :
    reflectionLegal ((compileGates gs).map toRefl) := by
  intro c hc
  rw [compileGates, List.mem_map] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  rw [List.mem_flatMap] at hc'
  obtain ⟨g, hg1, hg2⟩ := hc'
  exact compileGate_legal g (hg g hg1) (toRefl c') (by rw [List.mem_map]; exact ⟨c', hg2, rfl⟩)

/-- On a basis ket with a zero output wire and zero supplied ancillas, the compiled oracle
XORs the Boolean value into the answer and restores every other wire. -/
theorem compileBlock_run (e : BExpr N) (out ans : Fin N) (ws : List (Fin N))
    (hf : Fresh e out ws) (hl : ancNeeded e ≤ ws.length)
    (hread : ans ∉ readWires e) (hsupply : ans ∉ ws) (hne : ans ≠ out)
    (x : Reg N) (hout : x out = false) (hzero : ∀ w ∈ ws, x w = false) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ)
      (reflectionCompile ((compileBlock e out ans ws).map toRefl)) (Ket x) =
      Ket (oracleUpd e ans x) := by
  let gs := synth e out ws
  let compute := (compileGates gs).map toRefl
  have hgs : GatesLegal gs := synth_legal e out ws hf hl
  have hlegal : reflectionLegal compute := compileGates_legal gs hgs
  have hrev : GatesLegal gs.reverse := fun g hg => hgs g (List.mem_reverse.mp hg)
  have hadj : ((compileGates gs).reverse.map adjCT).map toRefl = reflectionAdjoint compute := by
    simp only [compute, reflectionAdjoint, List.map_map, List.map_reverse,
      Function.comp_def, toRefl_adjCT]
  have huncompute (y : Reg N) :
      Run (1 : Matrix (Reg N) (Reg N) ℂ) (reflectionCompile (reflectionAdjoint compute))
        (Ket y) = Ket (runGates gs.reverse y) := by
    have hround := runGates_involutive gs.reverse hrev y
    rw [List.reverse_reverse] at hround
    have hforward := compiled_run gs hgs (runGates gs.reverse y)
    rw [hround] at hforward
    have hunit := Matrix.mem_unitaryGroup_iff'.mp (reflectionProgramMatrix_unitary compute hlegal)
    rw [Matrix.star_eq_conjTranspose] at hunit
    rw [← hforward]
    simp only [run_reflectionCompile, reflectionAdjoint_matrix compute hlegal]
    rw [← applyGate_mul, hunit, applyGate_one]
  change Run _ (reflectionCompile
    ((compileGates gs ++ [CTGate.cx out ans] ++ (compileGates gs).reverse.map adjCT).map toRefl))
    (Ket x) = _
  simp only [List.map_append, reflectionCompile_append, run_append, hadj]
  rw [compiled_run gs hgs x]
  have hcopy := compileGate_run (RGate.cx false out ans) hne.symm (runGates gs x)
  change Run _ (reflectionCompile ([CTGate.cx out ans].map toRefl)) (Ket (runGates gs x)) = _
    at hcopy
  rw [hcopy, huncompute, ← oracleBlock_run e out ans ws hf hl hread hsupply hne x hout hzero]
  simp only [oracleBlock, runGates_append, runGates_cons, runGates_nil, gs]

end Qatlib.Concepts.GateArtifacts.ReversibleSynth
