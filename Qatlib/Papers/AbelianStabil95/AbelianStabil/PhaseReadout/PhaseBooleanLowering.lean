/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseAddressedGates

@[expose] public section

/-!
# Lowering Boolean gates in the source phase readout

A Boolean circuit in [Kitaev1995], Section 2.1, writes each result on a
fresh wire. The lowering below uses concrete single-qubit `X`, `τ`, and
`∧τ` instructions, with constant cost per Boolean operation.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The Boolean two-input operations used by the phase arithmetic. -/
inductive PhaseBoolBinary where
  | and
  | or
  | xor

/-- Interprets a Boolean binary gate on two bits. -/
def PhaseBoolBinary.eval : PhaseBoolBinary → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or, a, b => a || b
  | .xor, a, b => a ^^ b

/-- A Boolean instruction with an addressed destination. Source controls
are separate from the destination and may coincide with each other. -/
inductive PhaseBoolInstruction (n : ℕ) where
  | const (value : Bool) (t : Fin n)
  | unary (negate : Bool) (a t : Fin n) (hat : a ≠ t)
  | binary (op : PhaseBoolBinary) (a b t : Fin n) (hat : a ≠ t) (hbt : b ≠ t)

/-- The result wire of a Boolean instruction. -/
def PhaseBoolInstruction.target {n : ℕ} : PhaseBoolInstruction n → Fin n
  | .const _ t => t
  | .unary _ _ t _ => t
  | .binary _ _ _ t _ _ => t

/-- The input wires read by a Boolean instruction. -/
def PhaseBoolInstruction.controls {n : ℕ} : PhaseBoolInstruction n → List (Fin n)
  | .const _ _ => []
  | .unary _ a _ _ => [a]
  | .binary _ a b _ _ _ => [a, b]

/-- The Boolean value assigned at the destination. -/
def PhaseBoolInstruction.value {n : ℕ} (g : PhaseBoolInstruction n) (x : Reg n) : Bool :=
  match g with
  | .const b _ => b
  | .unary not a _ _ => (not ^^ x a)
  | .binary op a b _ _ _ => op.eval (x a) (x b)

/-- A controlled conjunction compiles to a single basis gate, even when
its two input wires coincide. -/
def phaseLowerAnd {n : ℕ} (a b t : Fin n) (ha : a ≠ t) (hb : b ≠ t) :
    PhaseClassicalGate n :=
  if hab : a = b then .inr (.tau a t ha) else .inr (.andTau a b t hab ha hb)

/-- Lowering preserves the target and only reads the original inputs. -/
private theorem phase_lower_and_shape {n : ℕ} (a b t : Fin n) (ha : a ≠ t) (hb : b ≠ t) :
    phaseClassicalTarget (phaseLowerAnd a b t ha hb) = t ∧
      ∀ i ∈ phaseClassicalControls (phaseLowerAnd a b t ha hb), i ∈ [a, b] := by
  unfold phaseLowerAnd
  split
  · simp only [phaseClassicalTarget, phaseClassicalControls, true_and]
    intro i hi
    exact List.mem_cons.mpr (.inl (List.mem_singleton.mp hi))
  · simp [phaseClassicalTarget, phaseClassicalControls]

/-- The lowered controlled conjunction XORs the AND value into the target. -/
private theorem phase_lower_and_action {n : ℕ} (a b t : Fin n) (ha : a ≠ t) (hb : b ≠ t)
    (x : Reg n) : phaseClassicalStep (phaseLowerAnd a b t ha hb) x =
      Function.update x t (x t ^^ (x a && x b)) := by
  by_cases hab : a = b
  · simp [phaseLowerAnd, hab, phaseClassicalStep, phaseClassicalTarget, phaseClassicalValue]
  · simp [phaseLowerAnd, hab, phaseClassicalStep, phaseClassicalTarget, phaseClassicalValue]

/-- A Boolean operation is implemented by at most three gates in the
source basis. OR uses `a XOR b XOR (a AND b)`. -/
def PhaseBoolInstruction.lower {n : ℕ} : PhaseBoolInstruction n → List (PhaseClassicalGate n)
  | .const b t => if b then [.inl t] else []
  | .unary inv a t ha => (if inv then [.inl t] else []) ++ [.inr (.tau a t ha)]
  | .binary .and a b t ha hb => [phaseLowerAnd a b t ha hb]
  | .binary .or a b t ha hb => [.inr (.tau a t ha), .inr (.tau b t hb), phaseLowerAnd a b t ha hb]
  | .binary .xor a b t ha hb => [.inr (.tau a t ha), .inr (.tau b t hb)]

/-- Every emitted gate preserves the source wiring support and the total
number of emitted gates for one Boolean instruction is at most three. -/
theorem phase_lower_bool_shape {n : ℕ} (g : PhaseBoolInstruction n) :
    g.lower.length ≤ 3 ∧ ∀ q ∈ g.lower, phaseClassicalTarget q = g.target ∧
      ∀ i ∈ phaseClassicalControls q, i ∈ g.controls := by
  cases g with
  | const b t =>
    cases b <;> simp [PhaseBoolInstruction.lower, PhaseBoolInstruction.target,
      PhaseBoolInstruction.controls, phaseClassicalTarget, phaseClassicalControls]
  | unary inv a t ha =>
    cases inv <;> simp [PhaseBoolInstruction.lower, PhaseBoolInstruction.target,
      PhaseBoolInstruction.controls, phaseClassicalTarget, phaseClassicalControls]
  | binary op a b t ha hb =>
    have h := phase_lower_and_shape a b t ha hb
    cases op with
    | and =>
      refine ⟨by change 1 ≤ 3; decide, ?_⟩
      intro q hq
      change q ∈ [phaseLowerAnd a b t ha hb] at hq
      rcases List.mem_singleton.mp hq with rfl
      exact h
    | or =>
      refine ⟨le_rfl, ?_⟩
      intro q hq
      simp only [PhaseBoolInstruction.lower, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · refine ⟨rfl, ?_⟩
        intro i hi
        exact List.mem_cons.mpr (.inl (List.mem_singleton.mp hi))
      · refine ⟨rfl, ?_⟩
        intro i hi
        exact .tail _ (List.mem_singleton.mp hi ▸ .head _)
      · exact h
    | xor =>
      simp [PhaseBoolInstruction.lower, PhaseBoolInstruction.target, PhaseBoolInstruction.controls,
        phaseClassicalTarget, phaseClassicalControls]

/-- The concrete lowered word XORs the Boolean instruction's value into
its target, regardless of the target's previous content. -/
theorem phase_lower_bool_action {n : ℕ} (g : PhaseBoolInstruction n) (x : Reg n) :
    phaseRunClassical g.lower x = Function.update x g.target (x g.target ^^ g.value x) := by
  cases g with
  | const b t =>
    cases b
    · simp [PhaseBoolInstruction.lower, PhaseBoolInstruction.target, PhaseBoolInstruction.value,
        phaseRunClassical, Function.update_eq_self]
    · rfl
  | unary inv a t ha =>
    cases inv
    · change Function.update x t (x t ^^ x a) = Function.update x t (x t ^^ (false ^^ x a))
      rw [Bool.false_xor]
    · funext i
      by_cases hi : i = t
      · subst i
        simp only [PhaseBoolInstruction.lower, PhaseBoolInstruction.target, PhaseBoolInstruction.value,
          ite_true, phaseRunClassical, phaseClassicalStep, phaseClassicalTarget, phaseClassicalValue,
          List.cons_append, List.nil_append, Function.update_self, Function.update_of_ne ha]
        cases (x t) <;> cases (x a) <;> rfl
      · simp [PhaseBoolInstruction.lower, PhaseBoolInstruction.target, PhaseBoolInstruction.value,
          phaseRunClassical, phaseClassicalStep, phaseClassicalTarget, Function.update_of_ne hi]
  | binary op a b t ha hb =>
    cases op with
    | and => exact phase_lower_and_action a b t ha hb x
    | or =>
      change phaseClassicalStep (phaseLowerAnd a b t ha hb)
        (phaseClassicalStep (.inr (.tau b t hb)) (phaseClassicalStep (.inr (.tau a t ha)) x)) =
          Function.update x t (x t ^^ (x a || x b))
      rw [phase_lower_and_action]
      funext i
      by_cases hi : i = t
      · subst i
        simp only [phaseClassicalStep, phaseClassicalTarget, phaseClassicalValue,
          Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb]
        cases (x t) <;> cases (x a) <;> cases (x b) <;> rfl
      · simp [phaseClassicalStep, phaseClassicalTarget, Function.update_of_ne hi]
    | xor =>
      funext i
      by_cases hi : i = t
      · subst i
        simp only [PhaseBoolInstruction.lower, PhaseBoolInstruction.target, PhaseBoolInstruction.value,
          PhaseBoolBinary.eval, phaseRunClassical, phaseClassicalStep, phaseClassicalTarget,
          phaseClassicalValue, Function.update_self, Function.update_of_ne hb, Bool.xor_assoc]
      · simp [PhaseBoolInstruction.lower, PhaseBoolInstruction.target, PhaseBoolInstruction.value,
          phaseRunClassical, phaseClassicalStep, phaseClassicalTarget, Function.update_of_ne hi]

/-- Sequential Boolean assignments in a register. -/
def phaseEvalBoolean {n : ℕ} : List (PhaseBoolInstruction n) → Reg n → Reg n
  | [], x => x
  | g :: gs, x => phaseEvalBoolean gs (Function.update x g.target (g.value x))

/-- Lower a list of Boolean instructions to the addressed reversible basis. -/
def phaseLowerBoolean {n : ℕ} (gs : List (PhaseBoolInstruction n)) : List (PhaseClassicalGate n) :=
  gs.flatMap PhaseBoolInstruction.lower

/-- The complete lowered word has at most three basis gates per source
Boolean instruction. -/
theorem phase_lower_boolean_length {n : ℕ} (gs : List (PhaseBoolInstruction n)) :
    (phaseLowerBoolean gs).length ≤ 3*gs.length := by
  induction gs with
  | nil => simp [phaseLowerBoolean]
  | cons g gs ih =>
    have hg := (phase_lower_bool_shape g).1
    change (g.lower ++ phaseLowerBoolean gs).length ≤ 3*(gs.length+1)
    simp only [List.length_append]
    omega

/-- On distinct initially-zero target wires, ordinary Boolean assignment
and the lowered reversible circuit have the same forward result. -/
theorem phase_lower_boolean_forward {n : ℕ} (gs : List (PhaseBoolInstruction n)) (x : Reg n)
    (hfresh : (gs.map PhaseBoolInstruction.target).Nodup)
    (hzero : ∀ g ∈ gs, x g.target = false) :
    phaseRunClassical (phaseLowerBoolean gs) x = phaseEvalBoolean gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨hnot, hnodup⟩ := List.nodup_cons.mp hfresh
    change phaseRunClassical (g.lower ++ phaseLowerBoolean gs) x = _
    rw [phase_run_classical_append, phase_lower_bool_action, hzero g (.head _), Bool.false_xor]
    apply ih _ hnodup
    intro q hq
    have hne : q.target ≠ g.target := by
      intro he
      exact hnot (he ▸ List.mem_map_of_mem hq)
    rw [Function.update_of_ne hne]
    exact hzero q (.tail _ hq)

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
