/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Encoding.BitWordCompiler.CanonicalCodec.BitWordCompiler
import Mathlib.Data.List.Count
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # Paid dyadic shift of a binary stack word

A binary countdown puts the low zero bits onto the existing magnitude bank.
The same program clears the exhausted counter and writes the positive sign, preserving the
caller banks. The physical trace starts with a positive magnitude and the precision already
materialized. It measures the shift and cleanup on the shared-head machine.
-/

public section

set_option autoImplicit false

namespace Qatlib.Concepts.BitWordCompiler.StackCost.PaidPointwiseScale

open Turing Turing.TM2to1
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-- Two countdown banks followed by the scale bank and the preserved caller frame. -/
abbrev Bank (K : Type) := Fin 2 ⊕ (Unit ⊕ K)

/-- The countdown, the branch on its result, and the final cleanup and sign write. -/
inductive Label where
  | count (phase : Counter.Label)
  | advance
  | clear (phase : Fin 1)
  | sign
  deriving DecidableEq, Fintype

/-- The native stack configuration of the scale writer. -/
abbrev Config (K : Type) := TM2.Cfg (fun _ : Bank K => Bool) Label Counter.Local

/-- The shared-head physical configuration of the scale writer. -/
abbrev PhysicalConfig (K : Type) :=
  TM1.Cfg (Γ' (Bank K) (fun _ => Bool)) (Λ' (Bank K) (fun _ => Bool) Label Counter.Local) Counter.Local

variable {K : Type} [DecidableEq K]

/-- The private binary precision copy and its scratch are disjoint from the scale and caller frame. -/
@[expose] def store (counter scratch scale : Bits) (keep : K → Bits) : Bank K → Bits :=
  StackCall.leftFrame (Sum.elim (fun _ => scale) keep) (stackPair counter scratch)

/-- Each successful binary decrement writes one low zero. Underflow clears the
counter, and the final statement prepends the sign bit and halts. -/
@[expose] def program : Label → TM2.Stmt (fun _ : Bank K => Bool) Label Counter.Local
  | .count phase => StackCall.stmt Sum.inl Label.count .advance id (fun _ v => v)
      (Counter.program phase)
  | .advance => .branch Prod.fst
      (.push (.inr (.inl ())) (fun _ => false) (.goto (fun _ => .count .borrow)))
      (.goto (fun _ => .clear 0))
  | .clear phase => StackCall.stmt (fun _ : Fin 1 => .inl 0) Label.clear .sign
      Prod.snd (fun v b => (v.1, b)) (Normalization.drainProgram phase)
  | .sign => .push (.inr (.inl ())) (fun _ => false) .halt

/-- Exact accumulated charge of the low zero writes and the sign write,
including their source ticks and the height of the existing magnitude. -/
@[expose] def outputFee (p length : ℕ) : ℕ := (p + 1) * (p + 2 * length + 4)

/-- A push on the magnitude bank preserves the other banks. -/
private theorem scale_update (counter scratch scale : Bits) (keep : K → Bits) :
    Function.update (store counter scratch scale keep) (.inr (.inl ())) (false :: scale) =
      store counter scratch (false :: scale) keep := by
  funext i
  rcases i with i | (i | i)
  · simp [store, StackCall.leftFrame]
  · cases i
    simp [store, StackCall.leftFrame]
  · simp [store, StackCall.leftFrame]

/-- The successful countdown branch writes one zero and restarts the decrement routine. -/
private theorem advance_run (counter scale : Bits) (keep : K → Bits) :
    stackRun program 1 ⟨some .advance, (true, none), store counter [] scale keep⟩ =
      some ⟨some (.count .borrow), (true, none), store counter [] (false :: scale) keep⟩ := by
  change some (⟨some (.count .borrow), (true, none),
    Function.update (store counter [] scale keep) (.inr (.inl ())) (false :: scale)⟩ : Config K) = _
  rw [scale_update]

/-- The sign statement writes a positive sign and halts. -/
private theorem sign_run (scale : Bits) (keep : K → Bits) :
    stackRun program 1 ⟨some .sign, (false, none), store [] [] scale keep⟩ =
      some ⟨none, (false, none), store [] [] (false :: scale) keep⟩ := by
  change some (⟨none, (false, none),
    Function.update (store [] [] scale keep) (.inr (.inl ())) (false :: scale)⟩ : Config K) = _
  rw [scale_update]

/-- The successful branch pays for its source tick and the push on the magnitude stack. -/
private theorem advance_clock (counter scale : Bits) (keep : K → Bits) :
    stackRunClock program 1 ⟨some .advance, (true, none), store counter [] scale keep⟩ =
      2 * scale.length + 4 := by
  have h := advance_run counter scale keep
  rw [run_one] at h
  rw [stackRunClock, h]
  change 1 + (2 * scale.length + 3 + 0) + 0 = _
  omega

/-- The sign statement pays for its source tick and the push on the magnitude stack. -/
private theorem sign_clock (scale : Bits) (keep : K → Bits) :
    stackRunClock program 1 ⟨some .sign, (false, none), store [] [] scale keep⟩ =
      2 * scale.length + 4 := by
  have h := sign_run scale keep
  rw [run_one] at h
  rw [stackRunClock, h]
  change 1 + (2 * scale.length + 3 + 0) + 0 = _
  omega

/-- Executing the public countdown in the caller frame preserves its result and clock. -/
private theorem count_call (counter next scale : Bits) (keep : K → Bits)
    (v w : Counter.Local) (ticks : ℕ)
    (h : stackRun Counter.program ticks ⟨some .borrow, v, stackPair counter []⟩ =
      some ⟨none, w, stackPair next []⟩) :
    stackRun program ticks ⟨some (.count .borrow), v, store counter [] scale keep⟩ =
      some ⟨some .advance, w, store next [] scale keep⟩ ∧
    stackRunClock program ticks ⟨some (.count .borrow), v, store counter [] scale keep⟩ =
      stackRunClock Counter.program ticks ⟨some .borrow, v, stackPair counter []⟩ := by
  let frame : Unit ⊕ K → Bits := Sum.elim (fun _ => scale) keep
  have lifted := StackCall.execution Sum.inl Label.count .advance id (fun _ s => s)
    (StackCall.leftFrame frame) (StackCall.leftFrame_at frame) (StackCall.leftFrame_update frame)
    (fun _ _ => rfl) (fun _ _ _ => rfl) Counter.program program (fun _ => rfl) v ticks _ _ h
  exact lifted

/-- Draining the exhausted counter preserves the caller frame and incurs its exact drain clock. -/
private theorem clear_counter (counter scale : Bits) (keep : K → Bits) :
    stackRun program (counter.length + 1)
      ⟨some (.clear 0), (false, none), store counter [] scale keep⟩ =
      some ⟨some .sign, (false, none), store [] [] scale keep⟩ ∧
    stackRunClock program (counter.length + 1)
      ⟨some (.clear 0), (false, none), store counter [] scale keep⟩ =
      counter.length ^ 2 + 3 * counter.length + 3 := by
  let frame (S : Fin 1 → Bits) := store (S 0) [] scale keep
  have atBank (S : Fin 1 → Bits) (i : Fin 1) : frame S (.inl 0) = S i := by
    fin_cases i
    rfl
  have updateBank (S : Fin 1 → Bits) (i : Fin 1) (bits : Bits) :
      frame (Function.update S i bits) = Function.update (frame S) (.inl 0) bits := by
    funext j
    fin_cases i
    rcases j with j | j
    · fin_cases j <;> rfl
    · rfl
  obtain ⟨hr, hc⟩ := StackCall.execution (fun _ : Fin 1 => (.inl 0 : Bank K)) Label.clear
    .sign Prod.snd (fun v b => (v.1, b)) frame atBank updateBank
    (fun _ _ => rfl) (fun v _ _ => by cases v; rfl)
    Normalization.drainProgram program (fun _ => rfl) (false, none) (counter.length + 1) _ _
    (Normalization.drain_run counter none)
  exact ⟨hr, hc.trans (Normalization.drain_clock counter none)⟩

/-- After underflow, the machine branches to the drain and writes the positive sign. -/
private theorem finish (counter scale : Bits) (keep : K → Bits) :
    let first : Config K := ⟨some .advance, (false, none), store counter [] scale keep⟩
    stackRun program (1 + (counter.length + 1) + 1) first =
      some ⟨none, (false, none), store [] [] (false :: scale) keep⟩ ∧
    stackRunClock program (1 + (counter.length + 1) + 1) first =
      outputFee 0 scale.length + (counter.length ^ 2 + 3 * counter.length + 4) := by
  dsimp only
  have hBranch : stackRun program 1
      ⟨some .advance, (false, none), store counter [] scale keep⟩ =
        some ⟨some (.clear 0), (false, none), store counter [] scale keep⟩ := rfl
  have cBranch : stackRunClock program 1
      ⟨some .advance, (false, none), store counter [] scale keep⟩ = 1 := rfl
  obtain ⟨hr, hc⟩ := clear_counter counter scale keep
  have hClear : stackRun program (1 + (counter.length + 1))
      ⟨some .advance, (false, none), store counter [] scale keep⟩ =
        some ⟨some .sign, (false, none), store [] [] scale keep⟩ := by
    rw [run_add, hBranch, Option.bind_some, hr]
  constructor
  · rw [run_add, hClear, Option.bind_some, sign_run]
  · rw [clock_add _ _ _ _ _ hClear, clock_add _ _ _ _ _ hBranch, hc, cBranch, sign_clock]
    simp only [outputFee, Nat.zero_add, Nat.one_mul]
    omega

/-- The total source tick count with twice the input population count added
to avoid truncated subtraction. -/
@[expose] def tickTotal (p width : ℕ) : ℕ := 6 * p + 3 * width + 5

/-- The total shared-head charge before subtracting the population-count correction. -/
@[expose] def clockTotal (p width length : ℕ) : ℕ :=
  outputFee p length + (4 * p + 2 * width) * (2 * width + 5) +
    3 * p + width ^ 2 + 3 * width + 10

/-- The population-count correction to the shared-head charge. -/
@[expose] def clockCredit (counter : Bits) : ℕ :=
  2 * counter.count true * (2 * counter.length + 5)

/-- The binary input drives a genuine finite execution. The tick and clock
equalities give the exact population-count correction, including on inputs
with redundant high zeroes. -/
theorem shift_source (p : ℕ) (counter scale : Bits) (keep : K → Bits) (v : Counter.Local)
    (hvalue : binaryValue counter = p) :
    let first : Config K := ⟨some (.count .borrow), v, store counter [] scale keep⟩
    let last : Config K :=
      ⟨none, (false, none), store [] [] (false :: (List.replicate p false ++ scale)) keep⟩
    ∃ ticks, stackRun program ticks first = some last ∧
      outputFee p scale.length ≤ stackRunClock program ticks first ∧
      ticks + 2 * counter.count true = tickTotal p counter.length ∧
      stackRunClock program ticks first + clockCredit counter = clockTotal p counter.length scale.length := by
  dsimp only
  induction p generalizing counter scale v with
  | zero =>
    have hr := (Counter.decrement_zero counter v hvalue).1
    obtain ⟨hcount, ccount⟩ := count_call counter (List.replicate counter.length true)
      scale keep v (false, none) (2 * counter.length + 2) hr
    obtain ⟨hend, cend⟩ := finish (List.replicate counter.length true) scale keep
    have hshape := Counter.zero_bits_shape counter hvalue
    have hpop : counter.count true = 0 :=
      (congrArg (fun word : Bits => word.count true) hshape).trans (by simp [List.count_replicate])
    have czero : stackRunClock Counter.program (2 * counter.length + 2)
        ⟨some .borrow, v, stackPair counter []⟩ =
      (2 * counter.length) * (2 * counter.length + 5) + 6 := by
      have exactZero := Counter.underflow_clock counter.length [] v
      simpa only [List.length_nil, Nat.add_zero, ← hshape] using exactZero
    refine ⟨(2 * counter.length + 2) + (1 + (counter.length + 1) + 1), ?_, ?_, ?_, ?_⟩
    · rw [run_add, hcount, Option.bind_some]
      simpa only [List.length_replicate, List.replicate_zero, List.nil_append] using hend
    · rw [clock_add _ _ _ _ _ hcount, ccount]
      simp only [List.length_replicate] at cend
      rw [cend]
      omega
    · rw [hpop]
      unfold tickTotal
      omega
    · rw [clock_add _ _ _ _ _ hcount, ccount, czero]
      simp only [List.length_replicate] at cend
      rw [cend]
      unfold clockCredit clockTotal
      rw [hpop]
      ring
  | succ p ih =>
    have hpositive : 0 < binaryValue counter := by omega
    obtain ⟨zeros, rest, hshape⟩ := Counter.positive_split counter hpositive
    let next : Bits := List.replicate zeros true ++ false :: rest
    let decTicks := 2 * zeros + 3
    have hlen : next.length = counter.length := by
      rw [hshape]
      simp [next]
    have hwidth : counter.length = zeros + 1 + rest.length := by
      rw [hshape]
      simp only [List.length_append, List.length_replicate, List.length_cons]
      omega
    have hweight : next.count true + 1 = counter.count true + zeros := by
      rw [hshape]
      simp [next, List.count_append, List.count_replicate]
      omega
    have hnum : binaryValue next = p := by
      have hnext := Counter.decrement_value zeros rest
      rw [← hshape] at hnext
      change binaryValue counter = binaryValue next + 1 at hnext
      omega
    have hr : stackRun Counter.program decTicks ⟨some .borrow, v, stackPair counter []⟩ =
        some ⟨none, (true, none), stackPair next []⟩ := by
      rw [hshape]
      simpa only [decTicks, next, List.length_nil, Nat.add_zero, List.reverse_nil, List.nil_append]
        using Counter.decrement_run zeros rest [] v
    have hdec : stackRunClock Counter.program decTicks ⟨some .borrow, v, stackPair counter []⟩ =
        (2 * zeros + 2) * (2 * counter.length + 5) + 3 := by
      have exactDec := Counter.decrement_clock zeros rest [] v
      simpa only [decTicks, List.length_nil, Nat.add_zero, ← hshape, ← hwidth] using exactDec
    obtain ⟨hcount, ccount⟩ := count_call counter next scale keep v (true, none) decTicks hr
    obtain ⟨ticks, htail, hlow, hticks, hclock⟩ := ih next (false :: scale) (true, none) hnum
    have hstep : stackRun program (decTicks + 1)
        ⟨some (.count .borrow), v, store counter [] scale keep⟩ =
      some ⟨some (.count .borrow), (true, none), store next [] (false :: scale) keep⟩ := by
      rw [run_add, hcount, Option.bind_some, advance_run]
    have hbits : List.replicate p false ++ false :: scale = List.replicate (p + 1) false ++ scale := by
      rw [List.replicate_add]
      simp [List.append_assoc]
    have hfee : outputFee (p + 1) scale.length =
        2 * scale.length + 4 + outputFee p (false :: scale).length := by
      simp only [outputFee, List.length_cons]
      ring
    refine ⟨(decTicks + 1) + ticks, ?_, ?_, ?_, ?_⟩
    · rw [run_add, hstep, Option.bind_some]
      simpa only [hbits] using htail
    · rw [clock_add _ _ _ _ _ hstep, clock_add _ _ _ _ _ hcount, ccount, advance_clock, hfee]
      omega
    · simp only [tickTotal, decTicks, hlen] at hticks ⊢
      omega
    · rw [clock_add _ _ _ _ _ hstep, clock_add _ _ _ _ _ hcount, ccount, advance_clock, hdec]
      unfold clockTotal at hclock ⊢
      rw [hfee]
      unfold clockCredit at hclock ⊢
      rw [hlen] at hclock
      have hscaled := congrArg (fun n : ℕ => 2 * n * (2 * counter.length + 5)) hweight
      nlinarith only [hclock, hscaled]

/-- The canonical binary digits of a positive magnitude gain one low zero per shift. -/
private theorem shifted_bits (base p : ℕ) (hbase : 0 < base) :
    (base * 2 ^ p).bits = List.replicate p false ++ base.bits := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h : base * 2 ^ p ≠ 0 := (Nat.mul_pos hbase (pow_pos (by decide) _)).ne'
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm (base * 2 ^ p) 2, Nat.bit0_bits _ h,
      ih, List.replicate_succ, List.cons_append]

/-- A shared-head trace publishes the signed canonical scale from a positive
materialized magnitude and a binary precision copy. All caller banks are preserved. -/
theorem shift_physical (base p : ℕ) (hbase : 0 < base) (keep : K → Bits) (v : Counter.Local)
    (first : PhysicalConfig K)
    (linked : TrCfg (⟨some (.count .borrow), v, store p.bits [] base.bits keep⟩ : Config K) first) :
    ∃ last clock, SourceTrace (tr program) first last clock 0 ∧
      TrCfg (⟨none, (false, none), store [] [] (false :: (base * 2 ^ p).bits) keep⟩ : Config K) last ∧
      outputFee p base.bits.length ≤ clock ∧
      clock + clockCredit p.bits = clockTotal p p.bits.length base.bits.length := by
  obtain ⟨ticks, hr, hl, _, he⟩ := shift_source p p.bits base.bits keep v (binaryValue_bits p)
  obtain ⟨last, hout, htrace⟩ := stack_execution_trace program ticks _ _ first linked hr
  rw [← shifted_bits base p hbase] at hout
  exact ⟨last, _, htrace, hout, hl, he⟩

end Qatlib.Concepts.BitWordCompiler.StackCost.PaidPointwiseScale
