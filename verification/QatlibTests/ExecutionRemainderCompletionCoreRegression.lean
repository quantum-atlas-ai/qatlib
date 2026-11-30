/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AdversaryBounds.AdvDuality.NativeHybridExecution
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.NativeHybridCallReturn

@[expose] public section


namespace QatlibTests.ExecutionRemainderCompletionCoreRegression
open Qatlib.Concepts.AdversaryBounds.AdvDuality.NativeHybridCallReturn
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdversaryBounds.AdvDuality.FairFeedback
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridCounts
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridLeaf
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridProgram
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

/-!
# A real native call that returns a value to the quantum side

This regression exercises the execution-return construction
of `Qatlib.Concepts.AdversaryBounds.AdvDuality.NativeHybridCallReturn` on a concrete native machine:

* a native program reads one fresh fair bit, writes it to the tape and halts
  in the state that records the bit, so the *decoder of the actual halted
  configuration* returns the value the native side really computed;
* that value selects the quantum continuation: the `true` branch flips the
  register, the `false` branch does not, and the two runs really produce
  different quantum operators and different joint branches;
* the joint law of the run is a probability law, the native mass of the halt
  is exactly the fair weight of the one fresh bit the native side read, and
  the quantum side does not distort the native law;
* the native instruction count, the native CPU time, the native fresh-bit
  count, the native peak workspace, the peak quantum space, the oracle query
  count and the classical bits of the return channel are *separated* clocks of
  the same run: the CPU clock is the instruction count plus the head motion,
  the peak native workspace counts the tape cells the head ever stood on, and
  the communication clock is the declared width of the return channel;
* the separation is witnessed in both directions: on a program that never
  moves the head the CPU clock coincides with the instruction count, and on a
  program that moves the head once the CPU clock is strictly larger, with a
  strictly larger peak native workspace;
* the failure branch is exercised too: a call that runs out of fuel returns
  nothing to the quantum side, produces no quantum branch, keeps the native
  configuration, and leaves the fresh bit it never read unread.

The remaining general obligations -- general random strategies, continuous memory,
zero-price and Zeno branches, the concrete quantum Metropolis recovery, the
Minimum partial call, Clifford/3-design sampling, the tight confidence
constants, finite-gate synthesis with integer bit-time and the full energy
pipeline billing -- are not claimed here.
-/
set_option autoImplicit false

namespace NativeHybridCallReturnRegression

open Qatlib.Foundations.PureStateMath
open scoped ENNReal

/-- The native states of the return-value program. -/
inductive RetState where
  /-- The native side reads one fresh fair bit. -/
  | read
  /-- The native side read `true` and wrote it to the tape. -/
  | yes
  /-- The native side read `false` and wrote it to the tape. -/
  | no
  deriving DecidableEq, Repr, Inhabited

/-- A native program whose *returned value* is the fresh bit it read.

The program reads one fair bit, writes that bit to the tape, and halts in the
state that records it. The halted configuration therefore carries the value
the native side computed, and a decoder of that configuration returns it. -/
def retProgram : NativeTape.Program (Option Bool) RetState := fun s _ => match s with
  | .read => .coin (fun b => if b then (.yes, .write (some true)) else (.no, .write (some false)))
  | .yes => .halt
  | .no => .halt

/-- The initial native configuration: the reading state on a blank tape. -/
def retConfig : Turing.TM0.Cfg (Option Bool) RetState :=
  ⟨.read, Turing.Tape.mk₂ [] []⟩

/-- The decoder of the halted native configuration: the bit the native side
actually read, and nothing at all if it never read one. -/
def retDecode (cfg : Turing.TM0.Cfg (Option Bool) RetState) : Option Bool :=
  match cfg.q with
  | .yes => some true
  | .no => some false
  | .read => none

/-- The quantum continuation selected by the value `true`: the flip on the
register, then the return value. -/
noncomputable def yesProgram : HybridProgram 2 Bool :=
  .step (.gate measuredFeedbackFlip) (.ret true)

/-- The quantum continuation selected by the value `false`: no gate, and the
other return value. -/
def noProgram : HybridProgram 2 Bool := .ret false

/-- The call/return bridge: the native call returns the bit it read, and that
bit selects the quantum continuation. -/
noncomputable def retCall (bits : List Bool) (budget : ℕ) :
    ReturnCall (Option Bool) RetState 2 Bool Bool where
  program := retProgram
  budget := budget
  bits := bits
  config := retConfig
  decode := retDecode
  next := fun b => if b then yesProgram else noProgram
  decodeWidth := fun _ => 1

/-- The executed path of each selected continuation. -/
noncomputable def retPaths (bits : List Bool) (budget : ℕ) :
    ∀ b : Bool, HybridProgram.Path ((retCall bits budget).next b) :=
  fun b => match b with
    | true => .step (.gate measuredFeedbackFlip) (.ret true)
    | false => .ret false

/-- The call that reads the fair bit `true`. -/
noncomputable def yesCall : ReturnCall (Option Bool) RetState 2 Bool Bool := retCall [true] 2

/-- The call that reads the fair bit `false`. -/
noncomputable def noCall : ReturnCall (Option Bool) RetState 2 Bool Bool := retCall [false] 2

/-- The call that runs out of fuel before it can read the fresh bit. -/
noncomputable def fuelCall : ReturnCall (Option Bool) RetState 2 Bool Bool := retCall [true] 0

/-- **The actual native run.** The program reads the fresh bit it is given,
writes it to the tape and halts in the recording state, having executed
exactly one native instruction and consumed exactly that one fresh bit. -/
theorem retRun_halted (b : Bool) :
    (NativeTape.run retProgram 2 [b] retConfig).stop = NativeTape.Stop.halted ∧
    (NativeTape.run retProgram 2 [b] retConfig).bits = [b] ∧
    (NativeTape.run retProgram 2 [b] retConfig).steps = 1 := by
  cases b <;>
    simp [retProgram, retConfig, NativeTape.run, NativeTape.advance,
      NativeTape.Result.prepend, NativeTape.Result.bits, NativeTape.Result.steps,
      Turing.Tape.mk₂]

/-- **The actual native run without fuel.** With no fuel the program cannot
read its fresh bit: the call suspends, and the bit it was given stays unread
so that the call can be resumed. -/
theorem retRun_fuel :
    (NativeTape.run retProgram 0 [true] retConfig).stop = NativeTape.Stop.fuel ∧
    (NativeTape.run retProgram 0 [true] retConfig).unread = [true] ∧
    (NativeTape.run retProgram 0 [true] retConfig).steps = 0 := by
  simp [retProgram, retConfig, NativeTape.run, NativeTape.Result.steps, Turing.Tape.mk₂]

/-- The native side of the `true` call really halts, and it really read the
one fresh bit it was given. -/
theorem yes_native_stop : (yesCall).native.stop = NativeTape.Stop.halted := by
  have h := (retRun_halted true).1
  simpa [yesCall, retCall, ReturnCall.native] using h

/-- Verifies the `yes_native_bits` regression under its original hypotheses. -/
theorem yes_native_bits : (yesCall).native.bits = [true] ∧ (yesCall).native.steps = 1 := by
  have h := (retRun_halted true).2
  simpa [yesCall, retCall, ReturnCall.native] using h

/-- Verifies the `no_native_stop` regression under its original hypotheses. -/
theorem no_native_stop : (noCall).native.stop = NativeTape.Stop.halted := by
  have h := (retRun_halted false).1
  simpa [noCall, retCall, ReturnCall.native] using h

/-- Verifies the `no_native_bits` regression under its original hypotheses. -/
theorem no_native_bits : (noCall).native.bits = [false] ∧ (noCall).native.steps = 1 := by
  have h := (retRun_halted false).2
  simpa [noCall, retCall, ReturnCall.native] using h

/-- The decoder of the actual halted configuration returns the value the
native side really computed. -/
theorem yes_native_decode : (yesCall).decoded (yesCall).native = some true := by
  rw [ReturnCall.decoded, yes_native_stop]
  simp [yesCall, retCall, ReturnCall.native, retDecode, retProgram, retConfig, NativeTape.run,
    NativeTape.advance, NativeTape.Result.prepend, Turing.Tape.mk₂]

/-- Verifies the `no_native_decode` regression under its original hypotheses. -/
theorem no_native_decode : (noCall).decoded (noCall).native = some false := by
  rw [ReturnCall.decoded, no_native_stop]
  simp [noCall, retCall, ReturnCall.native, retDecode, retProgram, retConfig, NativeTape.run,
    NativeTape.advance, NativeTape.Result.prepend, Turing.Tape.mk₂]

/-! ### The returned value selects the quantum continuation -/

example : ((yesCall).run measuredFeedbackFlip (retPaths [true] 2)).value = some true := by
  exact (run_returned (O := measuredFeedbackFlip) (retPaths [true] 2) yes_native_stop
    yes_native_decode).1

example : ((noCall).run measuredFeedbackFlip (retPaths [false] 2)).value = some false := by
  exact (run_returned (O := measuredFeedbackFlip) (retPaths [false] 2) no_native_stop
    no_native_decode).1

-- The two runs really select different quantum operators: the returned value
-- steers the quantum side, which the frozen bridge could not do.
example :
    ((yesCall).run measuredFeedbackFlip (retPaths [true] 2)).leaf.map
        (fun t => t.operator) = some measuredFeedbackFlip ∧
      ((noCall).run measuredFeedbackFlip (retPaths [false] 2)).leaf.map
        (fun t => t.operator) = some 1 := by
  have h1 := (run_returned (O := measuredFeedbackFlip) (retPaths [true] 2) yes_native_stop
    yes_native_decode).2.1
  have h2 := (run_returned (O := measuredFeedbackFlip) (retPaths [false] 2) no_native_stop
    no_native_decode).2.1
  simp only [yesCall, noCall] at h1 h2 ⊢
  rw [h1, h2]
  simp [retPaths, HybridProgram.Path.record, HybridLeaf.quantum]

/-! ### The joint branch is the selected continuation's own instrument branch -/

example :
    ∃ i : Fin (yesProgram).leafCount,
      (yesProgram).leaf measuredFeedbackFlip i = ((retPaths [true] 2) true).record measuredFeedbackFlip ∧
      ((yesCall).run measuredFeedbackFlip (retPaths [true] 2)).branch measuredFeedbackInput =
        ((yesProgram).instrument measuredFeedbackFlip
          (by simp [measuredFeedbackFlip_unitary])
          (by simp [yesProgram, HybridProgram.Legal, measuredFeedbackFlip_unitary])).branch i
            measuredFeedbackInput := by
  obtain ⟨i, hi, hbr⟩ := run_branch_eq_instrument
    (O := measuredFeedbackFlip)
    (by simp [measuredFeedbackFlip_unitary])
    (by simp [retCall, yesProgram, noProgram, HybridProgram.Legal,
      measuredFeedbackFlip_unitary])
    (retPaths [true] 2) yes_native_stop yes_native_decode measuredFeedbackInput
  exact ⟨i, hi, hbr⟩

/-! ### The joint law is a probability law over one fair source -/

example :
    (∑' z : JointOutcome (Option Bool) RetState 2 Bool Bool,
      (jointLaw yesCall measuredFeedbackFlip
        (by simp [measuredFeedbackFlip_unitary])
        (by simp [yesCall, retCall, yesProgram, noProgram, HybridProgram.Legal,
          measuredFeedbackFlip_unitary])
        measuredFeedbackInput measuredFeedbackInput_density.1) z) = 1 :=
  jointLaw_total (by simp [measuredFeedbackFlip_unitary])
    (by simp [yesCall, retCall, yesProgram, noProgram, HybridProgram.Legal,
      measuredFeedbackFlip_unitary])
    measuredFeedbackInput measuredFeedbackInput_density.1

-- The native mass of the halt is exactly the fair weight of the one fresh

-- bit the native side read.

/-- Verifies the `yes_native_mass` regression under its original hypotheses. -/
theorem yes_native_mass :
    (NativeTape.terminalLaw retProgram retConfig) (some (yesCall).native) = (1 / 2 : ℝ≥0∞) := by
  have hmem : (yesCall).native ∈ (NativeTape.law retProgram 2 retConfig).support := by
    rw [NativeTape.mem_support_law_iff]
    have hrun : (yesCall).native = NativeTape.run retProgram 2 [true] retConfig := rfl
    have hbits : (yesCall).native.bits = [true] := yes_native_bits.1
    have hunread : (yesCall).native.unread = [] := by
      rw [hrun]
      simp [retProgram, retConfig, NativeTape.run, NativeTape.advance,
        NativeTape.Result.prepend, Turing.Tape.mk₂]
    refine ⟨?_, hunread, ?_⟩
    · rw [hbits, hrun]
    · rw [hrun]
      simp [retProgram, retConfig, NativeTape.run, NativeTape.advance,
        NativeTape.Result.prepend, Turing.Tape.mk₂]
  have hsup : some (yesCall).native ∈ (NativeTape.terminalLaw retProgram retConfig).support :=
    (NativeTape.terminalLaw_support_some retProgram retConfig (yesCall).native).mpr
      ⟨yes_native_stop, 2, hmem⟩
  rw [NativeTape.terminalLaw_some, haltedMass_weight retProgram retConfig (yesCall).native hsup]
  simp [yes_native_bits]

/-! ### The joint resources are three clocks of the same run -/

example :
    ((yesCall).run measuredFeedbackFlip (retPaths [true] 2)).clocks.nativeSteps = 1 ∧
    ((yesCall).run measuredFeedbackFlip (retPaths [true] 2)).clocks.nativeBits = 1 ∧
    ((yesCall).run measuredFeedbackFlip (retPaths [true] 2)).clocks.quantum =
      ⟨0, 1, 0, 0⟩ := by
  obtain ⟨h1, h2, h3, _, _, _, _⟩ :=
    run_ledger_of_returned (O := measuredFeedbackFlip) (retPaths [true] 2)
      yes_native_stop yes_native_decode
  have hsteps : (retCall [true] 2).native.steps = 1 := by
    simpa only [yesCall] using yes_native_bits.2
  have hbits : (retCall [true] 2).native.bits.length = 1 := by
    have hb : (retCall [true] 2).native.bits = [true] := by
      simpa only [yesCall] using yes_native_bits.1
    simp [hb]
  simp only [yesCall]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; exact hsteps
  · rw [h2]; exact hbits
  · rw [h3]
    simp [retPaths, HybridProgram.Path.record, HybridLeaf.quantum, HybridLeaf.counts]

-- The native side never exceeds its own fuel budget.
example : (yesCall).native.steps ≤ (yesCall).budget := by
  exact run_native_steps_le

/-! ### The failure branch: a fuel-suspended call returns nothing -/


theorem fuel_native_stop : (fuelCall).native.stop = NativeTape.Stop.fuel := by
  have h := retRun_fuel.1
  simpa [fuelCall, retCall, ReturnCall.native] using h

-- The fresh bit the suspended call never read is still unread, and the native

-- configuration is kept, so the call can be resumed.

/-- Verifies the `fuel_native_unread` regression under its original hypotheses. -/
theorem fuel_native_unread : (fuelCall).native.unread = [true] := by
  have h := retRun_fuel.2.1
  simpa [fuelCall, retCall, ReturnCall.native] using h

example :
    ((fuelCall).run measuredFeedbackFlip (retPaths [true] 0)).value = none ∧
      ((fuelCall).run measuredFeedbackFlip (retPaths [true] 0)).leaf = none ∧
      ((fuelCall).run measuredFeedbackFlip (retPaths [true] 0)).branch measuredFeedbackInput = 0 ∧
      ((fuelCall).run measuredFeedbackFlip (retPaths [true] 0)).clocks.quantum =
        HybridCounts.zero := by
  have hstop : (retCall [true] 0).native.stop = NativeTape.Stop.fuel := by
    simpa only [fuelCall] using fuel_native_stop
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _⟩ :=
    run_suspended (O := measuredFeedbackFlip) (retPaths [true] 0) (by rw [hstop]; simp)
      measuredFeedbackInput
  simp only [fuelCall] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  exact ⟨h1, h2, h4, h8⟩

/-! ### The degenerate case: a constant decoder -/

/-- A call whose decoder always returns the same value: the return channel
carries no information, and the same continuation is selected whatever the
native side did. -/
noncomputable def constCall : ReturnCall (Option Bool) RetState 2 Bool Bool where
  program := retProgram
  budget := 2
  bits := [true]
  config := retConfig
  decode := fun _ => some true
  next := fun b => if b then yesProgram else noProgram
  decodeWidth := fun _ => 1

example : (constCall).selected (constCall).native = some yesProgram := by
  refine selected_of_constant_decode (c := constCall) (r := (constCall).native) (v := true)
    (fun _ => rfl) ?_
  simp [constCall, ReturnCall.native, retProgram, retConfig, NativeTape.run,
    NativeTape.advance, NativeTape.Result.prepend, Turing.Tape.mk₂]

/-! ### The separated clocks of the same run -/

/-- The states of the head-moving program. -/
inductive MoveState where
  /-- The native side moves the head one cell to the right. -/
  | start
  /-- The head has moved; the native side now reads the fresh bit. -/
  | moved
  /-- The native side read `true` and wrote it to the tape. -/
  | yes
  /-- The native side read `false` and wrote it to the tape. -/
  | no
  deriving DecidableEq, Repr, Inhabited

/-- A native program that moves the head once before it reads the fair bit.

It does the same work as `retProgram` and returns the same value, but the head
motion it performs makes its CPU time strictly larger than its instruction
count: the two clocks are not the same counter. -/
def moveProgram : NativeTape.Program (Option Bool) MoveState := fun s _ => match s with
  | .start => .det MoveState.moved (Turing.TM0.Stmt.move Turing.Dir.right)
  | .moved => .coin (fun b => if b then (.yes, .write (some true)) else (.no, .write (some false)))
  | .yes => .halt
  | .no => .halt

/-- The initial native configuration of the head-moving program. -/
def moveConfig : Turing.TM0.Cfg (Option Bool) MoveState :=
  ⟨.start, Turing.Tape.mk₂ [] []⟩

/-- The decoder of the halted native configuration of the head-moving program. -/
def moveDecode (cfg : Turing.TM0.Cfg (Option Bool) MoveState) : Option Bool :=
  match cfg.q with
  | .yes => some true
  | .no => some false
  | _ => none

/-- The head-moving call: the native side moves the head, reads the fresh bit
and returns it, and the returned bit selects the quantum continuation. -/
noncomputable def moveCall : ReturnCall (Option Bool) MoveState 2 Bool Bool where
  program := moveProgram
  budget := 2
  bits := [true]
  config := moveConfig
  decode := moveDecode
  next := fun b => if b then yesProgram else noProgram
  decodeWidth := fun _ => 1

/-- The executed path of each selected continuation of the head-moving call. -/
noncomputable def movePaths : ∀ b : Bool, HybridProgram.Path ((moveCall).next b) :=
  fun b => match b with
    | true => .step (.gate measuredFeedbackFlip) (.ret true)
    | false => .ret false

/-- A call whose return channel is eight bits wide instead of one: the quantum
side of the run is exactly the same, only the communication clock changes. -/
noncomputable def wideCall : ReturnCall (Option Bool) RetState 2 Bool Bool where
  program := retProgram
  budget := 2
  bits := [true]
  config := retConfig
  decode := retDecode
  next := fun b => if b then yesProgram else noProgram
  decodeWidth := fun _ => 8

/-- The executed path of each selected continuation of the wide call. -/
noncomputable def widePaths : ∀ b : Bool, HybridProgram.Path ((wideCall).next b) :=
  fun b => match b with
    | true => .step (.gate measuredFeedbackFlip) (.ret true)
    | false => .ret false

/-- The quantum clock of the narrow call: one gate, no oracle query, no
measurement and no fair-bit read. -/
theorem yesQuantum : ((yesCall).run measuredFeedbackFlip (retPaths [true] 2)).clocks.quantum =
    ⟨0, 1, 0, 0⟩ := by
  obtain ⟨_, _, hq, _, _, _, _⟩ :=
    run_ledger_of_returned (O := measuredFeedbackFlip) (retPaths [true] 2)
      yes_native_stop yes_native_decode
  simp only [yesCall] at hq ⊢
  rw [hq]
  simp [retPaths, HybridProgram.Path.record, HybridLeaf.quantum, HybridLeaf.counts]

/-- The quantum clock of the wide call is the same quantum clock: the width of
the return channel does not enter the quantum side of the run. -/
theorem wideQuantum : ((wideCall).run measuredFeedbackFlip widePaths).clocks.quantum =
    ⟨0, 1, 0, 0⟩ := by
  have hstop : (wideCall).native.stop = NativeTape.Stop.halted := by
    decide
  have hdec : (wideCall).decoded (wideCall).native = some true := by
    rw [ReturnCall.decoded, hstop]
    decide
  obtain ⟨_, _, hq, _, _, _, _⟩ :=
    run_ledger_of_returned (O := measuredFeedbackFlip) widePaths hstop hdec
  simp only [wideCall] at hq ⊢
  rw [hq]
  simp [widePaths, HybridProgram.Path.record, HybridLeaf.quantum, HybridLeaf.counts]

/-- **The separated clocks of one real run.** The native instruction count, the
native CPU time, the native fresh-port reads, the oracle queries, the peak
native workspace, the peak quantum space and the classical bits of the return
channel are all read off the *same* run, and each of them has its own value.

The native side of this run never moves the head, so here the CPU clock and
the instruction clock coincide -- the degenerate case of the separation. -/
example :
    ((yesCall).run measuredFeedbackFlip (retPaths [true] 2)).clocks.nativeSteps = 1 ∧
    ((yesCall).run measuredFeedbackFlip (retPaths [true] 2)).clocks.nativeCpu = 1 ∧
    ((yesCall).run measuredFeedbackFlip (retPaths [true] 2)).clocks.nativeBits = 1 ∧
    ((yesCall).run measuredFeedbackFlip (retPaths [true] 2)).clocks.nativeSpace = 1 ∧
    ((yesCall).run measuredFeedbackFlip (retPaths [true] 2)).clocks.quantumSpace = 2 ∧
    ((yesCall).run measuredFeedbackFlip (retPaths [true] 2)).clocks.communication = 1 ∧
    ((yesCall).run measuredFeedbackFlip (retPaths [true] 2)).clocks.queries = 0 := by
  obtain ⟨hsteps, hbits, _, hcpu, hspace, hqspace, hcomm⟩ :=
    run_ledger_of_returned (O := measuredFeedbackFlip) (retPaths [true] 2)
      yes_native_stop yes_native_decode
  simp only [yesCall] at hsteps hbits hcpu hspace hqspace hcomm ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsteps]; decide
  · rw [hcpu]; decide
  · rw [hbits]; decide
  · rw [hspace, nativePeakSpace, NativeTape.cursorTrace]
    have htrace : (retCall [true] 2).native.trace = [(retConfig, some true)] := rfl
    rw [htrace, List.scanl_cons, List.scanl_nil]
    change ([0, 0] : List ℤ).eraseDups.length = 1
    decide +kernel
  · rw [hqspace]
  · rw [hcomm]; decide
  · have hq : ((yesCall).run measuredFeedbackFlip (retPaths [true] 2)).clocks.queries = 0 := by
      simp [Ledger.queries, yesQuantum]
    exact hq

/-- **The CPU clock and the instruction clock really separate.** The
head-moving program executes two native instructions, but its CPU time is
three: the head motion it performs is charged on its own clock. Its peak
native workspace is two cells, against the one cell of the head-still program. -/
example :
    ((moveCall).run measuredFeedbackFlip movePaths).clocks.nativeSteps = 2 ∧
    ((moveCall).run measuredFeedbackFlip movePaths).clocks.nativeCpu = 3 ∧
    ((moveCall).run measuredFeedbackFlip movePaths).clocks.nativeSpace = 2 := by
  have hstop : (moveCall).native.stop = NativeTape.Stop.halted := by
    decide
  have hdec : (moveCall).decoded (moveCall).native = some true := by
    rw [ReturnCall.decoded, hstop]
    decide
  obtain ⟨hsteps, _, _, hcpu, hspace, _, _⟩ :=
    run_ledger_of_returned (O := measuredFeedbackFlip) movePaths hstop hdec
  refine ⟨?_, ?_, ?_⟩
  · rw [hsteps]; decide
  · rw [hcpu]; decide
  · rw [hspace, nativePeakSpace, NativeTape.cursorTrace]
    have htrace : moveCall.native.trace =
        [(moveConfig, none), (NativeTape.advance moveConfig (.moved, .move .right), some true)] := rfl
    rw [htrace, List.scanl_cons, List.scanl_cons, List.scanl_nil]
    change ([0, 1, 1] : List ℤ).eraseDups.length = 2
    decide +kernel

/-- **The communication clock is a channel width, not a quantum cost.** The
wide call runs exactly the same quantum continuation as the narrow one and does
the same native work, but its return channel is eight bits wide. -/
example :
    ((wideCall).run measuredFeedbackFlip widePaths).clocks.communication = 8 ∧
    ((wideCall).run measuredFeedbackFlip widePaths).clocks.quantum = ⟨0, 1, 0, 0⟩ ∧
    ((wideCall).run measuredFeedbackFlip widePaths).clocks.nativeCpu = 1 ∧
    ((yesCall).run measuredFeedbackFlip (retPaths [true] 2)).clocks.communication = 1 := by
  have hstop : (wideCall).native.stop = NativeTape.Stop.halted := by
    decide
  have hdec : (wideCall).decoded (wideCall).native = some true := by
    rw [ReturnCall.decoded, hstop]
    decide
  obtain ⟨_, _, _, hcpu, _, _, hcomm⟩ :=
    run_ledger_of_returned (O := measuredFeedbackFlip) widePaths hstop hdec
  obtain ⟨_, _, _, _, _, _, hcomm'⟩ :=
    run_ledger_of_returned (O := measuredFeedbackFlip) (retPaths [true] 2)
      yes_native_stop yes_native_decode
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcomm]; decide
  · exact wideQuantum
  · rw [hcpu]; decide
  · have hq : ((retCall [true] 2).run measuredFeedbackFlip (retPaths [true] 2)).clocks.communication = 1 := by
      rw [hcomm']; decide
    exact hq

/-- **The failure branch keeps the native clocks and clears the quantum ones.**
A call that runs out of fuel did no native work at all, carried nothing over
the return channel, and left the quantum clock empty; the native workspace
still holds the head cell. -/
example :
    ((fuelCall).run measuredFeedbackFlip (retPaths [true] 0)).clocks.nativeSteps = 0 ∧
    ((fuelCall).run measuredFeedbackFlip (retPaths [true] 0)).clocks.nativeCpu = 0 ∧
    ((fuelCall).run measuredFeedbackFlip (retPaths [true] 0)).clocks.nativeBits = 0 ∧
    ((fuelCall).run measuredFeedbackFlip (retPaths [true] 0)).clocks.nativeSpace = 1 ∧
    ((fuelCall).run measuredFeedbackFlip (retPaths [true] 0)).clocks.communication = 0 ∧
    ((fuelCall).run measuredFeedbackFlip (retPaths [true] 0)).clocks.quantum =
      HybridCounts.zero := by
  have hstop : (retCall [true] 0).native.stop = NativeTape.Stop.fuel := by
    simpa only [fuelCall] using fuel_native_stop
  obtain ⟨_, _, _, _, _, hsteps, hbits, hquant, hcpu, hspace, _, hcomm⟩ :=
    run_suspended (O := measuredFeedbackFlip) (retPaths [true] 0) (by rw [hstop]; simp)
      measuredFeedbackInput
  simp only [fuelCall] at hsteps hbits hquant hcpu hspace hcomm ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsteps]; decide
  · rw [hcpu]; decide
  · rw [hbits]; decide
  · rw [hspace, nativePeakSpace, NativeTape.cursorTrace]
    have htrace : (retCall [true] 0).native.trace = [] := rfl
    rw [htrace, List.scanl_nil]
    decide +kernel
  · rw [hcomm]
  · exact hquant

end NativeHybridCallReturnRegression

end QatlibTests.ExecutionRemainderCompletionCoreRegression
