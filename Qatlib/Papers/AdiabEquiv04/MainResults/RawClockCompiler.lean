/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockMemStages
public import Qatlib.Papers.AdiabEquiv04.MainResults.WireNormBridge

@[expose] public section

/-!
# One finite compiler from raw binary circuit fields

The normalizer's output tape is the endpoint compiler's input tape.
The two stages share the finite control but keep separate working
memory. No recoding or copying is needed at the hand-off.
-/

set_option autoImplicit false

open Turing

namespace Qatlib.Papers.AdiabEquiv04.MainResults

namespace RawCompiler

open WireNormalize

/-- All endpoint tapes apart from its input. -/
abbrev EndExtra := Fin 4 ⊕ ((Fin 3 ⊕ Fin 3) ⊕ Fin 2)

/-- All normalizer tapes apart from its output. -/
abbrev NormExtra := NativeFind.Stack ⊕ Fin 4

/-- The normalizer stage shares one tape with the endpoint stage. -/
abbrev Stack := NativeNorm.Stack ⊕ EndExtra

/-- Both native controls and the final halt. -/
abbrev Label := NativeNorm.Label ⊕ (EndpointMachine.Label ⊕ Unit)

/-- The states of the two machines in independent memory components. -/
abbrev Memory := NativeCmp.Memory × Option Bool

/-- The endpoint's shared input is the normalizer's old output. -/
def endOrder : Stack ≃ EndpointMachine.Stack ⊕ NormExtra where
  toFun
    | .inl (.inl q) => .inr (.inl q)
    | .inl (.inr q) => if h : q.val < 4 then .inr (.inr ⟨q.val, h⟩) else .inl (.inl .input)
    | .inr (.inl i) =>
      .inl (.inl (if i = 0 then .index else if i = 1 then .scratch else if i = 2 then .reversed else .output))
    | .inr (.inr tail) => .inl (.inr tail)
  invFun
    | .inl (.inl .input) => .inl (.inr 4)
    | .inl (.inl .index) => .inr (.inl 0)
    | .inl (.inl .scratch) => .inr (.inl 1)
    | .inl (.inl .reversed) => .inr (.inl 2)
    | .inl (.inl .output) => .inr (.inl 3)
    | .inl (.inr tail) => .inr (.inr tail)
    | .inr (.inl q) => .inl (.inl q)
    | .inr (.inr q) => .inl (.inr q.castSucc)
  left_inv s := by
    rcases s with (q | m) | (p | tail)
    · rfl
    · fin_cases m <;> rfl
    · fin_cases p <;> rfl
    · rfl
  right_inv s := by
    rcases s with (p | tail) | (q | m)
    · cases p <;> rfl
    · rfl
    · rfl
    · fin_cases m <;> rfl

/-- Update the normalizer's memory while preserving the endpoint memory. -/
def normWrite (u : Memory) (v : NativeCmp.Memory) : Memory := (v, u.2)

/-- Update the endpoint memory while preserving the normalizer memory. -/
def endpointWrite (u : Memory) (v : Option Bool) : Memory := (u.1, v)

/-- Select the branch for an endpoint-compiler label. -/
def endLabel (label : EndpointMachine.Label) : Label := .inr (.inl label)

/-- The endpoint compiler starts when the normalizer halts. -/
def endEntry : Label := endLabel EndpointMachine.machine.main

/-- The final control halts the complete machine in one transition. -/
def finish : Label := .inr (.inr ())

/-- Preserve each original instruction in its own stack and memory
views, with an exact control hand-off between stages. -/
def program : Label → TM2.Stmt (fun _ : Stack => Bool) Label Memory
  | .inl l =>
    extendBoolStatement Sum.inl Sum.inl endEntry
      (liftMemory Prod.fst normWrite (NativeNorm.program l))
  | .inr (.inl l) =>
    extendBoolStatement (fun k => endOrder.symm (.inl k)) endLabel finish
      (liftMemory Prod.snd endpointWrite (EndpointMachine.program l))
  | .inr (.inr _) => TM2.Stmt.halt

/-- The single finite machine for both stages on the original binary input. -/
abbrev machine : FinTM2 where
  K := Stack
  k₀ := .inl NativeNorm.machine.k₀
  k₁ := endOrder.symm (.inl EndpointMachine.machine.k₁)
  Γ _ := Bool
  Λ := Label
  main := .inl NativeNorm.machine.main
  σ := Memory
  initialState := (NativeCopy.save none, none)
  m := program

/-- Embed the exact normalizer configuration into the complete machine. -/
def normCfg (c : NativeNorm.machine.Cfg) : machine.Cfg :=
  extendBoolConfiguration (Equiv.refl Stack) Sum.inl endEntry (fun _ => [])
    (liftMemCfg (fun v => (v, none)) c)

/-- Embed the exact endpoint configuration with the other tapes empty. -/
def endCfg (c : EndpointMachine.machine.Cfg) : machine.Cfg :=
  extendBoolConfiguration endOrder endLabel finish (fun _ => [])
    (liftMemCfg (fun v => (NativeCopy.save none, v)) c)

/-- Exact executions of the full compiler. -/
def At (steps : ℕ) (a b : machine.Cfg) : Prop :=
  (flip bind machine.step)^[steps] (some a) = some b

/-- Combine two consecutive runs and add their native transition counts. -/
theorem At.append {m n : ℕ} {a b c : machine.Cfg} (h : At m a b) (g : At n b c) :
    At (m + n) a c := by
  unfold At at *
  rw [Nat.add_comm m n, Function.iterate_add_apply, h, g]

/-- The stack cases for the two ways of viewing the shared tapes. -/
local macro "raw_tapes" : tactic => `(tactic|
    (funext k
     rcases k with ((i | j) | m) | (p | ((a | b) | out))
     · fin_cases i <;> rfl
     · fin_cases j <;> rfl
     · fin_cases m <;> rfl
     · fin_cases p <;> rfl
     · fin_cases a <;> rfl
     · fin_cases b <;> rfl
     · fin_cases out <;> rfl))

/-- The combined machine starts on the original normalizer input. -/
private theorem start_cfg (raw : List Bool) :
    normCfg (initList NativeNorm.machine raw) = initList machine raw := by
  unfold normCfg extendBoolConfiguration liftMemCfg initList
  congr 1
  raw_tapes

/-- The same intermediate bits are already on the endpoint input tape. -/
private theorem pass_cfg (bits : List Bool) :
    normCfg (haltList NativeNorm.machine bits) = endCfg (initList EndpointMachine.machine bits) := by
  unfold normCfg endCfg extendBoolConfiguration liftMemCfg haltList initList
  congr 1
  raw_tapes

/-- Finish with only the endpoint output tape populated. -/
private theorem stop_cfg (out : List Bool) :
    At 1 (endCfg (haltList EndpointMachine.machine out)) (haltList machine out) := by
  change machine.step (endCfg (haltList EndpointMachine.machine out)) = some (haltList machine out)
  unfold FinTM2.step endCfg extendBoolConfiguration liftMemCfg haltList
  change some (⟨none, _, _⟩ : machine.Cfg) = _
  congr 1
  congr 1
  raw_tapes

/-- Run the exact binary normalizer in its combined stack and memory view. -/
private theorem run_norm (gates : List WirePair) :
    At (NativeNorm.totalTime gates) (normCfg (initList NativeNorm.machine (inputCode gates)))
      (normCfg (haltList NativeNorm.machine (NativeNorm.outputBits gates))) := by
  have h := lift_mem_run Prod.fst normWrite (fun v => (v, none))
    (fun _ => rfl) (fun _ _ => rfl) NativeNorm.program _ _ _ (NativeNorm.runs gates)
  exact extend_bool_execution (Equiv.refl Stack) Sum.inl endEntry (fun _ => [])
    (fun l => liftMemory Prod.fst normWrite (NativeNorm.program l)) program
    (fun _ => rfl) _ _ _ h

/-- Run the endpoint stage on the shared intermediate tape. -/
private theorem run_endpoint (desc : ℕ × List (ℕ × ℕ)) :
    At (EndpointMachine.totalSteps desc)
      (endCfg (initList EndpointMachine.machine (EndpointMachine.inputBits desc)))
      (endCfg (haltList EndpointMachine.machine (EndpointMachine.outputBits desc))) := by
  have h := lift_mem_run Prod.snd endpointWrite (fun v => (NativeCopy.save none, v))
    (fun _ => rfl) (fun _ _ => rfl) EndpointMachine.program _ _ _ (EndpointMachine.runs desc)
  exact extend_bool_execution endOrder endLabel finish (fun _ => [])
    (fun l => liftMemory Prod.snd endpointWrite (EndpointMachine.program l)) program
    (fun _ => rfl) _ _ _ h

/-- Exact step count of the complete binary compiler. -/
def time (gates : List WirePair) : ℕ :=
  NativeNorm.totalTime gates + EndpointMachine.totalSteps (normalize gates) + 1

/-- Output stream of the normalized circuit's two local endpoint lists. -/
def outputBits (gates : List WirePair) : List Bool :=
  EndpointMachine.outputBits (normalize gates)

/-- One finite machine compiles raw binary wire fields to the exact
local endpoint representation of the wire-renumbered circuit. -/
theorem runs (gates : List WirePair) :
    At (time gates) (initList machine (inputCode gates)) (haltList machine (outputBits gates)) := by
  have h := run_norm gates
  rw [start_cfg, pass_cfg, NativeNorm.output_matches] at h
  exact (h.append (run_endpoint (normalize gates))).append (stop_cfg (outputBits gates))

/-- The complete binary compiler runs in polynomial time. -/
theorem time_le (gates : List WirePair) :
    time gates ≤ 1001 * ((inputCode gates).length + 1) ^ 4 := by
  have h := NativeNorm.staged_time_le gates
  have hpos : 1 ≤ ((inputCode gates).length + 1) ^ 4 :=
    Nat.pow_le_pow_left (by omega : 1 ≤ (inputCode gates).length + 1) 4
  unfold time
  omega

/-- The source wire encoding and the shared endpoint output are
connected by an actual fixed finite machine with a quartic bound. -/
noncomputable def compilerPoly :
    TM2ComputableInPolyTime inputCode (id : List Bool → List Bool) outputBits where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 1001 * (Polynomial.X + 1) ^ 4
  outputsFun gates := {
    steps := time gates
    evals_in_steps := by
      change (flip bind machine.step)^[time gates] (some (initList machine (List.map id (inputCode gates)))) =
        some (haltList machine (List.map id (outputBits gates)))
      rw [List.map_id, List.map_id]
      exact runs gates
    steps_le_m := by simpa using time_le gates
  }

end RawCompiler

end Qatlib.Papers.AdiabEquiv04.MainResults
