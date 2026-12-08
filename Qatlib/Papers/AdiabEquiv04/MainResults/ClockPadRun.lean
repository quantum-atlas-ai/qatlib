/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPadStages
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPaddingAssembly

@[expose] public section

/-!
# Run the complete identity-padding controller on an original gate word

For a positive reciprocal budget, the fixed controller reads the
original label and wire word, then writes the padded word for
[AharonovEtAl2007Adiabatic], Lemma 3.10. Every stage continues from the
actual terminal tapes of the preceding stage.
-/

set_option autoImplicit false

open Turing StateTransition

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Resolve a concrete port placement at a native padding boundary. -/
local macro "pad_ports" : tactic => `(tactic| (
  first | unfold ClockPad.moveCfg | unfold ClockPad.copyCfg | unfold ClockPad.repCfg | unfold ClockPad.pairCfg
  unfold ClockPad.flat ClockTape.configuration
  congr 1
  first | rw [ClockTape.tapes_three] | rw [ClockTape.tapes_four]
  funext i
  fin_cases i <;>
    simp [ClockTape.overlay,
      ClockPad.movePorts, ClockPad.copyPorts, ClockPad.repeatPorts, ClockPad.pairPorts,
      ClockPad.ports, ClockPad.counter, ClockPad.words,
      ClockPrefix.cfg, ClockPrefix.tapes, ClockCopy.cfg, ClockCopy.tapes, ClockPairPrefix.cfg,
      ClockRepeat.cfg, ClockRepeat.tapes, ClockTape.tapes] <;> rfl))

namespace ClockPad

/-- Transport a run across equality of its initial and terminal configurations. -/
theorem At.recfg {A : Type} {marker identity : A} {isTag isMark : A → Bool} {n : ℕ}
    {a b a' b' : TM2.Cfg (fun _ : Tape => A) Label (Option A)}
    (h : At marker identity isTag isMark n a b) (ha : a = a') (hb : b = b') :
    At marker identity isTag isMark n a' b' := ha ▸ hb ▸ h

/-- One native transition is an execution of length one. -/
theorem At.one {A : Type} {marker identity : A} {isTag isMark : A → Bool}
    {a b : TM2.Cfg (fun _ : Tape => A) Label (Option A)}
    (h : TM2.step (program marker identity isTag isMark) a = some b) :
    At marker identity isTag isMark 1 a b := h

/-- The controller writes every fixed seed in its initial native transition. -/
theorem seed_run {A : Type} (marker identity : A) (isTag isMark : A → Bool)
    (source : List A) (q : ℕ) :
    At marker identity isTag isMark 1 (inputCfg marker source q)
      (flat (some (moveLabel .load false))
        [(0, source), (6, List.replicate (q - 1) marker), (7, [marker, marker]),
          (8, [marker]), (12, [identity])]) := by
  apply At.one
  simp only [inputCfg, flat, startLabel, program, TM2.step, TM2.stepAux]
  apply congrArg some
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A halted local program continues in the fixed controller's final halt instruction. -/
theorem finish_run {A : Type} (marker identity : A) (isTag isMark : A → Bool)
    (ws : List (Tape × List A)) :
    At marker identity isTag isMark 1 (flat (some finishLabel) ws) (flat none ws) :=
  At.one rfl

end ClockPad

namespace WireNormalize.ClockFrame
namespace SourceCircuit

/-- The exact leftover wire suffix simply remains on a work tape after padding. -/
def padRest {g : ℕ} (c : SourceCircuit g) : List (Symbol g) :=
  (inputCode c.keys.tail).map RawCoeffCompiler.rawEncode

set_option maxHeartbeats 600000 in
/-- The common padding controller produces the exact compiled input, counting every transition. -/
theorem pad_machine {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q) (identity : Fin g) :
    let pc := c.padded q hq identity
    ClockPad.At fallback (tagSymbol identity) isTag RawCoeffCompiler.rawDecode
      (1 + c.padWork q + 1) (ClockPad.inputCfg fallback c.input q)
      (ClockPad.outputCfg fallback (tagSymbol identity) c.padRest c.pairWord pc.input q) := by
  intro pc
  let tag := tagSymbol identity
  let raw := RawCoeffCompiler.rawDecode (g := g)
  let count := c.paddedLength q - c.length
  let initial := List.replicate (q - 1) (fallback (g := g))
  let budget := List.replicate (2 * q - 1) (fallback (g := g))
  let pads := List.replicate count (fallback (g := g))
  let addr := (inputCode (List.replicate count c.firstPair)).map (RawCoeffCompiler.rawEncode (g := g))
  let ids := List.replicate count tag
  let idle : List (ClockPad.Tape × List (Symbol g)) :=
    [(4, c.padRest), (5, c.pairWord), (7, [fallback, fallback]), (8, budget), (12, [tag])]
  let loaded := ClockPad.flat (some (ClockPad.moveLabel .load false))
    [(0, c.input), (6, initial), (7, [fallback, fallback]), (8, [fallback]), (12, [tag])]
  let tags := ClockPad.flat (some (ClockPad.copyLabel .tags false))
    [(0, c.wireWord), (2, c.tagWord), (6, initial), (7, [fallback, fallback]), (8, [fallback]), (12, [tag])]
  let wire := ClockPad.flat (some (ClockPad.copyLabel .wires false))
    [(0, c.wireWord), (2, c.tagWord), (3, c.tagWord), (6, initial), (7, [fallback, fallback]),
      (8, [fallback]), (12, [tag])]
  let read := ClockPad.flat (some (ClockPad.pairLabel (some (true, false))))
    [(0, c.wireWord), (2, c.tagWord), (3, c.tagWord), (4, c.wireWord), (6, initial),
      (7, [fallback, fallback]), (8, [fallback]), (12, [tag])]
  let seed := ClockPad.flat (some (ClockPad.repLabel .budget none))
    [(0, c.wireWord), (2, c.tagWord), (3, c.tagWord), (4, c.padRest), (5, c.pairWord),
      (6, initial), (7, [fallback, fallback]), (8, [fallback]), (12, [tag])]
  let tally := ClockPad.flat (some (ClockPad.repLabel .count none))
    ([(0, c.wireWord), (2, c.tagWord), (3, c.tagWord)] ++ idle)
  let duplicate := ClockPad.flat (some (ClockPad.copyLabel .pads false))
    ([(0, c.wireWord), (2, c.tagWord), (9, pads)] ++ idle)
  let repeatAddr := ClockPad.flat (some (ClockPad.repLabel .address none))
    ([(0, c.wireWord), (2, c.tagWord), (9, pads), (10, pads)] ++ idle)
  let repeatTag := ClockPad.flat (some (ClockPad.repLabel .identity none))
    ([(0, c.wireWord), (2, c.tagWord), (10, pads), (11, addr)] ++ idle)
  let pushWire := ClockPad.flat (some (ClockPad.moveLabel .wireFront false))
    ([(0, c.wireWord), (2, c.tagWord), (11, addr), (13, ids)] ++ idle)
  let pushId := ClockPad.flat (some (ClockPad.moveLabel .idFront false))
    ([(2, c.tagWord), (11, c.wireWord ++ addr), (13, ids)] ++ idle)
  let pushTag := ClockPad.flat (some (ClockPad.moveLabel .tagFront false))
    ([(2, c.tagWord), (11, ids ++ (c.wireWord ++ addr))] ++ idle)
  let finish := ClockPad.flat (some ClockPad.finishLabel) ((11, pc.input) :: idle)
  have h₀ : ClockPad.At fallback tag isTag raw 1 (ClockPad.inputCfg fallback c.input q) loaded :=
    ClockPad.seed_run fallback tag isTag raw c.input q
  have h₁ : ClockPad.At fallback tag isTag raw (2 * c.length + 2) loaded tags := by
    refine (ClockPad.move_stage fallback tag isTag raw .load loaded.stk c.split_source).recfg ?_ ?_
    all_goals
      dsimp only [loaded, tags, initial]
      pad_ports
  have h₂ : ClockPad.At fallback tag isTag raw (2 * c.tagWord.length + 2) tags wire := by
    refine (ClockPad.copy_stage fallback tag isTag raw .tags tags.stk
      (ClockPadCount.copy_tags fallback c.tagWord)).recfg ?_ ?_
    all_goals
      dsimp only [tags, wire, initial]
      pad_ports
  have h₃ : ClockPad.At fallback tag isTag raw (2 * c.wireWord.length + 2) wire read := by
    refine (ClockPad.copy_stage fallback tag isTag raw .wires wire.stk c.copy_wire).recfg ?_ ?_
    all_goals
      dsimp only [wire, read, initial]
      pad_ports
  have h₄ : ClockPad.At fallback tag isTag raw (2 * c.pairWord.length + 1) read seed := by
    refine (ClockPad.pair_stage fallback tag isTag raw read.stk c.read_seed).recfg ?_ ?_
    all_goals
      dsimp only [read, seed, initial]
      pad_ports
  have h₅ : ClockPad.At fallback tag isTag raw (ClockPadCount.tickCost q) seed tally := by
    refine (ClockPad.rep_stage fallback tag isTag raw .budget seed.stk
      (ClockPadCount.ticks fallback q hq)).recfg ?_ ?_
    all_goals
      dsimp only [seed, tally, idle, initial, budget]
      pad_ports
  have h₆ : ClockPad.At fallback tag isTag raw (ClockPadCount.padCost c.length q) tally duplicate := by
    refine (ClockPad.rep_stage fallback tag isTag raw .count tally.stk (c.pad_tokens q)).recfg ?_ ?_
    all_goals
      dsimp only [tally, duplicate, idle, pads, budget]
      pad_ports
  have h₇ : ClockPad.At fallback tag isTag raw (2 * count + 2) duplicate repeatAddr := by
    have hh := ClockPadCount.copy_pads (fallback (g := g)) c.length q
    change ClockCopy.At fallback (2 * count + 2) (ClockCopy.cfg (some false) pads [] [])
      (ClockCopy.cfg none pads [] pads) at hh
    refine (ClockPad.copy_stage fallback tag isTag raw .pads duplicate.stk hh).recfg ?_ ?_
    all_goals
      dsimp only [duplicate, repeatAddr, idle]
      pad_ports
  have h₈ : ClockPad.At fallback tag isTag raw (count * (2 * c.pairWord.length + 3) + 1)
      repeatAddr repeatTag := by
    refine (ClockPad.rep_stage fallback tag isTag raw .address repeatAddr.stk (c.wire_tail q)).recfg ?_ ?_
    all_goals
      dsimp only [repeatAddr, repeatTag, idle, addr, pads]
      pad_ports
  have h₉ : ClockPad.At fallback tag isTag raw (5 * count + 1) repeatTag pushWire := by
    refine (ClockPad.rep_stage fallback tag isTag raw .identity repeatTag.stk (c.tag_tail q identity)).recfg ?_ ?_
    all_goals
      dsimp only [repeatTag, pushWire, idle, ids, tag, pads]
      pad_ports
  rcases c.assemble q hq identity with ⟨hw, hi, ht⟩
  have h₁₀ : ClockPad.At fallback tag isTag raw (2 * c.wireWord.length + 2) pushWire pushId := by
    refine (ClockPad.move_stage fallback tag isTag raw .wireFront pushWire.stk hw).recfg ?_ ?_
    all_goals
      dsimp only [pushWire, pushId, idle, addr]
      pad_ports
  have h₁₁ : ClockPad.At fallback tag isTag raw (2 * count + 2) pushId pushTag := by
    refine (ClockPad.move_stage fallback tag isTag raw .idFront pushId.stk hi).recfg ?_ ?_
    all_goals
      dsimp only [pushId, pushTag, idle, addr, ids, tag]
      pad_ports
  have h₁₂ : ClockPad.At fallback tag isTag raw (2 * c.length + 2) pushTag finish := by
    refine (ClockPad.move_stage fallback tag isTag raw .tagFront pushTag.stk ht).recfg ?_ ?_
    all_goals
      dsimp only [pushTag, finish, idle, addr, ids, tag, pc]
      pad_ports
  have h₁₃ : ClockPad.At fallback tag isTag raw 1 finish
      (ClockPad.outputCfg fallback tag c.padRest c.pairWord pc.input q) := by
    refine (ClockPad.finish_run fallback tag isTag raw ((11, pc.input) :: idle)).recfg rfl ?_
    unfold ClockPad.outputCfg ClockPad.flat idle budget
    congr 1
    funext i
    fin_cases i <;> rfl
  have hn : c.tagWord.length = c.length := by simp [tagWord, SourceCircuit.tags]
  rw [hn] at h₂
  have counted := (((((h₀.append h₁).append h₂).append h₃).append h₄).append h₅).append h₆
  have padded := ((counted.append h₇).append h₈).append h₉
  have execution := (((padded.append h₁₀).append h₁₁).append h₁₂).append h₁₃
  simpa only [padWork, count, ← Nat.add_assoc] using execution

end SourceCircuit
end WireNormalize.ClockFrame
end Qatlib.Papers.AdiabEquiv04.MainResults
