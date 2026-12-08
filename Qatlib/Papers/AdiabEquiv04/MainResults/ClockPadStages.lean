/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPadMachine

@[expose] public section

/-!
# Exact stage execution in the shared padding controller

The tape and label embeddings preserve the native execution of every
subprogram and leave its spectator tapes unchanged.
-/

set_option autoImplicit false

open Turing StateTransition

namespace Qatlib.Papers.AdiabEquiv04.MainResults.ClockPad

/-- A sparse tape layout, with every unlisted tape empty. -/
def words {A : Type} : List (Tape × List A) → Tape → List A
  | [] => fun _ => []
  | (p, w) :: ws => fun k => if k = p then w else words ws k

/-- A stage boundary with cleared local memory. -/
def flat {A : Type} (l : Option Label) (ws : List (Tape × List A)) :
    TM2.Cfg (fun _ : Tape => A) Label (Option A) := ⟨l, none, words ws⟩

/-- The raw word and unary predecessor occupy independent input tapes. -/
def inputCfg {A : Type} (marker : A) (source : List A) (q : ℕ) :
    TM2.Cfg (fun _ : Tape => A) Label (Option A) :=
  flat (some startLabel) [(0, source), (6, List.replicate (q - 1) marker)]

/-- The terminal word is ready on tape eleven, separate from the unused work tapes. -/
def outputCfg {A : Type} (marker identity : A) (rest pair result : List A) (q : ℕ) :
    TM2.Cfg (fun _ : Tape => A) Label (Option A) :=
  flat none [(4, rest), (5, pair), (7, [marker, marker]),
    (8, List.replicate (2 * q - 1) marker), (11, result), (12, [identity])]

/-- Embed the move's source, work and destination tapes into the padding machine. -/
def moveCfg {A : Type} (m : Move) (ext : Tape → List A)
    (q : TM2.Cfg (fun _ : Fin 3 => A) Bool (Option A)) :
    TM2.Cfg (fun _ : Tape => A) Label (Option A) :=
  ClockTape.configuration id (ClockTape.threeOrder (movePorts m) (move_ports m))
    (moveLabel m) (moveDone m) (fun k => ext k.val) q

/-- Embed the copier's three tapes into the padding machine. -/
def copyCfg {A : Type} (m : Copy) (ext : Tape → List A)
    (q : TM2.Cfg (fun _ : Fin 3 => A) Bool (Option A)) :
    TM2.Cfg (fun _ : Tape => A) Label (Option A) :=
  ClockTape.configuration id (ClockTape.threeOrder (copyPorts m) (copy_ports m))
    (copyLabel m) (copyDone m) (fun k => ext k.val) q

/-- Embed the repeat loop with its extra counter tape. -/
def repCfg {A : Type} (m : Repeat) (ext : Tape → List A)
    (q : TM2.Cfg (fun _ : ClockRepeat.Tape => A) (Option Bool) (Option A)) :
    TM2.Cfg (fun _ : Tape => A) Label (Option A) :=
  ClockTape.configuration id (ClockTape.fourOrder (repeatPorts m) (repeat_ports m) (counter m))
    (repLabel m) (repDone m) (fun k => ext k.val.val) q

/-- Embed the pair reader and pass its original suffix untouched to the next phase. -/
def pairCfg {A : Type} (ext : Tape → List A)
    (q : TM2.Cfg (fun _ : Fin 3 => A) ClockPairPrefix.Label (Option A)) :
    TM2.Cfg (fun _ : Tape => A) Label (Option A) :=
  ClockTape.configuration id (ClockTape.threeOrder pairPorts pair_ports)
    pairLabel (repLabel .budget none) (fun k => ext k.val) q

/-- A move witnesses an identical native transition count in the padding machine. -/
theorem move_stage {A : Type} (marker identity : A) (isTag isMark : A → Bool) (m : Move)
    (ext : Tape → List A) {steps : ℕ} {a b : TM2.Cfg (fun _ : Fin 3 => A) Bool (Option A)}
    (h : ClockPrefix.At marker (accept isTag m) steps a b) :
    At marker identity isTag isMark steps (moveCfg m ext a) (moveCfg m ext b) :=
  ClockTape.run id id (fun _ => rfl) (ClockTape.threeOrder (movePorts m) (move_ports m))
    (moveLabel m) (moveDone m) (fun k => ext k.val) (ClockPrefix.program marker (accept isTag m))
    (program marker identity isTag isMark) (fun _ => rfl) steps a b h

/-- A copy witnesses an identical native transition count in the padding machine. -/
theorem copy_stage {A : Type} (marker identity : A) (isTag isMark : A → Bool) (m : Copy)
    (ext : Tape → List A) {steps : ℕ} {a b : TM2.Cfg (fun _ : Fin 3 => A) Bool (Option A)}
    (h : ClockCopy.At marker steps a b) :
    At marker identity isTag isMark steps (copyCfg m ext a) (copyCfg m ext b) :=
  ClockTape.run id id (fun _ => rfl) (ClockTape.threeOrder (copyPorts m) (copy_ports m))
    (copyLabel m) (copyDone m) (fun k => ext k.val) (ClockCopy.program marker)
    (program marker identity isTag isMark) (fun _ => rfl) steps a b h

/-- The repeat loop witnesses an identical native transition count in the padding machine. -/
theorem rep_stage {A : Type} (marker identity : A) (isTag isMark : A → Bool) (m : Repeat)
    (ext : Tape → List A) {steps : ℕ}
    {a b : TM2.Cfg (fun _ : ClockRepeat.Tape => A) (Option Bool) (Option A)}
    (h : ClockRepeat.At marker steps a b) :
    At marker identity isTag isMark steps (repCfg m ext a) (repCfg m ext b) :=
  ClockTape.run id id (fun _ => rfl) (ClockTape.fourOrder (repeatPorts m) (repeat_ports m) (counter m))
    (repLabel m) (repDone m) (fun k => ext k.val.val) (ClockRepeat.program marker)
    (program marker identity isTag isMark) (fun l => by
      simp only [repLabel, program, ClockTape.four_order_symm]) steps a b h

/-- The first-pair reader witnesses an identical native transition count in the padding machine. -/
theorem pair_stage {A : Type} (marker identity : A) (isTag isMark : A → Bool)
    (ext : Tape → List A) {steps : ℕ}
    {a b : TM2.Cfg (fun _ : Fin 3 => A) ClockPairPrefix.Label (Option A)}
    (h : ClockPairPrefix.At marker isMark steps a b) :
    At marker identity isTag isMark steps (pairCfg ext a) (pairCfg ext b) :=
  ClockTape.run id id (fun _ => rfl) (ClockTape.threeOrder pairPorts pair_ports) pairLabel
    (repLabel .budget none) (fun k => ext k.val) (ClockPairPrefix.program marker isMark)
    (program marker identity isTag isMark) (fun _ => rfl) steps a b h

end Qatlib.Papers.AdiabEquiv04.MainResults.ClockPad
