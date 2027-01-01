/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Relative.Placement
public import Qatlib.Papers.LindbladSim16.MainResults.Native.Lift

@[expose] public section

/-!
# Coherent changes of physical basis labels for a family of inputs
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Relative

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native (pack pair Placement)

variable {Ω I J K : Type} {n N a b c g h k r s t : ℕ}

variable {Q : Device Ω}

/-- A common gate and query list carrying one code into another.
Intermediate bit labels may depend on the device, the program may
not. -/
def Moves (Q : Device Ω) (e f : Ω → I ↪ Reg n) (g : ℕ) :=
  ∃ l : Plan Q n, Legal l ∧ l.length ≤ g ∧ ∀ ω,
    run ω l * pack (e ω) = pack (f ω)

namespace Moves

variable {e f z : Ω → I ↪ Reg n}

theorem self (Q : Device Ω) (e : Ω → I ↪ Reg n) : Moves Q e e 0 :=
  ⟨[],by simp [Legal],le_rfl,fun _ => by simp [run]⟩

theorem mono (he : Moves Q e f g) (hg : g ≤ h) : Moves Q e f h :=
  let ⟨l,hl,hg',ha⟩ := he
  ⟨l,hl,hg'.trans hg,ha⟩

theorem trans (he : Moves Q e f g) (hf : Moves Q f z h) : Moves Q e z (g+h) := by
  obtain ⟨l,hl,hg,ha⟩ := he
  obtain ⟨u,hu,hh,hb⟩ := hf
  refine ⟨l++u,legal_append.mpr ⟨hl,hu⟩,by rw [List.length_append]; omega,fun ω => ?_⟩
  rw [append,Matrix.mul_assoc,ha,hb]

theorem symm (he : Moves Q e f g) : Moves Q f e g := by
  obtain ⟨l,hl,hg,ha⟩ := he
  refine ⟨adjoint l,legal_adjoint hl,by simpa [adjoint] using hg,fun ω => ?_⟩
  have hu : (run ω l)ᴴ * run ω l = 1 := (unitary ω hl).1
  rw [adjoint_run _ hl,←ha,←Matrix.mul_assoc,hu,Matrix.one_mul]

theorem routed {w : Fin n ↪ Fin N} {P : Ω → Reg n ↪ Reg N}
    (he : Moves Q e f g) (hp : ∀ ω, Placement w (P ω)) :
    Moves Q (fun ω => (e ω).trans (P ω)) (fun ω => (f ω).trans (P ω)) g := by
  obtain ⟨l,hl,hg,ha⟩ := he
  refine ⟨l.map (place w),place_legal hl,by simpa using hg,fun ω => ?_⟩
  rw [←Native.pack_trans,←Matrix.mul_assoc,place_run _ (hp ω) hl,Matrix.mul_assoc,
    ha,Native.pack_trans]

theorem query (p : Call Q n) (e : Ω → I ↪ Reg n) :
    Moves Q e (fun ω => (e ω).trans (p.undo ω).toPerm.toEmbedding) 1 := by
  refine ⟨[.inr p],?_,le_rfl,fun ω => ?_⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    trivial
  · ext i j
    rw [run,run,Matrix.one_mul,Native.packed_column]
    rfl

end Moves

end Qatlib.Papers.LindbladSim16.MainResults.Relative
