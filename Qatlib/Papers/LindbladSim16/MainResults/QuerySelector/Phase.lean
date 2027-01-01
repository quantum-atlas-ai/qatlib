/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SlotLogic.Tests
public import Qatlib.Papers.LindbladSim16.MainResults.RelativePower.Compiled

@[expose] public section

/-!
# Static coefficient phases controlled by computed data
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.QuerySelector

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native (pack pair Placement)

variable {Ω I J K : Type} {n N a b c g h k r s t : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Relative (Device Call Moves Compiled)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Signals bits cellPrice)

variable {Q : Device Ω}
  {A B C : Signals (Ω × I)} {p q : Ω × I → Bool}
  {e f u : Ω → I ↪ Reg n}

open Qatlib.Papers.LindbladSim16.MainResults.QueryLogic (Seen)
open Qatlib.Papers.LindbladSim16.MainResults.SlotLogic (Test layout budget cost)
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open scoped Classical

variable {D m l d : ℕ} {v : Fin D ≃ Reg n} {d₀ : I ↪ Reg b} {ctrl : I → Bool}
  {U V : Ω → Operator D}

/-- A scalar phase without changing the input work bit. -/
def rotation (z : ℂ) (a : Bool) : ℂ := if a then coefficientPhase z else 1

theorem phase_gate [Fintype I] [DecidableEq I] (Q : Device Ω) (hp : Seen e n p) (z : ℂ) :
    Compiled Q e (fun ω => Matrix.diagonal (fun i => rotation z (p (ω,i)))) 1 := by
  obtain ⟨i,_,hi⟩ := hp
  let Z := Matrix.diagonal (rotation z)
  let g : ReflectionGate n := .inl (i,Z)
  have hg : reflectionGateLegal g := Native.diagonal_unit _ (fun a => by
    cases a
    · simp [rotation]
    · exact coefficientPhase_unit _)
  refine ⟨Relative.native Q [g],Relative.native_legal (by simpa [reflectionLegal] using hg),
    le_rfl,fun ω => ?_⟩
  rw [Relative.native_run]
  change _ = pack (e ω) * Matrix.diagonal (fun i => rotation z (p (ω,i)))
  ext y x
  rw [Native.packed_column,reflectionProgramMatrix,reflectionProgramMatrix,Matrix.one_mul,
    Matrix.mul_diagonal,Native.pack_apply]
  change wireGate n i Z y (e ω x) = _
  rw [wireGate_apply]
  by_cases h : y = e ω x
  · subst y
    simp [Z,hi]
  · rw [ite_eq_right h,zero_mul]
    split
    next he =>
      exact Matrix.diagonal_apply_ne _ (fun h' => h (funext fun j => by
        by_cases hj : j=i
        · subst j; exact h'
        · exact he j hj))
    · rfl

/-- Apply a known coefficient phase only when the test holds.
Only elementary gates are needed for this component. -/
theorem phase [Fintype I] [DecidableEq I] (Q : Device Ω)
    (ht : Test Ω d₀ v ctrl a) (z : ℂ) :
    Compiled Q (fun _ => pair (layout Q d₀ n a) v.toEmbedding)
      (fun _ => Matrix.diagonal (fun i : I × Fin D => rotation z (ctrl i.1)))
      (cost Q b n a) := by
  let j := budget Q n a
  let N := 2+(b+n)+j
  have hh := QueryLogic.Net.known Q (ht.increase (show a ≤ j by unfold j budget; omega))
  obtain ⟨f,hf,hs⟩ := hh.execute
  have hu := (phase_gate Q (hs _ rfl) z).around hf
  have hv := hu.routed (P:=fun _ => Native.prefixBits N (fun _ : Fin N => false))
    (fun _ => Native.prefix_place _ _)
  exact (QueryPermutation.system (d:=d₀) (v:=v.toEmbedding) (k:=j) hv).mono
    (by unfold cost j; omega)

end Qatlib.Papers.LindbladSim16.MainResults.QuerySelector
