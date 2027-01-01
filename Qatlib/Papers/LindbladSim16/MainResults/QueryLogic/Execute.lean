/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.QueryLogic.Derived
public import Qatlib.Papers.LindbladSim16.MainResults.QueryLogic.Lookup
public import Qatlib.Papers.LindbladSim16.MainResults.Wires.Sign

@[expose] public section

/-!
# Clean ordinary ancillas for a uniform oracle network
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.QueryLogic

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

/-- A fixed encoded input together with two known constants. -/
def source (Ω : Type) (d : I ↪ Reg n) : Signals (Ω × I) :=
  bits (fun u : Ω × I => d u.2) ∪ Set.range (fun b : Bool => fun _ => b)

theorem initial (Ω : Type) (d : I ↪ Reg n) (k : ℕ) :
    Shows (fun _ => Wires.pad d k) (2+n) (source Ω d) := by
  rintro _ (⟨i,rfl⟩|⟨b,rfl⟩)
  · obtain ⟨j,hj,h⟩ := Wires.pad_shows d k _ (.inl ⟨i,rfl⟩)
    exact ⟨j,hj,fun _ => h⟩
  · obtain ⟨j,hj,h⟩ := Wires.pad_shows d k _ (.inr ⟨b,rfl⟩)
    exact ⟨j,hj,fun _ => h⟩

/-- No dependence on the instance is allowed in the source code.
All scratch and reply bits are counted in the allocated width. -/
theorem Net.execute {d : I ↪ Reg n} (h : Net Q (source Ω d) A k) :
    ∃ f, Moves Q (fun _ => Wires.pad d k) f (cellPrice*k) ∧ Shows f (2+n+k) A := by
  obtain ⟨f,hf,_,_,hs⟩ := h (by omega) le_rfl (fun _ => Wires.pad_clean d k)
    (initial Ω d k)
  exact ⟨f,hf,hs⟩

/-- A phase on an available data-dependent bit still uses just
one Z gate at a fixed wire address. -/
theorem Seen.phase [Fintype I] [DecidableEq I] (Q : Device Ω) (hp : Seen e n p) :
    Compiled Q e (fun ω => Native.mark (fun x => p (ω,x))) 1 := by
  obtain ⟨i,_,hi⟩ := hp
  let Z := Matrix.diagonal Native.sign
  let g : ReflectionGate n := .inl (i,Z)
  have hg : reflectionGateLegal g :=
    Native.diagonal_unit _ (fun a => by cases a <;> simp [Native.sign])
  refine ⟨Relative.native Q [g],Relative.native_legal (by simpa [reflectionLegal] using hg),
    le_rfl,fun ω => ?_⟩
  rw [Relative.native_run]
  change _ = pack (e ω) * Native.mark (fun x => p (ω,x))
  ext y x
  rw [Native.packed_column,reflectionProgramMatrix,reflectionProgramMatrix,Matrix.one_mul,
    Native.mark,Matrix.mul_diagonal,Native.pack_apply]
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

theorem Net.phase [Fintype I] [DecidableEq I] {d : I ↪ Reg n}
    (h : Net Q (source Ω d) {p} k) :
    Compiled Q (fun _ => Wires.pad d k) (fun ω => Native.mark (fun x => p (ω,x)))
      (2*(cellPrice*k)+1) := by
  obtain ⟨f,hf,hs⟩ := h.execute
  exact ((hs p rfl).phase Q).around hf

end Qatlib.Papers.LindbladSim16.MainResults.QueryLogic
