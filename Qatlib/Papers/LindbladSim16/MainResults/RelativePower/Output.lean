/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.RelativePower.Series

@[expose] public section

/-!
# Initialized physical columns and one unconditional terminal discard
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

open Qatlib.Papers.LindbladSim16.MainResults.Circuit (Gate)
open Qatlib.Papers.LindbladSim16.MainResults.Native
  (appendData appendData_pair prefixBits prefix_place suffix suffix_place many many_cons space)
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding

variable {D m : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Native (layout)
open Qatlib.Papers.LindbladSim16.MainResults.Circuit (slice)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (fiber_action)
open Qatlib.Concepts.AdaptiveCP.BranchTrace

variable (d : Fin D ≃ Reg n)

/-- Action of the actual list after zero initialization.
The final data layout is independent of the unknown device. -/
def output (b : ℕ) (l : Plan Q (b+n)) (ω : Ω) :
    Matrix (Reg b × Fin D) (Fin D) ℂ :=
  fun x j => run ω l (layout d b x) (layout d b (fun _ => false,j))

/-- One common program for the whole unknown family. Every ordinary
gate, query and bit of the discarded environment is explicit. -/
def Realized (Q : Device Ω) (d : Fin D ≃ Reg n) (b : ℕ)
    (T : Ω → Module.End ℂ (Operator D)) (g : ℕ) : Prop :=
  ∃ l : Plan Q (b+n), Legal l ∧ gates l + calls l ≤ g ∧
    ∀ ω, Circuit.discard (output d b l ω) = T ω

theorem Realized.mono {T : Ω → Module.End ℂ (Operator D)}
    (hc : Realized Q d b T g) (hg : g ≤ h) : Realized Q d b T h :=
  let ⟨l,hl,hb,he⟩ := hc
  ⟨l,hl,hb.trans hg,he⟩

variable (e : I ↪ Reg b) {gs : List (ReflectionGate (b+n))} {l : Plan Q (b+n)}

theorem started (z : I) (hi : ∀ j, reflectionProgramMatrix gs *ᵥ
    Ket (layout d b (fun _ => false,j)) = Ket (layout d b (e z,j)))
    (ω : Ω) (x : Reg b) (i j : Fin D) :
    output d b (native Q gs++l) ω (x,i) j =
      run ω l (layout d b (x,i)) (pair e d.toEmbedding (z,j)) := by
  have h := congrArg (fun y => run ω l *ᵥ y) (hi j)
  change run ω l *ᵥ (reflectionProgramMatrix gs *ᵥ _) = _ at h
  rw [Matrix.mulVec_mulVec] at h
  rw [output,append,native_run]
  simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,layout,pair] using
    congrFun h (layout d b (x,i))

variable [Fintype I] [DecidableEq I]

/-- Columns outside the embedding range have zero weight. The
physical and logical partial traces therefore agree exactly. -/
theorem discard_image (z : I) (hi : ∀ j, reflectionProgramMatrix gs *ᵥ
    Ket (layout d b (fun _ => false,j)) = Ket (layout d b (e z,j)))
    (ω : Ω) (U : Gate I D) (hu : run ω l * pack (pair e d.toEmbedding) =
      pack (pair e d.toEmbedding) * U) :
    Circuit.discard (output d b (native Q gs++l) ω) =
      Circuit.discard (U * encodingFiber (I:=Fin D) z) := by
  have hv (x : Reg b) (i j : Fin D) :
      output d b (native Q gs++l) ω (x,i) j =
        (pack (pair e d.toEmbedding) * U) (layout d b (x,i)) (z,j) := by
    rw [started d e z hi,←hu,Native.packed_column]
  have valid (x : I) :
      slice (output d b (native Q gs++l) ω) (e x) = slice (U * encodingFiber (I:=Fin D) z) x := by
    ext i j
    rw [slice,slice,hv,fiber_action U z (x,i) j]
    exact Native.packed_row (pair e d.toEmbedding) U (x,i) (z,j)
  have miss (x : Reg b) (hx : x ∉ Set.range e) :
      slice (output d b (native Q gs++l) ω) x = 0 := by
    ext i j
    rw [slice,hv,Matrix.mul_apply,Matrix.zero_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h : layout d b (x,i) ≠ pair e d.toEmbedding a := by
      intro h
      have hc : (x,i) = (e a.1,a.2) := (layout d b).injective h
      exact hx ⟨a.1,(congrArg Prod.fst hc).symm⟩
    rw [Native.pack_apply,ite_eq_right h,zero_mul]
  symm
  apply LinearMap.ext
  intro X
  simp only [Circuit.discard,MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk]
  refine Fintype.sum_of_injective _ e.injective _ _ ?_ ?_
  · intro x hx
    rw [miss x hx,Matrix.zero_mul,Matrix.zero_mul]
  · intro x
    rw [valid]

end Qatlib.Papers.LindbladSim16.MainResults.Relative
