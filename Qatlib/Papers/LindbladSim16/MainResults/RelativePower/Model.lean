/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.RelativePower.Power
public import Qatlib.Papers.LindbladSim16.MainResults.RelativePower.Stage

@[expose] public section

/-!
# Deferred-discard simulation for oracle-dependent record models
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

open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Completion
open Qatlib.Papers.LindbladSim16.MainResults.Addressed (Tagged global_sign)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (stage operation)
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles)
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

variable {A H : Type} {u v : ℕ}
  [Fintype I] [Fintype J] [Fintype A] [Fintype H]
  [DecidableEq J] [DecidableEq A]
  {G : Ω → J × A → Operator D} {B : J → Matrix A A ℂ} {P : Matrix J J ℂ}
  {j₀ : J} {z : A} {e : J × A ↪ Reg b} {d : Fin D ↪ Reg n}
  {R : Rows D I H} {V : Ω → Gate (J × A) D}

variable [DecidableEq I] [DecidableEq H] {i₀ : I} {w : H}

theorem Realized.congr {d : Fin D ≃ Reg n} {T Y : Ω → Module.End ℂ (Operator D)}
    (hc : Realized Q d b T g) (hy : ∀ ω, T ω = Y ω) : Realized Q d b Y g :=
  funext hy ▸ hc

/-- The common rotation depends only on the reference root.
Logical target rows and selected terms may vary with the oracle. -/
theorem model_power (M : Ω → Rows D I H)
    (hm : ∀ ω, Refinement.Models (G ω) B P j₀ z (M ω) i₀ w)
    (hG : ∀ ω x, G ω x ∈ Matrix.unitaryGroup _ ℂ)
    (hB : ∀ j, B j ∈ Matrix.unitaryGroup _ ℂ) (hP : P ∈ Matrix.unitaryGroup _ ℂ)
    (d : Fin D ≃ Reg n) (he : Tagged e j₀ z)
    (hb : Compiles e (select B) u)
    (hq : Compiles e (P ⊗ₖ (1 : Matrix A A ℂ)) v)
    (hg : Compiled Q (fun _ => pair e d.toEmbedding) (fun ω => select (G ω)) g)
    (hp : ∀ ω, 0 < (M ω).weight) (hs : ∀ ω, (M ω).weight^1 ≤ 4)
    (o : Ω) (hr : ∀ ω, (M ω).root = (M o).root) (k : ℕ) :
    Realized Q d (k*(b+1))
      (fun ω => (simulated (M ω) i₀ w (hp ω) (hs ω)).map^k)
      (k*(b+1)+k*Native.fullCost (2*u+v+g) 1) := by
  have hu := full_compiled he (operation_compiled hb hq hg) (hs o)
  have ht := realize_power d (Native.tape e 1) hu (initial j₀ z 1) k
  rw [Native.space_eq,Native.space_eq,one_mul] at ht
  refine ht.congr fun ω => ?_
  rw [←(hm ω).physical (hG ω) hB hP (hp ω) (hs ω)]
  simp only [stage,hr ω,raw]

end Qatlib.Papers.LindbladSim16.MainResults.Relative
