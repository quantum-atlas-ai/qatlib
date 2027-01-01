/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Relative.Lift

@[expose] public section

/-!
# Embedding one relative circuit beside another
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

variable {e f z : Ω → I ↪ Reg n}

namespace Compiled

variable [Fintype I] [Fintype J] {U : Ω → Matrix I I ℂ} {V : Ω → Matrix J J ℂ}

theorem routed {w : Fin n ↪ Fin N} {P : Ω → Reg n ↪ Reg N}
    (he : Compiled Q e U g) (hp : ∀ ω, Placement w (P ω)) :
    Compiled Q (fun ω => (e ω).trans (P ω)) U g := by
  obtain ⟨l,hl,hg,ha⟩ := he
  refine ⟨l.map (place w),place_legal hl,by simpa using hg,fun ω => ?_⟩
  rw [←Native.pack_trans,←Matrix.mul_assoc,place_run _ (hp ω) hl,Matrix.mul_assoc,
    ha,←Matrix.mul_assoc,Native.pack_trans]

theorem left [DecidableEq J] (h : Compiled Q e U g) (a : Ω → J ↪ Reg b) :
    Compiled Q (fun ω => pair (e ω) (a ω)) (fun ω => U ω ⊗ₖ (1 : Matrix J J ℂ)) g := by
  refine h.lift (Equiv.prodComm J I) (fun ω j => Native.prefixBits n (a ω j))
    (fun _ _ => Native.prefix_place _ _) (fun _ _ _ => rfl) ?_
  intro ω x y
  exact mul_comm _ _

theorem right [DecidableEq J] (h : Compiled Q e U g) (a : Ω → J ↪ Reg b) :
    Compiled Q (fun ω => pair (a ω) (e ω)) (fun ω => (1 : Matrix J J ℂ) ⊗ₖ U ω) g :=
  h.lift (Equiv.refl (J × I)) (fun ω j => Native.suffix n (a ω j))
    (fun _ _ => Native.suffix_place _ _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

theorem tensor [DecidableEq I] [DecidableEq J] {a : Ω → J ↪ Reg b}
    (hu : Compiled Q e U g) (hv : Compiled Q a V h) :
    Compiled Q (fun ω => pair (e ω) (a ω)) (fun ω => U ω ⊗ₖ V ω) (g+h) := by
  have hl := (hu.left a).mul (hv.right e)
  simp only [←Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul] at hl
  exact hl

/-- All ordinary gates and all complete XOR calls are paid for
by the combined budget. The representation is valid on all columns. -/
theorem entries (h : Compiled Q e U g) :
    ∃ l : Plan Q n, Legal l ∧ gates l + calls l ≤ g ∧
      ∀ ω i j, run ω l (e ω i) (e ω j) = U ω i j := by
  obtain ⟨l,hl,hg,he⟩ := h
  refine ⟨l,hl,by rw [account]; exact hg,fun ω i j => ?_⟩
  rw [←Native.packed_column (e ω) (run ω l) (e ω i) j,he,Native.packed_row]

end Compiled

end Qatlib.Papers.LindbladSim16.MainResults.Relative
