/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Relative.Moves

@[expose] public section

/-!
# A uniform implementation on the whole logical subspace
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

/-- The same legal program implements every member of the logical
family. Ancillas in the code are returned in their designated states. -/
def Compiled (Q : Device Ω) [Fintype I] (e : Ω → I ↪ Reg n)
    (U : Ω → Matrix I I ℂ) (g : ℕ) :=
  ∃ l : Plan Q n, Legal l ∧ l.length ≤ g ∧ ∀ ω,
    run ω l * pack (e ω) = pack (e ω) * U ω

namespace Compiled

variable [Fintype I] {e f : Ω → I ↪ Reg n} {U V : Ω → Matrix I I ℂ}

theorem known (Q : Device Ω) {d : I ↪ Reg n} {u : Matrix I I ℂ}
    (h : Native.Compiles d u g) : Compiled Q (fun _ => d) (fun _ => u) g := by
  obtain ⟨l,hl,hg,he⟩ := h
  exact ⟨native Q l,native_legal hl,by simpa [native] using hg,fun ω => by rw [native_run,he]⟩

theorem mono (hu : Compiled Q e U g) (hg : g ≤ h) : Compiled Q e U h :=
  let ⟨l,hl,hg',ha⟩ := hu
  ⟨l,hl,hg'.trans hg,ha⟩

theorem mul (hu : Compiled Q e U g) (hv : Compiled Q e V h) :
    Compiled Q e (fun ω => U ω * V ω) (g+h) := by
  obtain ⟨l,hl,hg,ha⟩ := hu
  obtain ⟨u,ht,hh,hb⟩ := hv
  refine ⟨u++l,legal_append.mpr ⟨ht,hl⟩,by rw [List.length_append]; omega,fun ω => ?_⟩
  rw [append,Matrix.mul_assoc,hb,←Matrix.mul_assoc,ha,Matrix.mul_assoc]

theorem inverse [DecidableEq I] (hu : Compiled Q e U g)
    (h : ∀ ω, U ω ∈ Matrix.unitaryGroup _ ℂ) :
    Compiled Q e (fun ω => (U ω)ᴴ) g := by
  obtain ⟨l,hl,hg,ha⟩ := hu
  refine ⟨adjoint l,legal_adjoint hl,by simpa [adjoint] using hg,fun ω => ?_⟩
  have hm : (run ω l)ᴴ * run ω l = 1 := (unitary ω hl).1
  have hv : U ω * (U ω)ᴴ = 1 := (h ω).2
  rw [adjoint_run _ hl]
  calc
    _ = (run ω l)ᴴ * (pack (e ω) * (U ω * (U ω)ᴴ)) := by rw [hv,Matrix.mul_one]
    _ = _ := by
      rw [←Matrix.mul_assoc (pack _),←ha,←Matrix.mul_assoc,←Matrix.mul_assoc,
        hm,Matrix.one_mul]

theorem around (hu : Compiled Q f U g) (he : Moves Q e f h) :
    Compiled Q e U (2*h+g) := by
  obtain ⟨l,hl,hh,ha⟩ := he
  obtain ⟨u,ht,hg,hb⟩ := hu
  refine ⟨l++u++adjoint l,legal_append.mpr ⟨legal_append.mpr ⟨hl,ht⟩,legal_adjoint hl⟩,
    by simp [adjoint]; omega,fun ω => ?_⟩
  have hm : (run ω l)ᴴ * run ω l = 1 := (unitary ω hl).1
  rw [append,append,adjoint_run _ hl,Matrix.mul_assoc,Matrix.mul_assoc,ha,hb,
    ←ha,←Matrix.mul_assoc,←Matrix.mul_assoc,hm,Matrix.one_mul]

end Compiled

end Qatlib.Papers.LindbladSim16.MainResults.Relative
