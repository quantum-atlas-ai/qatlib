/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Relative.Oracle

@[expose] public section

/-!
# Placing queries inside larger physical registers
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

variable {w : Fin n ↪ Fin N} {f : Reg n ↪ Reg N}

/-- Spectators of a register placement are independent of the
contents of the embedded register. -/
theorem outside (hp : Placement w f) {i : Fin N} (hi : ¬∃ j, w j = i) (x y : Reg n) :
    f x i = f y i := by
  let patch := fun (S : Finset (Fin n)) j => if j ∈ S then x j else y j
  suffices h : ∀ S, f (patch S) i = f y i by simpa [patch] using h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [patch]
  | @insert j S _ ih =>
    have he : patch (insert j S) = Function.update (patch S) j (x j) := by
      funext l
      by_cases hl : l = j
      · subst l
        simp [patch]
      · simp [patch,hl]
    rw [he,hp.update,Function.update_of_ne (show i ≠ w j from fun h => hi ⟨j,h.symm⟩),ih]

namespace Call

def route (p : Call Q n) (w : Fin n ↪ Fin N) : Call Q N where
  kind := p.kind
  line := p.line.trans w
  target := p.target.trans w
  separate i j := w.injective.ne (p.separate i j)

theorem on_wire (p : Call Q n) (ω : Ω) (hp : Placement w f) (x : Reg n) :
    (p.route w).act ω (f x) = f (p.act ω x) := by
  funext i
  by_cases h : ∃ j, w j = i
  · obtain ⟨j,rfl⟩ := h
    rw [hp.read]
    by_cases hj : ∃ a, p.target a = j
    · obtain ⟨a,rfl⟩ := hj
      change (p.route w).act ω (f x) ((p.route w).target a) = _
      rw [output,output]
      simp only [route,Function.Embedding.trans_apply,hp.read]
    · have hu : ¬∃ a, (p.route w).target a = w j :=
        fun ⟨a,ha⟩ => hj ⟨a,w.injective ha⟩
      rw [away _ _ _ hu,hp.read,away _ _ _ hj]
  · have hu : ¬∃ a, (p.route w).target a = i := fun ⟨a,ha⟩ => h ⟨p.target a,ha⟩
    rw [away _ _ _ hu]
    exact outside hp h _ _

theorem place (p : Call Q n) (ω : Ω) (hp : Placement w f) :
    permMatrix ((p.route w).act ω) * pack f = pack f * permMatrix (p.act ω) := by
  ext i j
  rw [Native.packed_column,permMatrix,Matrix.of_apply,on_wire p ω hp,Matrix.mul_apply]
  simp [permMatrix,pack]

end Call

end Qatlib.Papers.LindbladSim16.MainResults.Relative
