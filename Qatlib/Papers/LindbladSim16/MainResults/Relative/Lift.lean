/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Relative.Compiled

@[expose] public section

/-!
# Spectator wires, tensor placement and reindexing for arbitrary oracle families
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

variable [Fintype I] [Fintype K] [Fintype J]
  {d : Ω → K ↪ Reg N} {U : Ω → Matrix I I ℂ} {V : Ω → Matrix K K ℂ}

/-- The physical gate locations must be common to every spectator
and every instance, even if the spectator bits vary. -/
theorem lift [DecidableEq J] {w : Fin n ↪ Fin N} (h : Compiled Q e U g)
    (p : J × I ≃ K) (a : Ω → J → Reg n ↪ Reg N)
    (hp : ∀ ω j, Placement w (a ω j))
    (hd : ∀ ω j i, d ω (p (j,i)) = a ω j (e ω i))
    (hv : ∀ ω x y, V ω (p x) (p y) = ((1 : Matrix J J ℂ) ⊗ₖ U ω) x y) :
    Compiled Q d V g := by
  obtain ⟨l,hl,hg,he⟩ := h
  refine ⟨l.map (place w),place_legal hl,by simpa using hg,fun ω => ?_⟩
  ext x y
  obtain ⟨⟨j,i⟩,rfl⟩ := p.surjective y
  let f := (e ω).trans (a ω j)
  have hx : run ω (l.map (place w)) * pack f = pack f * U ω := by
    rw [show f = (e ω).trans (a ω j) from rfl,←Native.pack_trans,←Matrix.mul_assoc,
      place_run _ (hp ω j) hl,Matrix.mul_assoc,he,←Matrix.mul_assoc]
  rw [Native.packed_column,show d ω (p (j,i)) = f i from hd ω j i,
    ←Native.packed_column f (run ω (l.map (place w))) x i,hx,
    Matrix.mul_apply,Matrix.mul_apply,←p.sum_comp
      (fun v => pack (d ω) x v * V ω v (p (j,i))),Fintype.sum_prod_type]
  simp only [hv,Matrix.kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul,
    mul_ite,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  simp [pack,hd,f]

theorem rename {d : Ω → K ↪ Reg n} (h : Compiled Q e U g) (p : Ω → I ≃ K)
    (hd : ∀ ω i, d ω (p ω i) = e ω i)
    (hv : ∀ ω i j, V ω (p ω i) (p ω j) = U ω i j) :
    Compiled Q d V g := by
  obtain ⟨l,hl,hg,he⟩ := h
  refine ⟨l,hl,hg,fun ω => ?_⟩
  ext x y
  obtain ⟨j,rfl⟩ := (p ω).surjective y
  have hx := congrArg (fun M : Matrix (Reg n) I ℂ => M x j) (he ω)
  rw [Native.packed_column,Matrix.mul_apply] at hx
  rw [Native.packed_column,hd,hx,Matrix.mul_apply,
    ←(p ω).sum_comp (fun i => pack (d ω) x i * V ω i (p ω j))]
  simp only [pack,hd,hv]

end Compiled

end Qatlib.Papers.LindbladSim16.MainResults.Relative
