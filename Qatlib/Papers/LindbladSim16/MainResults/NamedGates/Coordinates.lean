/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Program
public import Qatlib.Papers.LindbladSim16.MainResults.Native.Channel

@[expose] public section

/-!
# Wire names for the two-local circuit lower bound
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.NamedGates

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound

variable {W A : Type} [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A]
  {n b N : ℕ}

/-- The physical Boolean register reads the specified data and work
positions with no logical basis transformation. -/
def Covers (w : Fin N ≃ W ⊕ A) (d : Config W A ≃ Reg N) :=
  ∀ x i, read W A x (w i) = d x i

variable {w : Fin N ≃ W ⊕ A} {d : Config W A ≃ Reg N}
  (hd : Covers w d)

include hd

omit [Fintype A] [DecidableEq A] in
/-- The unselected addresses agree in either register convention. -/
theorem untouched (x y : Config W A) (p q : Fin N) :
    (fun i : Rest (w p) (w q) => read W A x i) =
      (fun i : Rest (w p) (w q) => read W A y i) ↔
      ∀ j, j ≠ p → j ≠ q → d x j = d y j := by
  constructor
  · intro h j hp hq
    rw [←hd,←hd]
    exact congrFun h ⟨w j,w.injective.ne hp,w.injective.ne hq⟩
  · intro h
    funext i
    obtain ⟨j,hj⟩ := w.surjective i.val
    have hp : j ≠ p := fun he => i.property.1 (hj.symm.trans (congrArg w he))
    have hq : j ≠ q := fun he => i.property.2 (hj.symm.trans (congrArg w he))
    rw [←hj,hd,hd,h j hp hq]

theorem single_step (p q : Fin N) (h : p ≠ q) (M : Matrix Bool Bool ℂ)
    (hu : M ∈ Matrix.unitaryGroup _ ℂ) (x y : Config W A) :
    (padded (w p) (w q) (w.injective.ne h) M hu).place x y =
      wireGate N p M (d x) (d y) := by
  rw [Step.place_entry,padded]
  dsimp only
  rw [Matrix.kronecker_apply,Matrix.one_apply,hd,hd,hd,hd,
    wireGate_apply]
  by_cases he : ∀ j, j ≠ p → d x j = d y j
  · rw [ite_eq_left (he q (Ne.symm h)),
      ite_eq_left ((untouched hd x y p q).mpr (fun j hj _ => he j hj)),ite_eq_left he,
      mul_one,mul_one]
  · rw [ite_eq_right he]
    by_cases hq : d x q = d y q
    · have ho : ¬ ∀ j, j ≠ p → j ≠ q → d x j = d y j := by
        intro u
        apply he
        intro j hj
        by_cases v : j=q
        · subst j
          exact hq
        · exact u j hj v
      rw [ite_eq_right (mt (untouched hd x y p q).mp ho),mul_zero]
    · rw [ite_eq_right hq,mul_zero,zero_mul]

end Qatlib.Papers.LindbladSim16.MainResults.NamedGates
