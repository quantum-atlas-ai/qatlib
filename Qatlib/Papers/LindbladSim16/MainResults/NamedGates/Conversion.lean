/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.NamedGates.Coordinates

@[expose] public section

/-!
# Each ordinary local operation is one named-wire two-body gate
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

variable {w : Fin N ≃ W ⊕ A} {d : Config W A ≃ Reg N}
  (hd : Covers w d)

/-- CNOT on a pair of distinct named wires. -/
def controlled (w : Fin N ≃ W ⊕ A) (p q : Fin N) (h : p ≠ q) : Step W A :=
  ⟨w p,w q,w.injective.ne h,CNOT,cnot_unitary⟩

private theorem spare (p : Fin N) (hn : 2 ≤ N) : ∃ q : Fin N, p ≠ q := by
  by_cases h : p.val = 0
  · exact ⟨⟨1,by omega⟩,by simp [Fin.ext_iff,h]⟩
  · exact ⟨⟨0,by omega⟩,by simp [Fin.ext_iff,h]⟩

include hd

theorem controlled_step (p q : Fin N) (h : p ≠ q) (x y : Config W A) :
    (controlled w p q h).place x y = cnotGate N p q (d x) (d y) := by
  simp only [Step.place_entry,controlled,CNOT,cnotGate,permMatrix,Matrix.of_apply]
  rw [hd,hd,hd,hd]
  by_cases he : d x = Function.update (d y) q (d y q ^^ d y p)
  · have hp : d x p = d y p := (congrFun he p).trans (Function.update_of_ne h _ _)
    have hq : d x q = (d y q ^^ d y p) := (congrFun he q).trans (Function.update_self _ _ _)
    have hr := (untouched hd x y p q).mpr (fun j _ hj =>
      (congrFun he j).trans (Function.update_of_ne hj _ _))
    rw [ite_eq_left (show (d x p,d x q) = cnotFlip (d y p,d y q) from Prod.ext hp hq),ite_eq_left hr,ite_eq_left he,one_mul]
  · rw [ite_eq_right he]
    split
    next hm =>
      split
      next hr =>
        exfalso
        apply he
        funext j
        by_cases hj : j=q
        · subst j
          rw [Function.update_self]
          exact congrArg Prod.snd hm
        rw [Function.update_of_ne hj]
        by_cases hv : j=p
        · subst j
          exact congrArg Prod.fst hm
        exact (untouched hd x y p q).mp hr j hv hj
      next => exact mul_zero _
    next => exact zero_mul _

theorem one (hn : 2 ≤ N) (u : ReflectionGate N) (hu : reflectionGateLegal u) :
    ∃ g : Step W A, ∀ x y, g.place x y = reflectionGateMatrix u (d x) (d y) := by
  rcases u with ⟨p,M⟩ | ⟨p,q⟩
  · obtain ⟨q,hq⟩ := spare p hn
    exact ⟨padded (w p) (w q) (w.injective.ne hq) M hu,single_step hd p q hq M hu⟩
  · exact ⟨controlled w p q hu,controlled_step hd p q hu⟩

end Qatlib.Papers.LindbladSim16.MainResults.NamedGates
