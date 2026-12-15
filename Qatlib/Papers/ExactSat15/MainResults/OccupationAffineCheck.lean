/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Parity-preserving Boolean subroutines of the occupation oracle

[Mandrà et al., Section III](https://arxiv.org/pdf/1512.00859v2) give
clause verification as a stage of their marking oracle. The four
parity-consistent inputs of a positive three-literal clause show that
NOT and controlled-NOT alone cannot compute its exact-one flag, even
with arbitrary fixed ancillary bits.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open scoped BigOperators

namespace Qatlib.Papers.ExactSat15.MainResults

/-- A NOT or a controlled-NOT on a finite basis register. -/
inductive AffineBitGate (I : Type) where
  | flip (target : I)
  | controlled (control target : I) (distinct : control ≠ target)

/-- Basis action of a NOT or controlled-NOT gate. -/
def AffineBitGate.onBits {I : Type} [DecidableEq I] : AffineBitGate I → (I → Bool) → I → Bool
  | .flip t, x => Function.update x t (!(x t))
  | .controlled c t _, x => Function.update x t (x t ^^ x c)

/-- The gate's register action is an involution. -/
theorem AffineBitGate.involutive {I : Type} [DecidableEq I] (g : AffineBitGate I) :
    Function.Involutive g.onBits := by
  intro x
  funext i
  cases g with
  | flip t =>
      by_cases h : i = t
      · subst i
        simp [onBits]
      · simp [onBits, Function.update_of_ne h]
  | controlled c t hc =>
      by_cases h : i = t
      · subst i
        simp [onBits, Function.update_of_ne hc]
      · simp [onBits, Function.update_of_ne h]

/-- Run a list of gates in state-application order on basis bits. -/
def affineBitRun {I : Type} [DecidableEq I] :
    List (AffineBitGate I) → (I → Bool) → I → Bool
  | [], x => x
  | g :: ws, x => affineBitRun ws (g.onBits x)

/-- The corresponding matrix product of the physical basis-permutation gates. -/
noncomputable def affineBitMatrix {I : Type} [Fintype I] [DecidableEq I] :
    List (AffineBitGate I) → Matrix (I → Bool) (I → Bool) ℂ
  | [] => 1
  | g :: ws => affineBitMatrix ws * permMatrix g.onBits

/-- The Boolean run is the exact action of the corresponding gate word on basis kets. -/
theorem affine_bit_run_ket {I : Type} [Fintype I] [DecidableEq I]
    (ws : List (AffineBitGate I)) (x : I → Bool) :
    ApplyGate (affineBitMatrix ws) (Ket x) = Ket (affineBitRun ws x) := by
  induction ws generalizing x with
  | nil => simp [affineBitMatrix, affineBitRun, ApplyGate]
  | cons g ws ih =>
      rw [affineBitMatrix, applyGate_mul, applyGate_permMatrix_ket g.involutive, ih, affineBitRun]

/-- The XOR relation on four input words is invariant under every NOT/CNOT word. -/
theorem affine_bit_run_preserves {I : Type} [DecidableEq I]
    (ws : List (AffineBitGate I)) (a b c d : I → Bool)
    (h : ∀ i, ((a i ^^ b i) ^^ c i) = d i) :
    ∀ i, ((affineBitRun ws a i ^^ affineBitRun ws b i) ^^ affineBitRun ws c i) =
      affineBitRun ws d i := by
  have hn : ∀ u v w : Bool, ((!u ^^ !v) ^^ !w) = !((u ^^ v) ^^ w) := by decide
  have hx : ∀ u v w u' v' w' : Bool,
      (((u ^^ u') ^^ (v ^^ v')) ^^ (w ^^ w')) = (((u ^^ v) ^^ w) ^^ ((u' ^^ v') ^^ w')) := by
    decide
  induction ws generalizing a b c d with
  | nil => exact h
  | cons g ws ih =>
      apply ih
      intro i
      cases g with
      | flip t =>
          by_cases he : i = t
          · subst i
            simp only [AffineBitGate.onBits, Function.update_self]
            rw [hn, h]
          · simpa only [AffineBitGate.onBits, Function.update_of_ne he] using h i
      | controlled j t _ =>
          by_cases he : i = t
          · subst i
            simp only [AffineBitGate.onBits, Function.update_self]
            rw [hx, h, h]
          · simpa only [AffineBitGate.onBits, Function.update_of_ne he] using h i

/-- Exact verification of a positive occupation clause with target count one. -/
def positiveThreeClause (x : Fin 3 → Bool) : Bool :=
  decide ((∑ i, if x i then 1 else 0 : ℕ) = 1)

/-- Any number of ancillary bits initialized independently of the input
still cannot make a NOT/CNOT word compute the clause flag on parity-valid bits. -/
theorem occupation_checker_requires_nonlinearity {R : Type} [DecidableEq R]
    (ws : List (AffineBitGate (Fin 3 ⊕ R))) (work : R → Bool) (out : Fin 3 ⊕ R) :
    ¬ ∀ x : Fin 3 → Bool, ((x 0 ^^ x 1) ^^ x 2) = true →
      affineBitRun ws (Sum.elim x work) out = positiveThreeClause x := by
  intro h
  let a : Fin 3 → Bool := ![true, false, false]
  let b : Fin 3 → Bool := ![false, true, false]
  let c : Fin 3 → Bool := ![false, false, true]
  let d : Fin 3 → Bool := ![true, true, true]
  have hh : ∀ i, ((Sum.elim a work i ^^ Sum.elim b work i) ^^ Sum.elim c work i) =
      Sum.elim d work i := by
    intro i
    cases i with
    | inl j => simp only [Sum.elim_inl]; fin_cases j <;> decide
    | inr j => dsimp; cases work j <;> decide
  have hh' := affine_bit_run_preserves ws _ _ _ _ hh out
  rw [h a (by decide), h b (by decide), h c (by decide), h d (by decide)] at hh'
  exact (by decide : ¬ ((positiveThreeClause a ^^ positiveThreeClause b) ^^
    positiveThreeClause c) = positiveThreeClause d) hh'

end Qatlib.Papers.ExactSat15.MainResults
