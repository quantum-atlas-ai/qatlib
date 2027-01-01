/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.DenseBound
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Reusing two arrays in the matrix iterations

Alternate the roles of two arrays, keeping only the current matrix
and an accumulator for the next pass. The count is for numerical
matrix storage. Angles, a path, a single column and loop indices are
additional linear storage in this scalar RAM model.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


namespace Loops

/-- Two fixed arrays indexed by a Boolean selector. -/
structure Banks (A : Type) where
  current : Bool
  data : Bool → A
  work : ℕ

namespace Banks

variable {A : Type} [Zero A]

def init (x : A × ℕ) : Banks A := ⟨false,(fun b => if b then 0 else x.1),x.2⟩

def get (x : Banks A) := (x.data x.current,x.work)

def write (x : Banks A) (y : A × ℕ) : Banks A :=
  ⟨!x.current,(fun b => if b = x.current then x.data b else y.1),x.work+y.2⟩

theorem get_init (x : A × ℕ) : (init x).get = x := rfl

omit [Zero A] in
theorem get_write (x : Banks A) (y : A × ℕ) : (x.write y).get = (y.1,x.work+y.2) := by
  have hn : (!x.current) ≠ x.current := by cases x.current <;> decide
  simp only [write,get,ite_eq_right hn]

omit [Zero A] in
theorem keeps (x : Banks A) (y : A × ℕ) : (x.write y).data x.current = x.data x.current := by
  simp [write]

end Banks

variable (β γ : Fin p → ℝ)

/-- The destination matrix can be cleared before each path scan. -/
def fullBanks : ℕ → Banks (Square p)
  | 0 => Banks.init (densePass β (fun _ => (1,0)))
  | n+1 =>
    let x := fullBanks n
    x.write (densePass β (denseExp γ x.get.1))

theorem fullBanks_spec (n : ℕ) : (fullBanks β γ n).get = dense β γ n := by
  induction n with
  | zero => exact Banks.get_init _
  | succ n ih =>
    have hw : (fullBanks β γ n).work = (dense β γ n).2 := congrArg Prod.snd ih
    simp only [fullBanks,Banks.get_write,ih,hw,dense]

/-- The same storage strategy for positive columns. -/
def smallBanks : (n : ℕ) → n < p → Banks (Fin p → Fin p → ℂ)
  | 0,_ => Banks.init (0,p*p)
  | n+1,h =>
    let x := smallBanks n (Nat.lt_of_succ_lt h)
    let s : Fin p := ⟨n+1,h⟩
    let y := column β γ x.get.1 s
    x.write (put x.get.1 s y.1,y.2+p*p)

theorem smallBanks_spec {n : ℕ} (h : n < p) :
    (smallBanks β γ n h).get = table β γ n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hw : (smallBanks β γ n (Nat.lt_of_succ_lt h)).work =
        (table β γ n (Nat.lt_of_succ_lt h)).2 := congrArg Prod.snd (ih _)
    simp only [smallBanks,Banks.get_write,ih,hw,table,add_assoc]

/-- The matrix allocation is independent of the number of passes. -/
theorem matrix_capacity (hp : 0 < p) :
    Fintype.card (Bool × Pos p × Pos p) = 2*(2*p+1)^2 ∧
    Fintype.card (Bool × Pos p × Pos p) ≤ 18*p^2 ∧
    Fintype.card (Bool × Fin p × Fin p) = 2*p^2 := by
  simp only [Pos,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,pow_two]
  refine ⟨trivial,?_,trivial⟩
  nlinarith

end Loops

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
