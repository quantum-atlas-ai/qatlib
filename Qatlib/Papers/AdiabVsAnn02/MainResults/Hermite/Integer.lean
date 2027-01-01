/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Score
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Computable integer tests for compact upper trials
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}
variable {A B : Sheet}
variable {H : (ℕ → ℝ) → ℝ}

namespace NumberData

variable {P Q : Digits} {A₀ B₀ E₀ : ℤ}

/-- Finite prefix summation with transparent integer computation. -/
def tally (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => tally f n+f n

/-- Read integer prefix sums in real arithmetic. -/
theorem tally_cast (f : ℕ → ℤ) (n : ℕ) :
    (tally f n:ℝ) = ∑ i ∈ range n, (f i:ℝ) := by
  induction n with
  | zero => simp [tally]
  | succ n h => rw [tally,Int.cast_add,h,sum_range_succ]

/-- Left residual on an integer sequence. -/
def Digits.lineInt (P : Digits) (j : ℕ) (v : ℕ → ℤ) :=
  P.width*v (j+1)+tiltNum*v (j+2)+P.width*(j+1)*v (j+3)

/-- Right residual on the same integer sequence. -/
def Digits.squareInt (P : Digits) (j : ℕ) (v : ℕ → ℤ) :=
  P.width^2*v j+(P.width^2*(2*j+1)-P.shift*den)*v (j+2)+
    P.width^2*(j+1)*(j+2)*v (j+4)

/-- Computable integer excess on a finitely supported upper trial. -/
def Digits.test (P : Digits) (E : ℤ) (m : ℕ) (v : ℕ → ℤ) :=
  tally (fun j => P.main E j*v (j+2)^2) m+
  tally (fun j => leftScale j*P.lineInt j v^2) (m+1)+
  tally (fun j => P.rightScale j*P.squareInt j v^2) (m+2)

/-- Real sequence obtained by exact integer embedding. -/
def embed (v : ℕ → ℤ) (i : ℕ) := (v i:ℝ)

/-- Correctness of the integer upper trial computation. -/
theorem Digits.test_eq (P : Digits) (E : ℤ) (m : ℕ) (v : ℕ → ℤ) :
    (P.test E m v:ℝ) = P.score E m (m+1) (m+2) (embed v) := by
  simp only [test,Int.cast_add,tally_cast,score,lineInt,squareInt,left,right,embed]
  push_cast
  rfl

/-- Coefficients from a list, extended by zero to all other indices. -/
def read (v : List ℤ) (i : ℕ) := v[i]?.getD 0

/-- Padded integer sequence for a finite trial. -/
def data (v : List ℤ) (i : ℕ) := if i < 2 then 0 else read v (i-2)

/-- The two missing occupation indices have zero input. -/
theorem padded_data (v : List ℤ) : Padded (embed (data v)) := by simp [Padded,data,embed]

/-- Data at a physical occupation index. -/
theorem data_succ (v : List ℤ) (i : ℕ) : data v (i+2) = read v i := by
  rw [data,ite_eq_right (by omega),Nat.add_sub_cancel]

/-- Finite input length guarantees the exact support bound on the trial. -/
theorem data_short {v : List ℤ} (h : v.length ≤ m) : Short m (amplitude (embed (data v))) := by
  intro i hi
  simp [amplitude,embed,data_succ,read,List.getElem?_eq_none (h.trans hi)]

end NumberData

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
