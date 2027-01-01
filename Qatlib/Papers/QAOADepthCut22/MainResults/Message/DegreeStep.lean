/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.DegreeTables
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-degree updates with binary powering

Use an extra factor of one at zero bits so each binary digit takes
two multiplications. The address-pair sum takes linear work per
table entry, independent of the number of angle coordinates.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


namespace Loops

/-- Square and multiply for k binary digits, starting with high bits. -/
def power (z : ℂ) : ℕ → ℕ → ℂ × ℕ
  | 0,_ => (1,0)
  | k+1,D =>
    let h := power z k (D/2)
    let d : ℂ := if D % 2 = 0 then 1 else z
    ((h.1*h.1)*d,h.2+2)

theorem power_spec (z : ℂ) {k D : ℕ} (h : D < 2^k) :
    power z k D = (z^D,2*k) := by
  induction k generalizing D with
  | zero =>
    have hz : D = 0 := by omega
    simp only [hz,power,pow_zero,mul_zero]
  | succ k ih =>
    rw [pow_succ] at h
    have hh (m : ℕ) (hm : m < 2) : (if m = 0 then 1 else z) = z^m := by
      rcases show m = 0 ∨ m = 1 by omega with rfl | rfl <;> simp
    simp only [power,ih (D := D/2) (by omega),hh _ (Nat.mod_lt _ (by decide)),
      ← pow_add,Nat.mul_succ]
    rw [show D/2+D/2+D%2 = D by omega]

def digits (D : ℕ) := Nat.log 2 D + 1

/-- Compute one message entry from two fixed tables and the previous layer. -/
def next (D : ℕ) (F : Bits p → ℂ) (U : Bits p → ℂ × ℂ)
    (v : Bits p → ℂ) (a : Bits p) :=
  let z := reduce (fun b => (F b * v b * (U (pairIndex a b)).1,1))
  let y := power z.1 (digits D) D
  (y.1,z.2+y.2)

variable (β γ : Fin p → ℝ) (D m : ℕ)

theorem next_spec (a : Bits p) :
    next D (f β) (lookup γ D) (HD β γ D m) a =
      (HD β γ D (m+1) a,2*4^p*2+2*digits D) := by
  have he (b : Bits p) : f β b * HD β γ D m b * (lookup γ D (pairIndex a b)).1 =
      f β b * HD β γ D m b * kernel γ D a b := by
    simp only [lookup,pair_dot,kernel]
  have h := reduce_spec (fun b => (f β b * HD β γ D m b * (lookup γ D (pairIndex a b)).1,1))
    (fun b => f β b * HD β γ D m b * kernel γ D a b) (fun b => Prod.ext (he b) rfl)
  simp only [next,h,power_spec _ (show D < 2^digits D from
    Nat.lt_pow_succ_log_self (by decide) _),hd_step]

def stepCost (p D : ℕ) := (2*4^p)*(2*4^p*2+2*digits D+1)

def degreeRun (D : ℕ) (F : Bits p → ℂ) (U : Bits p → ℂ × ℂ) :
    ℕ → Banks (Bits p → ℂ)
  | 0 => Banks.init (fun _ => 1,2*4^p)
  | j+1 =>
    let x := degreeRun D F U j
    x.write (tabulate (next D F U x.get.1))

theorem degreeRun_spec :
    (degreeRun D (f β) (lookup γ D) m).get = (HD β γ D m,2*4^p+m*stepCost p D) := by
  induction m with
  | zero => rw [zero_mul,add_zero];rfl
  | succ m ih =>
    have hw : (degreeRun D (f β) (lookup γ D) m).work = 2*4^p+m*stepCost p D :=
      congrArg Prod.snd ih
    simp only [degreeRun,Banks.get_write,ih,hw,tabulate_spec _ _ (next_spec β γ D m),
      Nat.succ_mul,add_assoc,stepCost]

end Loops

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
