/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Extension

@[expose] public section

/-!
# Choosing a suffix length and charging all small tables
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.TableSplit

open Qatlib.Papers.LindbladSim16.MainResults

variable {n p a b d : ℕ}

/-- Choose a prefix and suffix so the number of suffixes is
between one sixteenth and one eighth of the address length. -/
theorem choose_width (hn : 8 ≤ n) :
    ∃ p a, n = p+a ∧ 8*2^a ≤ n ∧ n < 16*2^a := by
  have h : ∃ a : ℕ, n < 16*2^a := by
    refine ⟨n,?_⟩
    have := Nat.lt_two_pow_self (n := n)
    omega
  let a := Nat.find h
  have hu : n < 16*2^a := Nat.find_spec h
  have hl : 8*2^a ≤ n := by
    cases he : a with
    | zero => simpa using hn
    | succ k =>
      have hk : ¬n < 16*2^k := Nat.find_min h (show k < a by omega)
      rw [pow_succ]
      omega
  have ha := Nat.lt_two_pow_self (n := a)
  exact ⟨n-a,a,by omega,hl,hu⟩

/-- Two parity classes for every suffix table and p+1 count digits. -/
def slots (p a : ℕ) := (2^(2^a)*2)*(p+1)

private theorem mask_cost (h : a+1 ≤ d) :
    Native.denseCost (a+1) ≤ 6144*2^(5*d) := by
  have ha : a+1+1 ≤ 2*2^d := by
    have := Nat.lt_two_pow_self (n := d)
    omega
  have hb : 4^(a+1) ≤ 2^(2*d) :=
    (Nat.pow_le_pow_right (show (0:ℕ)<4 by decide) h).trans_eq (by rw [pow_mul]; rfl)
  rw [Native.denseCost]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 3)) hb).trans_eq ?_
  rw [show 5*d = d*3+2*d by omega,pow_add,pow_mul (2:ℕ) d]
  ring

private theorem slots_bound (hp : p+1 ≤ 16*d) : (2^d*2)*(p+1) ≤ 32*2^(2*d) := by
  have hd : p+1 ≤ 16*2^d := hp.trans
    (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=d)).le)
  refine (Nat.mul_le_mul_left (2^d*2) hd).trans_eq ?_
  rw [two_mul d,pow_add]
  ring

/-- Prefixes dominate the number of slots, the number of mask
wires and the full dense synthesis bound for those masks. -/
theorem envelopes (hl : 8*2^a ≤ p+a) (hu : p+a < 16*2^a) :
    slots p a ≤ 32*2^p ∧ slots p a*(a+1) ≤ 32*2^p ∧
      slots p a*Native.denseCost (a+1) ≤ 196608*2^p := by
  let d := 2^a
  have hd : a+1 ≤ d := Nat.lt_two_pow_self
  change 8*d ≤ _ at hl
  change _ < 16*d at hu
  have hb : slots p a ≤ 32*2^(2*d) := slots_bound (p:=p) (by omega)
  have ha : a+1 ≤ 2^d := hd.trans (Nat.lt_two_pow_self (n := d)).le
  refine ⟨hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))),?_,?_⟩
  · refine (Nat.mul_le_mul hb ha).trans ?_
    rw [mul_assoc,←pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · refine (Nat.mul_le_mul hb (mask_cost hd)).trans ?_
    rw [mul_mul_mul_comm,←pow_add]
    exact Nat.mul_le_mul_left (32*6144) (Nat.pow_le_pow_right (by decide) (by omega))

end Qatlib.Papers.LindbladSim16.MainResults.TableSplit
