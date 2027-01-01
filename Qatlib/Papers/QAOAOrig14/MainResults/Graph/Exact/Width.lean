/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Uniform bit widths for all intermediate integers
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

namespace Arithmetic
variable {K : Type}

/-- A bound factor determined by the fixed integer expression,
including the widths of all its integer literals. -/
def factor : Arithmetic K → ℕ
  | literal z => z.natAbs + 1
  | input _ => 1
  | plus e f | times e f => factor e + factor f + 1

/-- Maximum magnitude of every integer encountered in one evaluation,
including inputs, constants and internal results. -/
def peak (w : K → ℕ) : Arithmetic K → ℕ
  | literal z => z.natAbs
  | input k => w k
  | plus e f => max (run w (plus e f)).1.natAbs (max (peak w e) (peak w f))
  | times e f => max (run w (times e f)).1.natAbs (max (peak w e) (peak w f))

/-- The result is included in the full magnitude bound. -/
theorem result_le_peak (w : K → ℕ) (e : Arithmetic K) : (run w e).1.natAbs ≤ peak w e := by
  cases e
  · exact le_rfl
  · simp [run,peak]
  · exact le_max_left _ _
  · exact le_max_left _ _

private theorem increase {a b : ℕ} (h : a ≤ b) : 2^a ≤ (2:ℕ)^b :=
  Nat.pow_le_pow_right (by decide) h

private theorem combine {r s : ℤ} {a b m n L : ℕ}
    (hr : r.natAbs ≤ m) (hs : s.natAbs ≤ n)
    (hm : m < 2^(a*(L+1))) (hn : n < 2^(b*(L+1))) :
    max (r+s).natAbs (max m n) < 2^((a+b+1)*(L+1)) ∧
    max (r*s).natAbs (max m n) < 2^((a+b+1)*(L+1)) := by
  let j := a*(L+1)+b*(L+1)
  have h₁ : m < 2^j := hm.trans_le (increase (Nat.le_add_right _ _))
  have h₂ : n < 2^j := hn.trans_le (increase (Nat.le_add_left _ _))
  have ht : 2^(j+1) ≤ (2:ℕ)^((a+b+1)*(L+1)) := by
    apply increase
    unfold j
    rw [Nat.add_mul,Nat.add_mul,one_mul]
    omega
  have hw : max m n < 2^((a+b+1)*(L+1)) :=
    ((max_lt h₁ h₂).trans_le (increase j.le_succ)).trans_le ht
  constructor
  · refine max_lt ?_ hw
    refine (Int.natAbs_add_le _ _).trans_lt <| (Nat.add_le_add hr hs).trans_lt ?_
    have hh := Nat.add_lt_add h₁ h₂
    rw [pow_succ] at ht
    exact hh.trans_le (by omega)
  refine max_lt ?_ hw
  rw [Int.natAbs_mul]
  have hh : r.natAbs*s.natAbs < 2^j := by
    unfold j
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (hr.trans_lt hm) (hs.trans_lt hn)
  exact hh.trans_le ((increase j.le_succ).trans ht)

/-- With L input bits, every signed intermediate integer needs at
most a fixed multiple of L+1 magnitude bits. The factor is uniform
over the histogram. -/
theorem peak_lt (e : Arithmetic K) {w : K → ℕ} {L : ℕ} (hw : ∀ k, w k < 2^L) :
    peak w e < 2^(factor e*(L+1)) := by
  induction e with
  | literal z =>
    apply (Nat.lt_two_pow_self (n := z.natAbs)).trans_le
    apply increase
    rw [factor,Nat.mul_succ]
    omega
  | input i =>
    simp only [peak,factor,one_mul]
    exact (hw i).trans_le (increase L.le_succ)
  | plus e f he hf =>
    exact (combine (result_le_peak w e) (result_le_peak w f) he hf).1
  | times e f he hf =>
    exact (combine (result_le_peak w e) (result_le_peak w f) he hf).2

end Arithmetic

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
