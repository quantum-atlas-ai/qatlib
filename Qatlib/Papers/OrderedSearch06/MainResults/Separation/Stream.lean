/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Separation.Digits
public import Qatlib.Papers.OrderedSearch06.MainResults.Packing.Encode
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A single packed integer carrying all moments of a sample
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation

variable {n B D x : ℕ}

/-- Stream the rounded recurrence directly into a base-`B` integer,
least significant moment first. -/
def stream (B D x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | m+1,a,b => a + B * stream B D x m b (nextDigit D x a b)

/-- The integer sent by the recurrence starting at the constant mode. -/
def packet (B D x n : ℕ) : ℕ := stream B D x n (3*D) (x+D)

/-- From any pair of consecutive valid digits the stream encodes the
specified shifted sequence. The two initial digits need no approximation. -/
theorem stream_eq (hd : 0 < D) (hx : x ≤ 2*D) (B m j a b : ℕ)
    (hn : (j+m+1)^2 ≤ D) (ha : (a:ℤ) = shifted D x j)
    (hb : (b:ℤ) = shifted D x (j+1)) :
    (stream B D x m a b : ℤ) = Packing.encode B (fun i => shifted D x (j+i)) m := by
  induction m generalizing j a b with
  | zero => simp [stream,Packing.encode]
  | succ m ih =>
    have hj : (j+2)^2 ≤ D := (Nat.pow_le_pow_left (by omega : j+2 ≤ j+m.succ+1) _).trans hn
    have hv := advance hd x a b j ha hb (digit_bound hd hx (j+2) hj).1
    have hn' : (j+1+m+1)^2 ≤ D := by rw [show j+1+m+1 = j+m.succ+1 by omega]; exact hn
    rw [stream,Nat.cast_add,Nat.cast_mul,ha,ih (j+1) _ _ hn' hb hv,Packing.peel]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

/-- The digit stream is the ordinary base evaluation of the shifted samples. -/
theorem packet_eq (hn : (n+1)^2 ≤ D) (hx : x ≤ 2*D) (B : ℕ) :
    (packet B D x n : ℤ) = Packing.encode B (shifted D x) n := by
  have hd : 0 < D := (show 0 < (n+1)^2 by positivity).trans_le hn
  have he := stream_eq hd hx B n 0 (3*D) (x+D) (by simpa)
    (by simp [shifted,sample]; ring) (by simp [shifted,sample,abscissa]; ring)
  simpa only [packet, Nat.zero_add] using he

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
