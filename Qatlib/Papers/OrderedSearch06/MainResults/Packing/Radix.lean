/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Packing.Binary
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A binary digit check for long autocorrelation certificates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Packing

open Finset
open Qatlib.Papers.OrderedInsert99.MainResults.Circle


variable {b n V j d e : ℕ}

/-- A centered signed entry in a short block of base-`2^(b+1)` digits. -/
def signed (b : ℕ) (data : ℕ → ℕ) (i : ℕ) : ℤ :=
  (((data (i/8) >>> ((b+1)*(i%8))) % 2^(b+1) : ℕ) : ℤ) - ↑(2^b : ℕ)

/-- The magnitude bound depends only on the input format, even on
incomplete blocks or entries supplied by an untrusted generator. -/
theorem signed_bound (b : ℕ) (data : ℕ → ℕ) (i : ℕ) : |signed b data i| ≤ ↑(2^b : ℕ) := by
  have h := Nat.mod_lt (data (i/8) >>> ((b+1)*(i%8))) (by positivity : 0 < 2^(b+1))
  rw [pow_succ] at h
  rw [signed,abs_le,pow_succ]
  omega

/-- Read an offset binary digit from a nonnegative product. -/
def atLag (b n V x j : ℕ) : ℤ :=
  (((x >>> (b*(n-1+j))) % 2^b : ℕ) : ℤ) - offset n V

/-- The shift used by the checker has exactly the Euclidean-division
meaning in the signed multiplication theorem. -/
theorem atLag_eq (v : ℕ → ℤ) (hv : ∀ i < n, |v i| ≤ V)
    (hb : 2 * offset n V < ↑(2^b : ℕ)) (hd : n ≤ 2^d)
    (hx : 0 ≤ fastProduct (2^b) n d V v) (hj : j < n) :
    atLag b n V (fastProduct (2^b) n d V v).toNat j = corr n v j := by
  rw [← entry_eq v V hv hb hj,← fastProduct_eq _ _ _ hd,
    entry,digit,atLag,Nat.shiftRight_eq_div_pow,← pow_mul,
    Int.natCast_emod,Int.natCast_ediv,Int.toNat_of_nonneg hx]

/-- At lag zero the surplus covers twice the full tail allowance. At
each remaining lag the residual lies in the declared integer interval. -/
def checkDigit (n e : ℕ) (w c : ℕ → ℤ) (j : ℕ) : Bool :=
  if j = 0 then decide (2*(n:ℤ)*e ≤ w 0-c 0)
  else if j < n then decide (-(e:ℤ) ≤ w j-c j) && decide (w j-c j ≤ (e:ℤ))
  else true

/-- The integer sign and width tests are part of the certificate. -/
def fastCheck (b n d V : ℕ) (w v : ℕ → ℤ) (e : ℕ) : Bool :=
  let x := fastProduct (2^b) n d V v
  decide (n ≤ 2^d) && decide (2 * offset n V < ↑(2^b : ℕ)) && decide (0 ≤ x) &&
    every (checkDigit n e w (atLag b n V x.toNat)) d 0

/-- A successful binary check supplies the same global positivity
certificate as evaluating every correlation separately. -/
theorem fastChecked (hn : 0 < n) {w v : ℕ → ℤ} (hv : ∀ i < n, |v i| ≤ V)
    (h : fastCheck b n d V w v e) : test n w v e := by
  simp only [fastCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd,hb⟩,hx⟩,he⟩ := h
  have hf (i : ℕ) (hi : i < n) := every_ok he (Nat.zero_le i) (by omega)
  have hc := hf 0 hn
  rw [checkDigit,ite_eq_left rfl,atLag_eq v hv hb hd hx hn] at hc
  rw [test,hc,Bool.true_and]
  suffices ∀ m < n, tailTest n w v e m from this (n-1) (by omega)
  intro m
  induction m with
  | zero => intro _;rfl
  | succ m ih =>
    intro hm
    have ht := hf (m+1) hm
    rw [checkDigit,ite_eq_right (by omega : m+1 ≠ 0),ite_eq_left hm,
      atLag_eq v hv hb hd hx hm] at ht
    rw [tailTest,ih (by omega),Bool.true_and]
    exact ht

end Qatlib.Papers.OrderedSearch06.MainResults.Packing
