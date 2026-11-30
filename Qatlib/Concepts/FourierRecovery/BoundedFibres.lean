/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Bounded fibres of a periodic function

An integer oracle of period `q` has fibres of size at most `m` on the quotient when
any `m + 1` representatives with the same label include two congruent representatives.
-/

@[expose] public section

namespace Qatlib.Concepts.FourierRecovery.BoundedFibres

variable {S : Type*} {q m : ℕ}

/-- A bound on the cardinalities of the oracle fibres modulo `q`. -/
def Bounded (h : ℤ → S) (q m : ℕ) : Prop :=
  ∀ x : Fin (m + 1) → ℤ,
    (∀ i j, x i ≡ x j [ZMOD (q : ℤ)] → i = j) →
    ¬ ∀ i, h (x i) = h (x 0)

/-- A period remains a period when restricted to multiples of a divisor. -/
theorem periodic_restrict {h : ℤ → S} {z d : ℕ} (hz : z * d = q)
    (hp : ∀ ⦃x y : ℤ⦄, x ≡ y [ZMOD (q : ℤ)] → h x = h y)
    {x y : ℤ} (hxy : x ≡ y [ZMOD (d : ℤ)]) : h (z * x) = h (z * y) := by
  apply hp
  simpa [← Int.natCast_mul, hz] using hxy.mul_left' (c := (z : ℤ))

/-- The fibre bound descends to the smaller modulus on the same restriction. -/
theorem bounded_restrict {h : ℤ → S} {z d : ℕ} (hz : z * d = q)
    (hz0 : z ≠ 0) (hb : Bounded h q m) : Bounded (fun x => h (z * x)) d m := by
  intro x hinj hlabels
  apply hb (fun i => z * x i) _ hlabels
  intro i j hij
  apply hinj i j
  have hz' : (z : ℤ) ≠ 0 := by exact_mod_cast hz0
  apply Int.ModEq.mul_left_cancel' hz'
  simpa [← Int.natCast_mul, hz] using hij

/-- Distinct test points at distance at most `m` permit cancellation modulo `q`. -/
private theorem test_difference_gcd (hm : m < q.minFac) {i j : Fin (m + 1)}
    (hij : i ≠ j) : Int.gcd (q : ℤ) ((j.val : ℤ) - i.val) = 1 := by
  change q.gcd ((j.val : ℤ) - i.val).natAbs = 1
  apply Nat.gcd_eq_one_of_lt_minFac
  · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    omega
  · have hi := i.isLt
    have hj := j.isLt
    omega

/-- The `m + 1` test queries on the candidate kernel line verify a coefficient. -/
theorem coefficient_modEq_of_tests {h : ℤ → S} (hq : 0 < q)
    (hm : m < q.minFac) (hb : Bounded h q m) (a candidate : ℤ)
    (htest : ∀ i : Fin (m + 1), h ((a - candidate) * i.val) = h 0) :
    a ≡ candidate [ZMOD (q : ℤ)] := by
  by_contra hne
  apply hb (fun i => (a - candidate) * i.val)
  · intro i j hij
    by_contra hneij
    have hdiv := Int.modEq_iff_dvd.mp hij
    change (q : ℤ) ∣ (a - candidate) * (j.val : ℤ) - (a - candidate) * i.val at hdiv
    rw [← mul_sub] at hdiv
    have hprod : (a - candidate) * ((j.val : ℤ) - i.val) ≡
        0 * ((j.val : ℤ) - i.val) [ZMOD (q : ℤ)] := by
      rw [zero_mul, Int.modEq_zero_iff_dvd]
      exact hdiv
    have hc := Int.ModEq.cancel_right_div_gcd (by exact_mod_cast hq) hprod
    rw [test_difference_gcd hm hneij] at hc
    apply hne
    simpa using hc.add_right candidate
  · intro i
    simpa using htest i

end Qatlib.Concepts.FourierRecovery.BoundedFibres
