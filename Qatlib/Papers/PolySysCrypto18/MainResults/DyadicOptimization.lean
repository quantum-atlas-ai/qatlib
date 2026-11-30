/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.PolySysCrypto18.MainResults.Sec2Reductions.SourceTheta

/-! # Dyadic objective intervals for Boolean optimization

[PolySysCrypto18], Lemma 5.2 encodes an objective interval of width `2^β` by one
affine equation in `β` fresh bits. We prove this encoding pointwise over the
integer values of the already Booleanized constraints and objective.

For [PolySysCrypto18], Theorem 5.4, we verify a dyadic bisection variant with an
exact feasibility oracle for those intervals. It returns an optimizing witness
or certifies emptiness and records its query count. This conditional model
leaves the Booleanization of the original mixed constraints, the paper's
witness-dependent interval updates, and the quantum oracle implementation open.

[arXiv:1802.03856v2](https://arxiv.org/abs/1802.03856v2)
-/

set_option autoImplicit false

@[expose] public section

namespace Qatlib.Papers.PolySysCrypto18.MainResults.DyadicOptimization

open scoped BigOperators
open Qatlib.Papers.PolySysCrypto18.MainResults.Sec2Reductions

/-- The integer represented by a little-endian word of `β` Boolean bits. -/
def binaryOffset {β : ℕ} (bits : Fin β → Bool) : ℤ :=
  ((∑ i : Fin β, (bits i).toNat * 2 ^ i.val : ℕ) : ℤ)

/-- An integer objective lies in the half-open dyadic interval exactly when the
affine slack equation of [PolySysCrypto18], Lemma 5.2 has a Boolean witness.
This includes singleton intervals, where the slack word is empty. -/
theorem mem_dyadic_interval_iff_exists_bits (value lo : ℤ) (β : ℕ) :
    (lo ≤ value ∧ value < lo + 2 ^ β) ↔
      ∃ bits : Fin β → Bool, lo + binaryOffset bits - value = 0 := by
  constructor
  · rintro ⟨hl, hu⟩
    have hoff : ((value - lo).toNat : ℤ) = value - lo := Int.toNat_of_nonneg (by omega)
    have hlt : (value - lo).toNat < (2 : ℕ) ^ β := by
      exact_mod_cast (show ((value - lo).toNat : ℤ) < (2 : ℤ) ^ β by omega)
    obtain ⟨bits, hbits⟩ := binary_repr β _ hlt
    exact ⟨bits, by simp only [binaryOffset, hbits, hoff]; omega⟩
  · rintro ⟨bits, hbits⟩
    have hsum : (∑ i : Fin β, (bits i).toNat * 2 ^ i.val) ≤ 2 ^ β - 1 := by
      calc
        _ ≤ ∑ i : Fin β, 2 ^ i.val := Finset.sum_le_sum fun i _ => by
          cases bits i <;> simp
        _ = 2 ^ β - 1 := by rw [sum_fin_eq_range β (fun i => 2 ^ i), sum_two_pow]
    have hlt : (∑ i : Fin β, (bits i).toNat * 2 ^ i.val) < 2 ^ β := by
      have : 0 < (2 : ℕ) ^ β := pow_pos (by decide) _
      omega
    have hUpper : binaryOffset bits < (2 : ℤ) ^ β := by
      unfold binaryOffset
      exact_mod_cast hlt
    have hLower : 0 ≤ binaryOffset bits := Int.natCast_nonneg _
    omega

/-- Appending the affine offset equation to the Boolean constraint system
preserves exactly the solutions whose objective is in the queried interval,
as asserted by [PolySysCrypto18], Lemma 5.2. The integer equations are the
evaluations of the constraints and objective on the original Boolean word. -/
theorem exists_feasible_in_dyadic_interval_iff_exists_extended_solution {n r : ℕ}
    (constraint : Fin r → (Fin n → Bool) → ℤ) (obj : (Fin n → Bool) → ℤ)
    (lo : ℤ) (β : ℕ) :
    (∃ w, (∀ j, constraint j w = 0) ∧ lo ≤ obj w ∧ obj w < lo + 2 ^ β) ↔
    ∃ (w : Fin n → Bool) (bits : Fin β → Bool),
      (∀ j, constraint j w = 0) ∧ lo + binaryOffset bits - obj w = 0 := by
  constructor
  · rintro ⟨w, hw, hinterval⟩
    obtain ⟨bits, hbits⟩ := (mem_dyadic_interval_iff_exists_bits (obj w) lo β).mp hinterval
    exact ⟨w, bits, hw, hbits⟩
  · rintro ⟨w, bits, hw, hbits⟩
    exact ⟨w, hw, (mem_dyadic_interval_iff_exists_bits (obj w) lo β).mpr ⟨bits, hbits⟩⟩

/-- A bisection on `[lo, lo + 2^β)` queries the left half and descends into it if
it contains a witness. At a singleton it asks for the witness itself. The second
component counts the oracle calls on the chosen path. -/
def dyadicMin {X : Type*} (oracle : ℤ → ℕ → Option X) (lo : ℤ) :
    ℕ → Option X × ℕ
  | 0 => (oracle lo 0, 1)
  | β + 1 =>
      let next := if (oracle lo β).isSome then lo else lo + 2 ^ β
      let result := dyadicMin oracle next β
      (result.1, result.2 + 1)

/-- The optimization specification on an integer interval of the given width.
An empty result certifies infeasibility. A returned witness is feasible and
attains the minimum objective within the interval. -/
def IsIntervalMinimum {X : Type*} (feasible : X → Prop) (obj : X → ℤ)
    (lo width : ℤ) (result : Option X) : Prop :=
  match result with
  | none => ¬ ∃ x, feasible x ∧ lo ≤ obj x ∧ obj x < lo + width
  | some x => feasible x ∧ lo ≤ obj x ∧ obj x < lo + width ∧
      ∀ y, feasible y → lo ≤ obj y → obj y < lo + width → obj x ≤ obj y

/-- With an exact interval oracle, dyadic bisection solves the restricted
optimization problem with exactly `β + 1` calls, including the singleton
query. The result is the optimum among all feasible witnesses in the input
interval, or a certificate that it contains none. -/
theorem dyadic_min_correct {X : Type*} (feasible : X → Prop) (obj : X → ℤ)
    (oracle : ℤ → ℕ → Option X)
    (correct : ∀ lo β, (oracle lo β).elim
      (¬ ∃ x, feasible x ∧ lo ≤ obj x ∧ obj x < lo + 2 ^ β)
      (fun x => feasible x ∧ lo ≤ obj x ∧ obj x < lo + 2 ^ β))
    (lo : ℤ) (β : ℕ) :
    IsIntervalMinimum feasible obj lo (2 ^ β) (dyadicMin oracle lo β).1 ∧
      (dyadicMin oracle lo β).2 = β + 1 := by
  induction β generalizing lo with
  | zero =>
      have hc := correct lo 0
      cases h : oracle lo 0 with
      | none => simpa [dyadicMin, h, IsIntervalMinimum] using hc
      | some x =>
          rw [h] at hc
          simp only [pow_zero] at hc
          simp only [dyadicMin, h, pow_zero, IsIntervalMinimum, and_true]
          exact ⟨hc.1, hc.2.1, hc.2.2, fun y _ hl _ => by have := hc.2.2; omega⟩
  | succ β ih =>
      have hc := correct lo β
      have hsplit : (2 : ℤ) ^ (β + 1) = 2 ^ β + 2 ^ β := by rw [pow_succ, mul_two]
      have hp : (0 : ℤ) < 2 ^ β := pow_pos (by decide) _
      cases h : oracle lo β with
      | none =>
          rw [h] at hc
          obtain ⟨hmin, hcount⟩ := ih (lo + 2 ^ β)
          simp only [dyadicMin, h, Option.isSome_none, Bool.false_eq_true, ite_false,
            hcount, hsplit, and_true]
          cases hr : (dyadicMin oracle (lo + 2 ^ β) β).1 with
          | none =>
              rw [hr] at hmin
              change ¬ ∃ x, feasible x ∧ lo ≤ obj x ∧ obj x < lo + (2 ^ β + 2 ^ β)
              rintro ⟨x, hx, hl, hu⟩
              by_cases hm : obj x < lo + 2 ^ β
              · exact hc ⟨x, hx, hl, hm⟩
              · exact hmin ⟨x, hx, by omega, by omega⟩
          | some x =>
              rw [hr] at hmin
              obtain ⟨hx, hl, hu, hbest⟩ := hmin
              refine ⟨hx, by omega, by omega, fun y hy hyl hyu => ?_⟩
              have hm : lo + 2 ^ β ≤ obj y := le_of_not_gt fun hn => hc ⟨y, hy, hyl, hn⟩
              exact hbest y hy hm (by omega)
      | some witness =>
          rw [h] at hc
          obtain ⟨hmin, hcount⟩ := ih lo
          simp only [dyadicMin, h, Option.isSome_some, ite_true, hcount, hsplit, and_true]
          cases hr : (dyadicMin oracle lo β).1 with
          | none =>
              rw [hr] at hmin
              exact (hmin ⟨witness, hc⟩).elim
          | some x =>
              rw [hr] at hmin
              obtain ⟨hx, hl, hu, hbest⟩ := hmin
              refine ⟨hx, hl, by omega, fun y hy hyl _ => ?_⟩
              by_cases hm : obj y < lo + 2 ^ β
              · exact hbest y hy hyl hm
              · omega

end Qatlib.Papers.PolySysCrypto18.MainResults.DyadicOptimization
