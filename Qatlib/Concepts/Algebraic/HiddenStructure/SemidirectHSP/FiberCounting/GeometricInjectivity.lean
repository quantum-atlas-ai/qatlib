/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic

/-!
# Geometric sums on modular intervals

Relates injectivity of the modular sum map to its period and gives a concrete
four-element counterexample.
-/

@[expose] public section

namespace Qatlib.Concepts.SemidirectHSP.GeometricInjectivity

/-- M. -/
def M {R : Type*} [CommSemiring R] (ν : R) (b : ℕ) : R :=
  (Finset.range b).sum (fun j => ν ^ j)

/-- M zero. -/
theorem M_zero {R : Type*} [CommSemiring R] (ν : R) : M ν 0 = 0 := by
  simp [M]

/-- M addition. -/
theorem M_add {R : Type*} [CommSemiring R] (ν : R) (b d : ℕ) :
    M ν (b + d) = M ν b + ν ^ b * M ν d := by
  rw [M, Finset.sum_range_add]
  congr 1
  rw [M, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]

/-- Injectivity equivalence. -/
theorem inj_iff {R : Type*} [CommRing R] (ν : R) (hν : IsUnit ν) (m : ℕ) :
    (∀ a b, a < m → b < m → M ν a = M ν b → a = b) ↔
      (∀ d, 0 < d → d < m → M ν d ≠ 0) := by
  constructor
  · intro hinj d hd hdm hzero
    have hsame : M ν 0 = M ν d := by rw [M_zero ν, hzero]
    have heq : 0 = d := hinj 0 d (by omega) hdm hsame
    omega
  · intro hno a b ha hb hab
    rcases le_total a b with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have hd : d < m := by omega
      by_cases hd0 : d = 0
      · omega
      · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
        have hEq : M ν (a + d) = M ν a := hab.symm
        rw [M_add] at hEq
        have hprod : ν ^ a * M ν d = 0 := by
          have := congrArg (fun z => z - M ν a) hEq
          simpa [add_comm, add_left_comm, add_assoc] using this
        have hunit : IsUnit (ν ^ a) := hν.pow a
        have hzero : M ν d = 0 := hunit.mul_right_eq_zero.mp hprod
        exact absurd hzero (hno d hdpos hd)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have hd : d < m := by omega
      by_cases hd0 : d = 0
      · omega
      · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
        have hEq : M ν (b + d) = M ν b := hab
        rw [M_add] at hEq
        have hprod : ν ^ b * M ν d = 0 := by
          have := congrArg (fun z => z - M ν b) hEq
          simpa [add_comm, add_left_comm, add_assoc] using this
        have hunit : IsUnit (ν ^ b) := hν.pow b
        have hzero : M ν d = 0 := hunit.mul_right_eq_zero.mp hprod
        exact absurd hzero (hno d hdpos hd)

/-- Per criterion. -/
theorem per_criterion {R : Type*} [CommRing R] (ν : R) (hν : IsUnit ν)
    (per m : ℕ) (hper : 0 < per)
    (hZ : ∀ d, 0 < d → (M ν d = 0 ↔ per ∣ d)) :
    (∀ a b, a < m → b < m → M ν a = M ν b → a = b) ↔ m ≤ per := by
  rw [inj_iff ν hν m]
  constructor
  · intro h
    by_contra hnot
    have hlt : per < m := Nat.lt_of_not_ge hnot
    have hzero : M ν per = 0 := (hZ per hper).mpr (dvd_refl per)
    exact h per hper hlt hzero
  · intro hm d hd hdm hzero
    have hdvd : per ∣ d := (hZ d hd).mp hzero
    have hle : per ≤ d := Nat.le_of_dvd hd hdvd
    omega

/-- M4 0. -/
theorem M4_0 : M (3 : ZMod 4) 0 = 0 := M_zero _
/-- M4 1. -/
theorem M4_1 : M (3 : ZMod 4) 1 = 1 := by decide
/-- M4 2. -/
theorem M4_2 : M (3 : ZMod 4) 2 = 0 := by decide
/-- M4 3. -/
theorem M4_3 : M (3 : ZMod 4) 3 = 1 := by decide
/-- M4 4. -/
theorem M4_4 : M (3 : ZMod 4) 4 = 0 := by decide

/-- M4 two multiplication. -/
theorem M4_two_mul (k : ℕ) : M (3 : ZMod 4) (2 * k) = 0 := by
  induction k with
  | zero => simp [M]
  | succ k ih =>
    have h : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [h, M_add, ih, M4_2, mul_zero, add_zero]

/-- M4 two multiplication addition one. -/
theorem M4_two_mul_add_one (k : ℕ) : M (3 : ZMod 4) (2 * k + 1) = 1 := by
  rw [M_add, M4_two_mul, zero_add, M4_1, mul_one]
  have h32 : (3 : ZMod 4) ^ 2 = 1 := by decide
  rw [pow_mul, h32, one_pow]

/-- M4 zero equivalence. -/
theorem M4_zero_iff (d : ℕ) : M (3 : ZMod 4) d = 0 ↔ 2 ∣ d := by
  have h2 := Nat.mod_two_eq_zero_or_one d
  rcases h2 with h | h
  · have hd : d = 2 * (d / 2) := by omega
    rw [hd, M4_two_mul]
    exact ⟨fun _ => ⟨d / 2, rfl⟩, fun _ => rfl⟩
  · have hd : d = 2 * (d / 2) + 1 := by omega
    rw [hd, M4_two_mul_add_one]
    constructor
    · intro hcontra
      exact absurd hcontra (by decide : (1 : ZMod 4) ≠ 0)
    · intro hdvd
      exfalso
      obtain ⟨c, hc⟩ := hdvd
      omega

/-- Is unit three four. -/
theorem isUnit_three_four : IsUnit (3 : ZMod 4) := by
  refine ⟨⟨3, 3, ?_, ?_⟩, rfl⟩ <;> decide

/-- Per two q4. -/
theorem per_two_q4 :
    (∀ a b, a < 4 → b < 4 → M (3 : ZMod 4) a = M (3 : ZMod 4) b → a = b) ↔ 4 ≤ 2 :=
  per_criterion (3 : ZMod 4) isUnit_three_four 2 4 (by norm_num)
    (fun d _ => M4_zero_iff d)

/-- Not injectivity q4. -/
theorem not_inj_q4 :
    ¬ (∀ a b, a < 4 → b < 4 → M (3 : ZMod 4) a = M (3 : ZMod 4) b → a = b) := by
  intro h
  have h42 : 4 ≤ 2 := per_two_q4.mp h
  omega

/-- Injectivity fin2. -/
theorem inj_fin2 : Function.Injective (fun b : Fin 2 => M (3 : ZMod 4) b) := by
  decide

/-- Fiber zero cardinality. -/
theorem fiber_zero_card : Fintype.card {b : Fin 4 // M (3 : ZMod 4) b = 0} = 2 := by
  decide

/-- Fiber one cardinality. -/
theorem fiber_one_card : Fintype.card {b : Fin 4 // M (3 : ZMod 4) b = 1} = 2 := by
  decide

/-- Four over four. -/
theorem four_over_four : ((4 : ℚ) / 4) = 1 := by norm_num

/-- Zero fiber inequality one. -/
theorem zero_fiber_ne_one :
    (Fintype.card {b : Fin 4 // M (3 : ZMod 4) b = 0} : ℚ) ≠ (4 : ℚ) / 4 := by
  rw [fiber_zero_card, four_over_four]
  norm_num

end Qatlib.Concepts.SemidirectHSP.GeometricInjectivity
