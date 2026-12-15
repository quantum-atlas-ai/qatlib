/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic

/-!
# Fibers of additive digit maps

Gives a square-zero binomial identity and counts fibers of maps between finite
additive groups by identifying a nonempty fiber with the kernel.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Concepts.SemidirectHSP.DigitFibers

variable {R : Type*} [CommRing R]

/-- One addition pow of square zero. -/
theorem one_add_pow_of_sq_zero (δ : R) (h : δ * δ = 0) :
    ∀ k : ℕ, (1 + δ) ^ k = 1 + (k : R) * δ := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have hk : ((k : R) * δ) * δ = 0 := by rw [mul_assoc, h, mul_zero]
      rw [pow_succ, ih]
      calc (1 + (k : R) * δ) * (1 + δ)
          = 1 + (k : R) * δ + δ + ((k : R) * δ) * δ := by ring
        _ = 1 + ((k + 1 : ℕ) : R) * δ := by rw [hk]; push_cast; ring

/-- Sum ap digits. -/
theorem sum_ap_digits {ι : Type*} (s : Finset ι) (x : ι → R) (e : ι → ℕ) (δ : R)
    (h : δ * δ = 0) :
    ∑ i ∈ s, x i * (1 + δ) ^ (e i) = (∑ i ∈ s, x i) + δ * ∑ i ∈ s, (e i : R) * x i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_add_pow_of_sq_zero δ h (e i)]
  ring

section Counting

variable {V β : Type*} [AddCommGroup V] [Fintype V]
  [AddCommGroup β] [Fintype β]

omit [Fintype V] [Fintype β] in
/-- Cardinality fiber addition hom. -/
theorem card_fiber_addHom (L : V →+ β) (hL : Function.Surjective L) (b : β) :
    Nat.card {v : V // L v = b} = Nat.card L.ker := by
  classical
  obtain ⟨v₀, hv₀⟩ := hL b
  let F : L.ker → {v : V // L v = b} := fun k =>
    ⟨v₀ + (k : V), by
      have hk : L (k : V) = 0 := k.2
      rw [map_add, hv₀, hk, add_zero]⟩
  have hbij : Function.Bijective F := by
    constructor
    · rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ he
      have h : (v₀ + (k₁ : V)) = (v₀ + (k₂ : V)) := congrArg Subtype.val he
      exact Subtype.ext (add_left_cancel h)
    · rintro ⟨v, hv⟩
      have hmem : v - v₀ ∈ L.ker := by
        rw [AddMonoidHom.mem_ker, map_sub, hv, hv₀, sub_self]
      refine ⟨⟨v - v₀, hmem⟩, ?_⟩
      apply Subtype.ext
      dsimp only [F]
      abel
  exact Nat.card_congr (Equiv.ofBijective F hbij).symm

omit [Fintype V] [Fintype β] in
/-- Cardinality kernel addition hom. -/
theorem card_ker_addHom (L : V →+ β) (hL : Function.Surjective L) :
    Nat.card L.ker * Nat.card β = Nat.card V := by
  have h1 : Nat.card V = Nat.card (V ⧸ L.ker) * Nat.card L.ker :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup L.ker
  have h2 : Nat.card (V ⧸ L.ker) = Nat.card β :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective L hL).toEquiv
  rw [h1, h2, mul_comm]

end Counting

open scoped Classical in
/-- Cardinality linear system pair. -/
theorem card_linear_system_pair {p n : ℕ} [Fact p.Prime]
    (a₁ a₂ : Fin n → ZMod p)
    (hL : Function.Surjective fun e : Fin n → ZMod p =>
      (∑ i, a₁ i * e i, ∑ i, a₂ i * e i))
    (w : ZMod p × ZMod p) :
    Nat.card {e : Fin n → ZMod p //
        (∑ i, a₁ i * e i, ∑ i, a₂ i * e i) = w} * p ^ 2 = p ^ n := by
  classical
  let L : (Fin n → ZMod p) →+ (ZMod p × ZMod p) :=
    { toFun := fun e => (∑ i, a₁ i * e i, ∑ i, a₂ i * e i)
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Prod.mk_add_mk] }
  have hL' : Function.Surjective L := hL
  have hV : Nat.card (Fin n → ZMod p) = p ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hβ : Nat.card (ZMod p × ZMod p) = p ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
    ring
  have hker : Nat.card ↥L.ker * p ^ 2 = p ^ n := by
    have h := card_ker_addHom L hL'
    rwa [hβ, hV] at h
  change Nat.card {e : Fin n → ZMod p // L e = w} * p ^ 2 = p ^ n
  rw [card_fiber_addHom L hL' w, hker]

end Qatlib.Concepts.SemidirectHSP.DigitFibers
