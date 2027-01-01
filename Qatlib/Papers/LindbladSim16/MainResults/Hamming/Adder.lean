/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Boolean.Compare

@[expose] public section

/-!
# A charged ripple-carry adder for the Hamming weight network
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Hamming

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Net Signals)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Digits Has Constants available)

variable {I J K : Type} {d n k b : ℕ} {A B : Signals I}
  {x y : I → ℕ} {p : I → Bool}

private def carry (p q r : Bool) := (p && q) || ((p ^^ q) && r)

private theorem full (u v : ℕ) (r : Bool) :
    let a := u.testBit 0
    let b := v.testBit 0
    (u+v+r.toNat).testBit 0 = ((a ^^ b) ^^ r) ∧
      (u+v+r.toNat)/2 = u/2+v/2+(carry a b r).toNat := by
  simp only [Nat.testBit_zero,carry]
  by_cases hu : u % 2 = 1 <;> by_cases hv : v % 2 = 1 <;> cases r <;>
    simp [hu,hv] <;> omega

theorem weaken (h : Digits A d x) (hs : A ⊆ B) : Digits B d x :=
  ⟨h.1,fun i hi => hs (h.2 i hi)⟩

theorem half (h : Digits A (d+1) x) : Digits A d (fun i => x i /2) := by
  refine ⟨fun i => ?_,fun j hj => ?_⟩
  · have hi := h.1 i
    rw [pow_succ] at hi
    dsimp only
    omega
  · simp only [Nat.testBit_div_two]
    exact h.2 (j+1) (by omega)

/-- Each input is a little-endian d-bit value. The extra input is
the incoming carry. All d+1 output bits, including overflow, are
available for at most six binary cells per position. -/
theorem add (hx : Digits A d x) (hy : Digits A d y) (hp : p ∈ A) :
    ∃ B, Net A B (6*d) ∧ Digits B (d+1) (fun i => x i+y i+(p i).toNat) := by
  induction d generalizing A x y p with
  | zero =>
    have he (i : I) : x i+y i+(p i).toNat = (p i).toNat := by
      have a := hx.1 i
      have b := hy.1 i
      simp only [pow_zero] at a b
      omega
    simp only [he,mul_zero]
    refine ⟨A,Net.subset (Set.Subset.rfl),fun i => ?_,fun j hj => ?_⟩
    · dsimp only
      cases p i <;> decide
    · have hj' : j = 0 := by omega
      rw [hj',show (fun i => (p i).toNat.testBit 0) = p from
        funext fun i => by cases p i <;> decide]
      exact hp
  | succ d ih =>
    let a := fun i => (x i).testBit 0
    let b := fun i => (y i).testBit 0
    let c := fun i => carry (a i) (b i) (p i)
    let z := fun i => (a i ^^ b i) ^^ p i
    have ha : Has A a 0 := available (hx.2 0 (by omega))
    have hb : Has A b 0 := available (hy.2 0 (by omega))
    have hz : Has A z 2 := (ha.binary hb Bool.xor).binary (available hp) Bool.xor
    have hc : Has A c 4 := (ha.binary hb Bool.and).binary
      ((ha.binary hb Bool.xor).binary (available hp) Bool.and) Bool.or
    let T := A ∪ ({z} ∪ {c})
    have hs : A ⊆ T := Set.subset_union_left
    have h : c ∈ T := .inr (.inr rfl)
    obtain ⟨U,hU,hu⟩ := ih (weaken (half hx) hs) (weaken (half hy) hs) h
    refine ⟨_,((Net.both hz hc).chain hU.keep).increase (by omega),?_,?_⟩
    · intro i
      have hi := hu.1 i
      change x i/2+y i/2+(carry _ _ _).toNat < _ at hi
      rw [←(full (x i) (y i) (p i)).2] at hi
      rw [pow_succ _ (d+1)]
      dsimp only
      omega
    · intro j hj
      cases j with
      | zero =>
        have h₀ : (fun i => (x i+y i+(p i).toNat).testBit 0) = z :=
          funext fun i => (full _ _ _).1
        rw [h₀]
        exact .inl (.inr (.inl rfl))
      | succ j =>
        have he := fun i => (full (x i) (y i) (p i)).2
        simp only [Nat.testBit_succ,he]
        exact .inr (hu.2 j (by omega))

end Qatlib.Papers.LindbladSim16.MainResults.Hamming
