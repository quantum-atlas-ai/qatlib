/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SimonSymKey16.FeistelPeriod.Algebra
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

@[expose] public section

/-!
# Two-point collision rates for the random permutation model

Section 3 of [SantoliSchaffner2017] compares a structured permutation with a
uniform permutation on two registers. For two distinct inputs we count the
full permutation law, including the dependence between their outputs. For
register size `D`, the collision probabilities of the shifted first outputs
are `1/(D+1)` with equal shifts and `D/(D²-1)` with distinct shifts.
-/

set_option autoImplicit false

open Qatlib.Papers.SimonSymKey16.FeistelPeriod
open scoped Classical BigOperators

namespace Qatlib.Papers.SimonSymKey16.RandomAnalysis

/-- Ordered outcomes drawn without replacement. -/
abbrev DistinctPair (A : Type) := {p : A × A // p.1 ≠ p.2}

/-- Probability of an event in the uniform finite law. -/
noncomputable def uniformFraction (A : Type) (P : A → Prop) : ℝ :=
  (Nat.card {x // P x} : ℝ) / Nat.card A

/-- The ordered pair of images of two distinct points under a permutation. -/
def permutationImages {A : Type} (u v : A) (huv : u ≠ v)
    (σ : Equiv.Perm A) : DistinctPair A := ⟨(σ u, σ v), fun h => huv (σ.injective h)⟩

private theorem permutation_event_count {A : Type} [Fintype A] (u v : A) (huv : u ≠ v)
    (P : DistinctPair A → Prop) :
    Fintype.card {σ : Equiv.Perm A // P (permutationImages u v huv σ)} =
      Fintype.card {p // P p} * (Fintype.card A - 2).factorial := by
  classical
  let f := permutationImages u v huv
  let src := Finset.univ.filter (fun σ => P (f σ))
  let dst := Finset.univ.filter P
  have maps : (src : Set (Equiv.Perm A)).MapsTo f dst := by
    intro σ h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
  have hfiber (p : DistinctPair A) (hp : p ∈ dst) :
      (src.filter fun σ => f σ = p).card = (Fintype.card A - 2).factorial := by
    have hg : P p := (Finset.mem_filter.mp hp).2
    have hset : (src.filter fun σ => f σ = p) =
        Finset.univ.filter (fun σ : Equiv.Perm A => σ u = p.val.1 ∧ σ v = p.val.2) := by
      ext σ
      have hiff : f σ = p ↔ σ u = p.val.1 ∧ σ v = p.val.2 := by
        constructor
        · intro h
          have he := congrArg Subtype.val h
          exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
        · rintro ⟨h₁, h₂⟩
          exact Subtype.ext (Prod.ext h₁ h₂)
      simp only [src, Finset.mem_filter, Finset.mem_univ, true_and, hiff]
      exact ⟨And.right, fun h => ⟨(hiff.mpr h).symm ▸ hg, h⟩⟩
    rw [hset, ← Fintype.card_subtype, card_fiber u v p.val.1 p.val.2 huv p.property]
  rw [Fintype.card_subtype, Fintype.card_subtype]
  change src.card = dst.card * (Fintype.card A - 2).factorial
  calc
    src.card = ∑ p ∈ dst, (src.filter fun σ => f σ = p).card :=
      Finset.card_eq_sum_card_fiberwise maps
    _ = ∑ _p ∈ dst, (Fintype.card A - 2).factorial := Finset.sum_congr rfl hfiber
    _ = _ := by simp

/-- The two images of distinct input points under a uniform permutation are uniform on
ordered distinct output pairs. This statement holds for every event on the pair. -/
theorem uniform_permutation_pair_law {A : Type} [Fintype A] (u v : A) (huv : u ≠ v)
    (P : DistinctPair A → Prop) :
    uniformFraction (Equiv.Perm A) (fun σ => P (permutationImages u v huv σ)) =
      uniformFraction (DistinctPair A) P := by
  classical
  have hd : Fintype.card (Equiv.Perm A) =
      Fintype.card (DistinctPair A) * (Fintype.card A - 2).factorial := by
    simpa only [Fintype.card_subtype, Finset.filter_true, Finset.card_univ]
      using permutation_event_count u v huv (fun _ => True)
  simp only [uniformFraction, Nat.card_eq_fintype_card]
  rw [permutation_event_count u v huv P, hd]
  push_cast
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private theorem card_distinct_pair (A : Type) [Fintype A] :
    Fintype.card (DistinctPair A) = Fintype.card A * (Fintype.card A - 1) := by
  let e : DistinctPair A ≃ Σ a : A, {b : A // b ≠ a} := {
    toFun := fun p => ⟨p.val.1, p.val.2, p.property.symm⟩
    invFun := fun p => ⟨(p.1, p.2.val), p.2.property.symm⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have h (a : A) : Fintype.card {b : A // b ≠ a} = Fintype.card A - 1 := by
    have h₁ : Fintype.card {b : A // b = a} = 1 := by
      rw [Fintype.card_subtype, show Finset.univ.filter (fun b : A => b = a) = {a} from by ext; simp,
        Finset.card_singleton]
    rw [Fintype.card_subtype_compl (fun b => b = a), h₁]
  simp_rw [h]
  simp

private theorem nat_card_distinct_pair (A : Type) [Fintype A] :
    Nat.card (DistinctPair A) = Nat.card A * (Nat.card A - 1) := by
  simpa only [Nat.card_eq_fintype_card] using card_distinct_pair A

private def matchesProjection {A : Type} [Add A] (c d : A) (p : DistinctPair (A × A)) : Prop :=
  p.val.1.1 + c = p.val.2.1 + d

private def sameShiftEquiv {A : Type} [AddCommGroup A] (c : A) :
    {p : DistinctPair (A × A) // matchesProjection c c p} ≃ A × DistinctPair A where
  toFun p := (p.val.val.1.1, ⟨(p.val.val.1.2, p.val.val.2.2), fun h =>
    p.val.property (Prod.ext (add_right_cancel p.property) h)⟩)
  invFun p := ⟨⟨((p.1, p.2.val.1), (p.1, p.2.val.2)), fun h => p.2.property (congrArg Prod.snd h)⟩, rfl⟩
  left_inv p := by
    have h : p.val.val.1.1 = p.val.val.2.1 := add_right_cancel p.property
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext h rfl)))
  right_inv _ := rfl

private def differentShiftEquiv {A : Type} [AddCommGroup A] (c d : A) (hcd : c ≠ d) :
    {p : DistinctPair (A × A) // matchesProjection c d p} ≃ A × A × A where
  toFun p := (p.val.val.1.1, p.val.val.1.2, p.val.val.2.2)
  invFun p := ⟨⟨((p.1, p.2.1), (p.1+c-d, p.2.2)), fun h => by
    have hh : p.1 = p.1+c-d := congrArg Prod.fst h
    have h' := (sub_eq_iff_eq_add.mp hh.symm)
    exact hcd (add_left_cancel h')⟩, sub_add_cancel _ _ |>.symm⟩
  left_inv p := by
    have h : p.val.val.1.1+c-d = p.val.val.2.1 := sub_eq_iff_eq_add.mpr p.property
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext h rfl)))
  right_inv _ := rfl

/-- Exact two-point collision fraction for a uniformly random permutation on `A × A`.
Equal shifts exclude one output of the same first-coordinate class. Distinct shifts force
distinct first coordinates, so every second coordinate remains available. -/
theorem shifted_projection_collision_fraction {A : Type} [Fintype A] [AddCommGroup A]
    (hA : 1 < Fintype.card A) (u v : A × A) (huv : u ≠ v) (c d : A) :
    uniformFraction (Equiv.Perm (A × A)) (fun σ => (σ u).1+c = (σ v).1+d) =
      if c=d then 1 / ((Fintype.card A : ℝ)+1)
      else (Fintype.card A : ℝ) / ((Fintype.card A : ℝ)^2-1) := by
  change uniformFraction (Equiv.Perm (A × A))
    (fun σ => matchesProjection c d (permutationImages u v huv σ)) = _
  rw [uniform_permutation_pair_law u v huv (matchesProjection c d), uniformFraction,
    nat_card_distinct_pair, Nat.card_prod]
  let D := Fintype.card A
  have hD : (1:ℝ) < D := by exact_mod_cast hA
  have hD0 : (D:ℝ) ≠ 0 := by linarith
  have hD1 : (D:ℝ)-1 ≠ 0 := by linarith
  have hDp : (D:ℝ)+1 ≠ 0 := by linarith
  have hDsq : (D:ℝ)^2-1 ≠ 0 := by nlinarith
  have hd : 0 < D := by omega
  have hDD : 1 ≤ D*D := Nat.succ_le_of_lt (Nat.mul_pos hd hd)
  by_cases hcd : c=d
  · subst d
    rw [ite_eq_left rfl, Nat.card_congr (sameShiftEquiv c), Nat.card_prod, nat_card_distinct_pair]
    simp only [Nat.card_eq_fintype_card (α := A)]
    change ((D*(D*(D-1)) : ℕ) : ℝ) / ((D*D*(D*D-1) : ℕ) : ℝ) = _
    push_cast [Nat.cast_sub (show 1 ≤ D by omega), Nat.cast_sub hDD]
    field_simp [hD0, hDp, hD1]
    ring
  · rw [ite_eq_right hcd, Nat.card_congr (differentShiftEquiv c d hcd), Nat.card_prod, Nat.card_prod]
    simp only [Nat.card_eq_fintype_card (α := A)]
    change ((D*(D*D) : ℕ) : ℝ) / ((D*D*(D*D-1) : ℕ) : ℝ) = (D:ℝ)/((D:ℝ)^2-1)
    push_cast [Nat.cast_sub hDD]
    field_simp [hD0, hDsq]

/-- The two selectable blocks from the Section 3 random-permutation experiment. -/
def selectedBlock {n : ℕ} (α β : Block n) (b : Bool) : Block n := if b then β else α

/-- The projected and shifted label in the random-permutation branch. -/
def projectedLabel {n : ℕ} (σ : Equiv.Perm (Block n × Block n)) (α β : Block n)
    (x : Bool × Block n) : Block n :=
  (σ (x.2, selectedBlock α β x.1)).1 + selectedBlock α β x.1

/-- The exact collision rate for any distinct two inputs of the source random branch. -/
theorem random_feistel_reference_collision {n : ℕ} (α β : Block n) (hαβ : α ≠ β)
    (x y : Bool × Block n) (hxy : x ≠ y) :
    uniformFraction (Equiv.Perm (Block n × Block n))
      (fun σ => projectedLabel σ α β x = projectedLabel σ α β y) =
        if x.1=y.1 then 1 / ((2:ℝ)^n+1) else (2:ℝ)^n / (((2:ℝ)^n)^2-1) := by
  have hs (b c : Bool) : selectedBlock α β b = selectedBlock α β c ↔ b=c := by
    cases b <;> cases c <;> simp [selectedBlock, hαβ, Ne.symm hαβ]
  have hdist : (x.2, selectedBlock α β x.1) ≠ (y.2, selectedBlock α β y.1) := by
    intro h
    exact hxy (Prod.ext ((hs _ _).mp (congrArg Prod.snd h)) (congrArg Prod.fst h))
  have hcard : 1 < Fintype.card (Block n) := Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨α, β, hαβ⟩⟩
  unfold projectedLabel
  rw [shifted_projection_collision_fraction hcard _ _ hdist
    (selectedBlock α β x.1) (selectedBlock α β y.1), hs]
  simp [Block]

end Qatlib.Papers.SimonSymKey16.RandomAnalysis
