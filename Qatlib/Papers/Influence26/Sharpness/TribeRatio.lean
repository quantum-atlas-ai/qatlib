/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.Sharpness.TribeCertificates
import Mathlib.Tactic

/-!
# The two one-sided failures for tribes

[Turturean2026], §9.1. Exact rows on the accepting fiber give the reciprocal-cost
average in the example. Complementing the predicate interchanges which average is removed.
-/

@[expose] public section
namespace Qatlib.Papers.Influence26.Sharpness
open scoped Classical BigOperators

/-- Probability that changing one bit changes the truth of a predicate on tribes inputs. -/
noncomputable def tribeFlipMass {w m : ℕ} (P : TribeInput w m → Prop) (i : Fin m) (j : Fin w) : ℝ :=
  finiteMass (fun x => ¬(P x ↔ P (toggleTribe i j x)))

/-- A fractional certificate for an arbitrary predicate on tribes inputs. -/
def tribePredicateRow {w m : ℕ} (P : TribeInput w m → Prop) (x : TribeInput w m)
    (a : Fin m → Fin w → ℝ) : Prop :=
  (∀ i j, 0 ≤ a i j) ∧ ∀ y, ¬(P x ↔ P y) →
    1 ≤ ∑ i, ∑ j, if x i j ≠ y i j then a i j else 0

/-- Complementation preserves each influence and all fractional certificates. -/
theorem tribe_complement_invariants {w m : ℕ} (P : TribeInput w m → Prop) :
    (∀ i j, tribeFlipMass (fun x => ¬P x) i j = tribeFlipMass P i j) ∧
    ∀ x a, tribePredicateRow (fun z => ¬P z) x a ↔ tribePredicateRow P x a := by
  constructor
  · intro i j
    apply congrArg finiteMass
    funext x
    apply propext
    tauto
  · intro x a
    have h (y : TribeInput w m) : (¬(¬P x ↔ ¬P y)) ↔ ¬(P x ↔ P y) := by tauto
    simp only [tribePredicateRow, h]

/-- Uniform average of the reciprocal row cost restricted to an indicated fiber. -/
noncomputable def tribeReciprocal {w m : ℕ} (P : TribeInput w m → Prop)
    (a : TribeInput w m → Fin m → Fin w → ℝ) : ℝ :=
  (∑ x, if P x then 1 / tribeRowCost (a x) else 0) / Fintype.card (TribeInput w m)

private theorem reciprocal_constant_fiber {w m : ℕ} (P : TribeInput w m → Prop)
    (a : TribeInput w m → Fin m → Fin w → ℝ) (hc : ∀ x, P x → tribeRowCost (a x) = w) :
    tribeReciprocal P a = finiteMass P / w := by
  have e (x : TribeInput w m) :
      (if P x then 1 / tribeRowCost (a x) else 0) = (if P x then (1:ℝ) else 0) / w := by
    by_cases h : P x
    · simp [h, hc x h]
    · simp [h]
  unfold tribeReciprocal finiteMass
  calc
    _ = (∑ x, (if P x then (1:ℝ) else 0) / w) / Fintype.card (TribeInput w m) := by
      apply congrArg (fun z : ℝ => z / Fintype.card (TribeInput w m))
      exact Finset.sum_congr rfl (fun x _ => e x)
    _ = _ := by rw [← Finset.sum_div]; ring

private theorem finiteMass_add_not {X : Type} [Fintype X] [Nonempty X] (P : X → Prop) :
    finiteMass P + finiteMass (fun x => ¬P x) = 1 := by
  unfold finiteMass
  rw [← add_div, ← Finset.sum_add_distrib]
  have hc : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = (∑ _ : X, (1:ℝ)) / Fintype.card X := by
      apply congrArg (fun z : ℝ => z / Fintype.card X)
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : P x <;> simp [hx]
    _ = 1 := by simp [hc]

private theorem all_ones_tribe_row {w m : ℕ} (x : TribeInput w m) :
    TribeRow x (fun _ _ => 1) := by
  refine ⟨fun _ _ => by norm_num, fun y hy => ?_⟩
  obtain ⟨i,j,hj⟩ : ∃ i j, x i j ≠ y i j := by
    by_contra! h
    exact hy (by rw [show x=y by funext i j; exact h i j])
  let u (t : Fin m) (k : Fin w) : ℝ := if x t k ≠ y t k then 1 else 0
  have hu (t : Fin m) (k : Fin w) : 0 ≤ u t k := by dsimp [u]; split <;> norm_num
  calc
    1 = u i j := by simp [u,hj]
    _ ≤ ∑ k, u i k := Finset.single_le_sum (fun k _ => hu i k) (Finset.mem_univ j)
    _ ≤ ∑ t, ∑ k, u t k := Finset.single_le_sum
      (fun t _ => Finset.sum_nonneg (fun k _ => hu t k)) (Finset.mem_univ i)

/-- Both proposed one-sided expressions exceed every influence times the factor
`2^w/(4w)`. The same row choice works for the function and for its complement. -/
theorem tribes_one_sided_ratio {w : ℕ} (hw : 0 < w) :
    let P : TribeInput w (2 ^ w) → Prop := HasTribe
    let Q := fun x => ¬P x
    ∃ a : TribeInput w (2 ^ w) → Fin (2 ^ w) → Fin w → ℝ,
      (∀ x, tribePredicateRow P x (a x) ∧ tribePredicateRow Q x (a x)) ∧
      (∀ x, P x → tribeRowCost (a x) = w) ∧
      ∀ i j, ((2 : ℝ)^w / (4*w)) * tribeFlipMass P i j ≤
          4 * tribeReciprocal P a * finiteMass Q ∧
        ((2 : ℝ)^w / (4*w)) * tribeFlipMass Q i j ≤
          4 * finiteMass Q * tribeReciprocal (fun x => ¬Q x) a := by
  classical
  dsimp only
  let P : TribeInput w (2^w) → Prop := HasTribe
  let Q := fun x => ¬P x
  have hrows (x : TribeInput w (2^w)) :
      ∃ a, TribeRow x a ∧ (P x → tribeRowCost a = w) := by
    by_cases hx : P x
    · obtain ⟨a,ha,hc⟩ := tribes_positive_certificate x hx
      exact ⟨a,ha,fun _ => hc⟩
    · exact ⟨_,all_ones_tribe_row x,fun h => (hx h).elim⟩
  choose a har hac using hrows
  obtain ⟨hflip,hcomp⟩ := tribe_complement_invariants P
  refine ⟨a, fun x => ⟨har x,(hcomp x (a x)).mpr (har x)⟩,hac, ?_⟩
  intro i j
  change _ * tribeFlipMass P i j ≤ 4 * tribeReciprocal P a * finiteMass Q ∧
    _ * tribeFlipMass Q i j ≤ 4 * finiteMass Q * tribeReciprocal (fun x => ¬Q x) a
  have hdouble : (fun x => ¬Q x) = P := by funext x; apply propext; exact not_not
  rw [hdouble, hflip, reciprocal_constant_fiber P a hac]
  have hp : finiteMass P = 1 - finiteMass Q := by
    have h := finiteMass_add_not P
    change finiteMass P + finiteMass Q = 1 at h
    linarith
  have hwr : (w:ℝ) ≠ 0 := by positivity
  have hpow : (2:ℝ)^w ≠ 0 := by positivity
  have bound : (2:ℝ)^w / (4*w) * tribeFlipMass P i j ≤
      4*(finiteMass P / w)*finiteMass Q := by
    calc
      _ ≤ (2:ℝ)^w/(4*w) * (2 / (2:ℝ)^w) :=
        mul_le_mul_of_nonneg_left (tribes_influence_upper i j) (by positivity)
      _ = 1 / (2*(w:ℝ)) := by field_simp [hwr,hpow]; ring
      _ ≤ _ := by rw [hp]; exact one_sided_tribes_lower hw
  exact ⟨bound, bound.trans_eq (by ring)⟩

/-- The factor comparing the one-sided expressions with the influences is unbounded. -/
theorem tribes_one_sided_factor_unbounded (N : ℕ) :
    ∃ w : ℕ, 0 < w ∧ (N : ℝ) < (2:ℝ)^w / (4*w) := by
  let k := 8*(N+1)
  have hkpos : 0 < k := by dsimp [k]; omega
  have hkn : (k:ℝ) = 8*((N:ℝ)+1) := by simp [k]
  have hpow : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast k.lt_two_pow_self.le
  have hs := mul_self_le_mul_self (Nat.cast_nonneg k) hpow
  refine ⟨k+k,by omega,?_⟩
  have hpos : 0 < 4*((k+k : ℕ):ℝ) := by positivity
  rw [lt_div_iff₀ hpos, pow_add, Nat.cast_add]
  have hg : 0 < (k:ℝ)*((k:ℝ)-8*N) := by rw [hkn]; nlinarith only [(Nat.cast_nonneg N : (0:ℝ) ≤ (N:ℝ))]
  nlinarith only [hs,hg]

end Qatlib.Papers.Influence26.Sharpness
