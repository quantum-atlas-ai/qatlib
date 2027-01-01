/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Orbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted growth on families of low-energy inputs
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {x p A B : Operator D} {q n m : ℕ}
variable {E : ℝ → Set D} {s u : ℝ} {g : Flow D}


/-- Uniform norm bound of degree n on a family of inputs E s.
The constant is independent of the scale and of the input. -/
def Bound (E : ℝ → Set D) (n : ℕ) (A : Operator D) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 ≤ s → ∀ v ∈ E s, ‖A v‖ ≤ C*s^n

/-- Enlarging the exponent weakens the estimate because the
scale is always at least one. -/
theorem Bound.relax (h : Bound E n A) (hle : n ≤ m) : Bound E m A := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun s hs v hv => (h s hs v hv).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hle) hC)⟩

/-- The zero operator has zero growth constant. -/
theorem Bound.zero (E : ℝ → Set D) (n : ℕ) : Bound E n 0 :=
  ⟨0,le_rfl,fun s _ v _ => by simp⟩

/-- The sum of two bounds at the same degree. -/
theorem Bound.add (ha : Bound E n A) (hb : Bound E n B) : Bound E n (A+B) := by
  obtain ⟨C,hC,ha⟩ := ha
  obtain ⟨K,hK,hb⟩ := hb
  refine ⟨C+K,by positivity,fun s hs v hv => ?_⟩
  rw [LinearMap.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha s hs v hv) (hb s hs v hv))

/-- Scaling by a fixed complex coefficient preserves growth
degree. -/
theorem Bound.scale (h : Bound E n A) (c : ℂ) : Bound E n (c • A) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨‖c‖*C,by positivity,fun s hs v hv => ?_⟩
  rw [LinearMap.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h s hs v hv) (norm_nonneg _)

/-- A class is controlled if every skew polynomial satisfies
its assigned growth bound on the class. -/
def ControlledClass (x p : Operator D) (q : ℕ) (E : ℝ → Set D) :=
  ∀ ⦃n : ℕ⦄ ⦃A : Operator D⦄, Weighted x p q n A → Skew A → Bound E n A

/-- Duration range in one segment at scale s. The commutator
weight increment is offset by one power of the duration. -/
def Short (q : ℕ) (s u : ℝ) := 0 ≤ u ∧ u*s^(q-2) ≤ 1

/-- Decreasing the positive duration preserves the small-step
condition. -/
theorem Short.down (h : Short q s u) (hs : 1 ≤ s) {t : ℝ} (ht : t ∈ Icc 0 u) :
    Short q s t :=
  ⟨ht.1,(mul_le_mul_of_nonneg_right ht.2 (pow_nonneg (zero_le_one.trans hs) _)).trans h.2⟩

/-- The inputs obtained by a single pulse with an arbitrary
duration in the indicated range. -/
def displaced (q : ℕ) (E : ℝ → Set D) (g : Flow D) (s : ℝ) :=
  {z | ∃ v ∈ E s, ∃ u : ℝ, Short q s u ∧ z = g.act u v}

/-- One term of an exact single-pulse expansion is uniformly
bounded at the original degree. -/
theorem Short.term (h : Short q s u) (hs : 1 ≤ s)
    {j : ℕ} {C : ℝ} (hC : 0 ≤ C) {v : D} (hv : ‖v‖ ≤ C*s^(n+j*(q-2))) :
    ‖Trajectory.weight u j • v‖ ≤ C*s^n := by
  have hs₀ := zero_le_one.trans hs
  have hu := h.1
  have hw : Trajectory.weight u j ≤ u^j := by
    unfold Trajectory.weight
    exact div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos j)
  rw [norm_smul,Real.norm_of_nonneg (Trajectory.weight_nn hu _)]
  refine (mul_le_mul hw hv (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = C*s^n * (u*s^(q-2))^j := by rw [pow_add,mul_pow,← pow_mul,Nat.mul_comm (q-2)]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h.2)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
