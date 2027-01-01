/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Moments.Branch
public import Qatlib.Papers.QAOABddOcc14.MainResults.Readout.Bit
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Parity characters and multiplicities of repeated supports in a Boolean polynomial
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Moments

open scoped BigOperators

variable {n l : ℕ} {ι : Type}

/-- A parity character on the exterior signs. -/
def chi (s : Finset (Fin n)) (x : Basis n) : ℝ :=
  ∏ i ∈ s, (bitSign x i : ℝ)

/-- Flipping one sign is a permutation of the uniform cube. -/
def toggle (i : Fin n) : Equiv.Perm (Basis n) where
  toFun := Readout.flip {i}
  invFun := Readout.flip {i}
  left_inv := Readout.flip_flip _
  right_inv := Readout.flip_flip _

/-- The designated sign changes under the involution. -/
theorem toggle_sign (i : Fin n) (x : Basis n) :
    (bitSign (toggle i x) i : ℝ) = -(bitSign x i : ℝ) := by
  cases e : x i <;> simp [bitSign,toggle,Readout.flip,e]

/-- Each coordinate is a real sign. -/
theorem sign_sq (i : Fin n) (x : Basis n) : (bitSign x i : ℝ)^2 = 1 := by
  cases e : x i <;> simp [bitSign,e]

/-- The parity on a support has absolute value one. -/
theorem chi_sq (s : Finset (Fin n)) (x : Basis n) : chi s x ^ 2 = 1 := by
  rw [chi,← Finset.prod_pow]
  simp [sign_sq]

/-- The character is independent of signs outside its support. -/
theorem chi_agree {x y : Basis n} (s : Finset (Fin n)) (h : ∀ i ∈ s, x i = y i) :
    chi s x = chi s y := by
  exact Finset.prod_congr rfl fun i hi => by simp [bitSign,h i hi]

/-- Toggling a coordinate outside the support has no effect. -/
theorem chi_toggle {i : Fin n} {s : Finset (Fin n)} (h : i ∉ s) (x : Basis n) :
    chi s (toggle i x) = chi s x := by
  refine chi_agree s fun j hj => ?_
  simp [toggle,Readout.flip,show j ≠ i from fun e => h (e ▸ hj)]

/-- Factor the parity into one selected sign and the residual support. -/
theorem chi_extract {i : Fin n} {s : Finset (Fin n)} (h : i ∈ s) (x : Basis n) :
    chi s x = (bitSign x i : ℝ) * chi (s.erase i) x :=
  (Finset.mul_prod_erase s _ h).symm

/-- Finite parity polynomial, allowing distinct summands on the same
support. -/
def form (S : Finset ι) (u : ι → Finset (Fin n)) (a : ι → ℝ) (x : Basis n) :=
  ∑ j ∈ S, a j * chi (u j) x

/-- A cap on multiplicity for the support of each summand. -/
def capped (S : Finset ι) (u : ι → Finset (Fin n)) (w : ι → ℕ) :=
  ∀ j ∈ S, (S.filter (fun k => u k = u j)).card ≤ w j

/-- Weighted square budget at moment order 2l. -/
def energy (l : ℕ) (S : Finset ι) (u : ι → Finset (Fin n)) (a : ι → ℝ) (w : ι → ℕ) :=
  ∑ j ∈ S, (w j : ℝ) * (a j)^2 * (weight l)^(u j).card

/-- The square budget is always nonnegative. -/
theorem energy_nonneg (S : Finset ι) (u : ι → Finset (Fin n)) (a : ι → ℝ) (w : ι → ℕ) :
    0 ≤ energy l S u a w := by
  have h : 0 ≤ weight l := Nat.cast_nonneg _
  exact Finset.sum_nonneg fun _ _ => by positivity

end Qatlib.Papers.QAOABddOcc14.MainResults.Moments
