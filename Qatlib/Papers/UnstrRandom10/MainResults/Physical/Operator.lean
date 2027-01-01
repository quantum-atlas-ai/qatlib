/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Strings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The transverse field and a diagonal potential on the whole binary cube

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ}

/-- Each coordinate flip contributes one adjacency matrix. -/
def hops (n : ℕ) : Matrix (Bits n) (Bits n) ℝ :=
  Matrix.of fun x y => ∑ i, if turn i x = y then 1 else 0

/-- The sum of the single-site operators (I−X)/2 from equation (1). -/
def kinetic (n : ℕ) : Matrix (Bits n) (Bits n) ℝ :=
  (1/2:ℝ) • ((n:ℝ) • (1 : Matrix (Bits n) (Bits n) ℝ) - hops n)

/-- A general cost allows comparison after changing a single potential value. -/
def field (c : Bits n → ℝ) (s : ℝ) :=
  (1-s) • kinetic n + s • diagonal c

/-- The diagonal of equation (2) uses the inverse permutation on all words. -/
def cost (π : Equiv.Perm (Bits n)) (x : Bits n) : ℝ := weight (π.symm x)

/-- The Hamiltonian of equation (3) as a real symmetric matrix. -/
def model (π : Equiv.Perm (Bits n)) (s : ℝ) := field (cost π) s

/-- Symmetry holds separately for each coordinate. -/
theorem hops_comm (x y : Bits n) : hops n y x = hops n x y := by
  simp only [hops,of_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact if_congr turn_eq rfl rfl

/-- All off-diagonal coefficients in the flip adjacency are nonnegative. -/
theorem hops_nonneg (x y : Bits n) : 0 ≤ hops n x y := by
  simp only [hops,of_apply]
  apply Finset.sum_nonneg
  intro i _
  split <;> norm_num

/-- No coordinate flip fixes a string. -/
theorem hops_diagonal (x : Bits n) : hops n x x = 0 := by
  simp [hops,turn_ne]

/-- Full coordinate action of the sum of flips. -/
theorem hops_action (u : Bits n → ℝ) (x : Bits n) :
    (hops n *ᵥ u) x = ∑ i, u (turn i x) := by
  rw [mulVec_apply_eq_sum]
  simp only [hops,of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

/-- The actual matrix row, including its diagonal contribution. -/
theorem field_action (c u : Bits n → ℝ) (s : ℝ) (x : Bits n) :
    (field c s *ᵥ u) x =
      ((1-s)/2*n+s*c x)*u x - (1-s)/2*∑ i, u (turn i x) := by
  simp only [field,kinetic,add_mulVec,smul_mulVec,sub_mulVec,one_mulVec,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mulVec_diagonal,hops_action]
  ring

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
