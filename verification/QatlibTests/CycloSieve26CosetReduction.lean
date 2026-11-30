/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.CycloSieve26.MainResults.CosetReduction
import Mathlib.Tactic.NormNum

open Qatlib.Papers.CycloSieve26.MainResults
open Qatlib.Papers.CycloSieve26.MainResults

/-! Ordinary `module` consumer checks for the product-character and sieve-step
algebra: public visibility, definitional unfolding of `chiProd`, concrete
instances of the orthogonality and normalisation statements, and a concrete
`LambdaSystem` over `ℚ` on which the cocycle and the linearisation are
evaluated numerically. -/

/-- The product character unfolds to the coordinate product for an ordinary
module consumer. -/
example (y x : RLn 2 3 1) :
    chiProd 2 3 1 y x = ∏ i, chiCoord 3 1 (y i) (x i) := rfl

/-- A product character evaluated on a vector supported on one coordinate is
the one-coordinate character. -/
example (y : RLn 2 3 1) (v : RL 3 1) :
    chiProd 2 3 1 y (Pi.single 1 v) = chiCoord 3 1 (y 1) v :=
  chiProd_single 1 y v

/-- Nine labels give nine characters: the sum over `R₁²` at the origin is
`3^{1·2} = 9`. -/
example : (∑ y : RLn 2 3 1, chiProd 2 3 1 y 0) = ((9 : ℕ) : ℂ) := by
  rw [chiProd_orthogonality]
  simp

/-- The normalised character sum vanishes away from the origin. -/
example :
    ((3 ^ (1 * 2) : ℕ) : ℂ)⁻¹ * (∑ y : RLn 2 3 1, chiProd 2 3 1 y (fun _ _ => 1)) = 0 := by
  rw [chiProd_sum_normalize]
  have h : (fun _ _ => (1 : ZMod 3)) ≠ (0 : RLn 2 3 1) := by
    intro h0
    have h1 := congrFun (congrFun h0 0) 0
    simp at h1
  simp [h]

/-- The phase factorisation evaluated on a concrete label. -/
example (y : RLn 2 3 1) (x s : RLn 2 3 1) :
    chiProd 2 3 1 y (x + s) = chiProd 2 3 1 y x * chiProd 2 3 1 y s :=
  ccp_phase_factor _ x s

/-- A concrete `λ`-system over `ℚ` with `ζ = -1`, `π = -2` and
`λ_j = (1 − (−1)^j) / 2`, i.e. `λ_j = 1` for odd `j` and `0` for even `j`. -/
def tauSystem : LambdaSystem ℚ where
  ζ := -1
  π := -2
  lam j := if j % 2 = 1 then 1 else 0
  hlam j := by
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · simp [h, neg_one_pow_eq_pow_mod_two]
    · simp [h, neg_one_pow_eq_pow_mod_two]
      ring

/-- `λ_0 = 0` on the concrete system. -/
example : tauSystem.lam 0 = 0 := lambda_zero tauSystem (by decide)

/-- The cocycle `λ_{a+b} = λ_a + ζ^a λ_b` on the concrete system at `a = 3`,
`b = 4`: `λ_7 = 1` and `λ_3 + (−1)^3 λ_4 = 1 + 0`. -/
example : tauSystem.lam 7 = tauSystem.lam 3 + tauSystem.ζ ^ 3 * tauSystem.lam 4 :=
  lambda_cocycle tauSystem (by decide) 3 4

/-- The sieving linearisation on the concrete system: for weights `1, 2, 3`,
exponents `xᵢ = i` and `j = 5` both sides equal `4`. -/
example :
    (∑ i ∈ Finset.range 3, (i + 1 : ℚ) * tauSystem.lam (i + 5)) =
      (∑ i ∈ Finset.range 3, (i + 1 : ℚ) * tauSystem.lam i) +
        ((∑ i ∈ Finset.range 3, (i + 1 : ℚ) * tauSystem.ζ ^ i) * tauSystem.lam 5) :=
  sieve_sum_identity tauSystem (by decide) (Finset.range 3) (fun i => (i + 1 : ℚ)) id 5

/-- Both sides of the previous identity evaluate to `4`. -/
example :
    (∑ i ∈ Finset.range 3, (i + 1 : ℚ) * tauSystem.lam (i + 5)) = 4 ∧
      (∑ i ∈ Finset.range 3, (i + 1 : ℚ) * tauSystem.lam i) +
          ((∑ i ∈ Finset.range 3, (i + 1 : ℚ) * tauSystem.ζ ^ i) * tauSystem.lam 5) = 4 := by
  constructor
  · norm_num [tauSystem, Finset.sum_range_succ]
  · norm_num [tauSystem, Finset.sum_range_succ]
