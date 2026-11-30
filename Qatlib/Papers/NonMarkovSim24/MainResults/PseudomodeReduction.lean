/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NonMarkovSim24.MainResults.DQMEModel
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The pseudomode moment reduction

For one mode, Appendix A of arXiv:2401.17255v4 normal orders the powers of
the sum of two ladders before taking the environment trace. The creation
and annihilation symbols can therefore be expanded by their two ordered
exponents. The moment functional is allowed to take values in system
matrices. The identities are independent of any truncation of the ladders.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Nat

namespace Qatlib.Papers.NonMarkovSim24

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The normal-ordered power tested by the moment functional `M`. The two
branches append a creation or annihilation symbol, respectively. -/
def normalMoment (M : ℕ → ℕ → E) : ℕ → E
  | 0 => M 0 0
  | n + 1 => normalMoment (fun u v => M (u + 1) v) n +
      normalMoment (fun u v => M u (v + 1)) n

/-- The unnormalized diagonal moment, the finite binomial sum in (A7). -/
def diagonalMoment (M : ℕ → ℕ → E) (n : ℕ) : E :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) • M k (n - k)

/-- Pascal's rule combines the two shifted moment sums of (A10). -/
theorem diagonalMoment_succ (M : ℕ → ℕ → E) (n : ℕ) :
    diagonalMoment M (n + 1) = diagonalMoment (fun u v => M (u + 1) v) n +
      diagonalMoment (fun u v => M u (v + 1)) n := by
  unfold diagonalMoment
  have hshift : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) • M k (n - k + 1)) =
      (∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℂ) • M (k + 1) (n - k)) +
      M 0 (n + 1) := by
    conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_smul, add_zero,
      Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    congr 2
    omega
  rw [hshift]
  conv_lhs => rw [Finset.sum_range_succ']
  simp [Nat.add_sub_add_right, Nat.choose_succ_succ', Nat.cast_add, add_smul,
    Finset.sum_add_distrib, add_assoc]

/-- The ordered-word expansion is exactly the binomial transform of (A7). -/
theorem normalMoment_eq_diagonalMoment (M : ℕ → ℕ → E) (n : ℕ) :
    normalMoment M n = diagonalMoment M n := by
  induction n generalizing M with
  | zero => simp [normalMoment, diagonalMoment]
  | succ n ih => rw [normalMoment, ih, ih, diagonalMoment_succ]

/-- Weighting an ordered moment by its creation exponent gives the first
lowering contribution in (A12). -/
theorem diagonalMoment_lower_creation (M : ℕ → ℕ → E) (n : ℕ) :
    diagonalMoment (fun u v => (u : ℂ) • M (u - 1) v) n =
      (n : ℂ) • diagonalMoment M (n - 1) := by
  cases n with
  | zero => simp [diagonalMoment]
  | succ n =>
    unfold diagonalMoment
    rw [Finset.sum_range_succ', Finset.smul_sum]
    simp only [Nat.cast_succ, Nat.cast_zero, zero_smul, smul_zero, add_zero,
      Nat.add_sub_cancel, Nat.add_sub_add_right, smul_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm

/-- Weighting an ordered moment by its annihilation exponent gives the
second lowering contribution in (A12). -/
theorem diagonalMoment_lower_annihilation (M : ℕ → ℕ → E) (n : ℕ) :
    diagonalMoment (fun u v => (v : ℂ) • M u (v - 1)) n =
      (n : ℂ) • diagonalMoment M (n - 1) := by
  cases n with
  | zero => simp [diagonalMoment]
  | succ n =>
    unfold diagonalMoment
    rw [Finset.sum_range_succ, Finset.smul_sum]
    simp only [Nat.cast_succ, Nat.sub_self, Nat.cast_zero, zero_smul,
      smul_zero, add_zero, Nat.add_sub_cancel, smul_smul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [show n + 1 - k - 1 = n - k by omega]
    congr 1
    exact_mod_cast (Nat.choose_mul_succ_eq n k).symm.trans (Nat.mul_comm _ _)

/-- Appendix A's factor `1/√(n!)` is applied to each normal-ordered moment. -/
def compactMoment (M : ℕ → ℕ → E) (n : ℕ) : E :=
  ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) • diagonalMoment M n

/-- The factorial square root produces the ladder coefficient between
successive diagonals. -/
theorem factorialRoot_succ (n : ℕ) :
    (Real.sqrt ((n + 1).factorial : ℝ) : ℂ) =
      (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ↑(n + 1 : ℕ)),
    Complex.ofReal_mul]

/-- The compact image of the two raised moments is the upper ladder term. -/
theorem compactMoment_raise (M : ℕ → ℕ → E) (n : ℕ) :
    compactMoment (fun u v => M (u + 1) v + M u (v + 1)) n =
      (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) • compactMoment M (n + 1) := by
  have hroot : (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity)
  unfold compactMoment
  rw [show diagonalMoment (fun u v => M (u + 1) v + M u (v + 1)) n =
      diagonalMoment M (n + 1) by
    rw [diagonalMoment_succ]
    simp [diagonalMoment, smul_add, Finset.sum_add_distrib]]
  rw [factorialRoot_succ, smul_smul, mul_inv]
  congr 1
  field_simp

/-- At positive occupation, the factors in the compact normalization turn
the unnormalized weight `n` into the lower ladder coefficient `√n`. -/
theorem compactMoment_lower_scalar (M : ℕ → ℕ → E) (n : ℕ) :
    ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) • ((n : ℂ) • diagonalMoment M (n - 1)) =
      (Real.sqrt (n : ℝ) : ℂ) • compactMoment M (n - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel, compactMoment, factorialRoot_succ]
    simp only [smul_smul]
    congr 1
    have hroot : (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity)
    have hsq : (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) ^ 2 = ((n + 1 : ℕ) : ℂ) := by
      exact_mod_cast (Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ↑(n + 1 : ℕ)))
    rw [← hsq, mul_inv, pow_two]
    field_simp

/-- The compact transform commutes with linear maps on the system matrices. -/
theorem compactMoment_map {F : Type*} [AddCommGroup F] [Module ℂ F]
    (f : E →ₗ[ℂ] F) (M : ℕ → ℕ → E) (n : ℕ) :
    compactMoment (fun u v => f (M u v)) n = f (compactMoment M n) := by
  simp [compactMoment, diagonalMoment, map_sum]

/-- The compact transform is linear in its input moment family. -/
def compactMomentLinear (n : ℕ) : (ℕ → ℕ → E) →ₗ[ℂ] E where
  toFun M := compactMoment M n
  map_add' M N := by simp [compactMoment, diagonalMoment, smul_add, Finset.sum_add_distrib]
  map_smul' c M := by
    change compactMoment (fun u v => c • M u v) n = c • compactMoment M n
    unfold compactMoment diagonalMoment
    rw [smul_comm c ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹)]
    conv_rhs =>
      arg 2
      rw [Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    exact smul_comm (n.choose k : ℂ) c (M k (n - k))

private theorem compact_add (M N : ℕ → ℕ → E) (n : ℕ) :
    compactMoment (fun u v => M u v + N u v) n = compactMoment M n + compactMoment N n :=
  (compactMomentLinear n).map_add M N

private theorem compact_sub (M N : ℕ → ℕ → E) (n : ℕ) :
    compactMoment (fun u v => M u v - N u v) n = compactMoment M n - compactMoment N n :=
  (compactMomentLinear n).map_sub M N

private theorem compact_smul (c : ℂ) (M : ℕ → ℕ → E) (n : ℕ) :
    compactMoment (fun u v => c • M u v) n = c • compactMoment M n :=
  (compactMomentLinear n).map_smul c M

private theorem compact_degree (M : ℕ → ℕ → E) (n : ℕ) :
    compactMoment (fun u v => ((u + v : ℕ) : ℂ) • M u v) n = (n : ℂ) • compactMoment M n := by
  rw [← compact_smul]
  unfold compactMoment diagonalMoment
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  dsimp only
  rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

private theorem compact_lower_creation (M : ℕ → ℕ → E) (n : ℕ) :
    compactMoment (fun u v => (u : ℂ) • M (u - 1) v) n =
      (Real.sqrt (n : ℝ) : ℂ) • compactMoment M (n - 1) := by
  conv_lhs => unfold compactMoment
  rw [diagonalMoment_lower_creation, compactMoment_lower_scalar]

private theorem compact_lower_annihilation (M : ℕ → ℕ → E) (n : ℕ) :
    compactMoment (fun u v => (v : ℂ) • M u (v - 1)) n =
      (Real.sqrt (n : ℝ) : ℂ) • compactMoment M (n - 1) := by
  conv_lhs => unfold compactMoment
  rw [diagonalMoment_lower_annihilation, compactMoment_lower_scalar]

section Generator

open Qatlib.Papers.NonMarkovSim24.MainResults (Op)

/-- The linear action `X ↦ AX − XA` on a system matrix. -/
def systemCommutator {d : ℕ} (A : Op d) : Op d →ₗ[ℂ] Op d :=
  LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A

/-- Source equation (A6) for the two ordered exponents of one pseudomode. -/
def momentRHS {d : ℕ} (H Q : Op d) (γ ζ : ℂ) (M : ℕ → ℕ → Op d) (u v : ℕ) : Op d :=
  (-Complex.I) • systemCommutator H (M u v)
    - γ • (((u + v : ℕ) : ℂ) • M u v)
    - Complex.I • (ζ • systemCommutator Q (M (u + 1) v + M u (v + 1)))
    - Complex.I • (ζ • (LinearMap.mulLeft ℂ Q ((u : ℂ) • M (u - 1) v) -
      LinearMap.mulRight ℂ Q ((v : ℂ) • M u (v - 1))))

/-- The image of the pseudomode moment generator (A6) is the compact
single-mode DQME generator (A13). No restriction on the input moment array
or the occupation index is needed for this algebraic intertwining. -/
theorem compactMoment_momentRHS {d : ℕ} (H Q : Op d) (γ ζ : ℂ)
    (M : ℕ → ℕ → Op d) (n : ℕ) :
    compactMoment (momentRHS H Q γ ζ M) n =
      (-Complex.I) • (H * compactMoment M n - compactMoment M n * H)
      - ((n : ℂ) * γ) • compactMoment M n
      - Complex.I • (ζ • (Q *
        ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) • compactMoment M (n + 1) +
          (Real.sqrt (n : ℝ) : ℂ) • compactMoment M (n - 1)) -
        ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) • compactMoment M (n + 1) +
          (Real.sqrt (n : ℝ) : ℂ) • compactMoment M (n - 1)) * Q)) := by
  unfold momentRHS
  simp only [compact_sub, compact_smul, compactMoment_map, compact_degree, compactMoment_raise,
    compact_lower_creation, compact_lower_annihilation]
  simp only [systemCommutator, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    smul_smul, Matrix.mul_add, Matrix.add_mul, smul_sub, smul_add]
  rw [mul_comm γ (n : ℂ)]
  abel

/-- The compact one-pseudomode generator is the existing bosonic DQME-SQ
at zero anticommutator coefficient `ξ`, as required by Appendix A. -/
theorem compactMoment_eq_dqmeSqRHS {d : ℕ} (H Q : Op d) (γ ζ : ℂ)
    (M : ℕ → ℕ → Op d) (n : ℕ) :
    compactMoment (momentRHS H Q γ ζ M) n =
      Qatlib.Papers.NonMarkovSim24.MainResults.dqmeSqRHS H
        (fun _ : Unit => Q) (fun _ => γ) (fun _ => ζ) (fun _ => 0)
        (fun q => compactMoment M (q ())) (fun _ => n) := by
  rw [compactMoment_momentRHS]
  simp [Qatlib.Papers.NonMarkovSim24.MainResults.dqmeSqRHS,
    Qatlib.Papers.NonMarkovSim24.MainResults.heomCore,
    Qatlib.Papers.NonMarkovSim24.MainResults.bAnn,
    Qatlib.Papers.NonMarkovSim24.MainResults.bCreat,
    Qatlib.Papers.NonMarkovSim24.MainResults.sqrtNat, smul_eq_mul]

end Generator

/-- The vacuum coefficient is the moment with the identity environmental
observable. For physical moments this is the reduced system state. -/
theorem compactMoment_zero (M : ℕ → ℕ → E) : compactMoment M 0 = M 0 0 := by
  simp [compactMoment, diagonalMoment]

/-- Exact factorization through the reduced diagonal moments for any map
from normal-ordered environmental observables to system coefficients. -/
theorem compactMoment_eq_normalMoment (M : ℕ → ℕ → E) (n : ℕ) :
    compactMoment M n = ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) • normalMoment M n := by
  rw [normalMoment_eq_diagonalMoment, compactMoment]

section PhysicalMoment

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι]

/-- The environmental partial trace of the ordered ladder monomial times
the joint density matrix, written in its system and environment indices. -/
def pseudomodeMoment (creation annihilation : Matrix ι ι ℂ)
    (ρ : Matrix (ι × σ) (ι × σ) ℂ) (u v : ℕ) : Matrix σ σ ℂ :=
  fun x y => ∑ i, ∑ j, (creation ^ u * annihilation ^ v) i j * ρ (j, x) (i, y)

/-- The precise relation between the normal-ordered partial trace in (A2)
and the normalized binomial transform in (A7) for a single mode. -/
theorem pseudomode_A2_eq_A7 (creation annihilation : Matrix ι ι ℂ)
    (ρ : Matrix (ι × σ) (ι × σ) ℂ) (n : ℕ) :
    ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) •
        normalMoment (pseudomodeMoment creation annihilation ρ) n =
      compactMoment (pseudomodeMoment creation annihilation ρ) n :=
  (compactMoment_eq_normalMoment _ _).symm

/-- The compact vacuum coefficient is the ordinary environmental partial
trace of the original joint state. -/
theorem pseudomode_vacuum (creation annihilation : Matrix ι ι ℂ)
    (ρ : Matrix (ι × σ) (ι × σ) ℂ) (x y : σ) :
    compactMoment (pseudomodeMoment creation annihilation ρ) 0 x y =
      ∑ i, ρ (i, x) (i, y) := by
  rw [compactMoment_zero]
  simp [pseudomodeMoment, Matrix.one_apply]

end PhysicalMoment

end Qatlib.Papers.NonMarkovSim24
