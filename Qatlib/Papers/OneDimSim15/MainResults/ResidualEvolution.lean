/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OneDimSim15.MainResults.Model.SourceModel
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Qatlib.Concepts.Dynamics.Evolution.TimeEvolution.DysonPropagator.ContractiveDuhamel
import Qatlib.Foundations.Operator.Norms.OperatorErrors.OperatorError
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Tactic.Module

/-!
# Evolution from finite-dimensional spectral residuals

The Euclidean error bound in [Somma2015], Eq. (42), follows from Duhamel's formula
with a scalar reference Hamiltonian. It controls the half-period transfer and
ordered pulse sequence of Theorems 5 and 6. The signed spectral residuals are
supplied as inputs, and the pulse sequence uses exact matrix evolutions.
[Source](https://arxiv.org/abs/1503.06319v2).
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.OneDimSim15.MainResults

open Matrix NormedSpace WithLp
open Qatlib.Concepts.TimeEvolution.DysonPropagator.ContractiveDuhamel
  (evolution evolution_sub_eq_integral)
open scoped Matrix.Norms.L2Operator Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The action of a finite matrix on the Euclidean space in its standard basis. -/
abbrev matrixAction (M : Matrix ι ι ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) M

/-- The finite-dimensional propagator of a Hamiltonian at real time `t`. -/
def propagate (H : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  exp ((-Complex.I * (t : ℂ)) • H)

/-- A real-time propagator of a Hermitian Hamiltonian has spectral norm at most one. -/
private theorem norm_propagate_le_one (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (t : ℝ) :
    ‖propagate H t‖ ≤ 1 := by
  have hc : star (-Complex.I * (t : ℂ)) = -(-Complex.I * (t : ℂ)) := by
    simp [mul_comm]
  have hs : (-Complex.I * (t : ℂ)) • H ∈ skewAdjoint (Matrix ι ι ℂ) :=
    (show IsSelfAdjoint H from hH).smul_mem_skewAdjoint hc
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  have hu : propagate H t ∈ unitary (Matrix ι ι ℂ) :=
    exp_mem_unitary_of_mem_skewAdjoint hs
  exact Qatlib.Foundations.OperatorErrors.OperatorError.l2_norm_unitary_le_one hu

/-- The phase error on a single vector is bounded by elapsed time times its
Euclidean eigenvector residual, with coefficient one in every dimension.
This gives the residual-to-phase step in [Somma2015], Eq. (42). -/
theorem norm_propagate_sub_phase_le (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (E t : ℝ) (v : EuclideanSpace ℂ ι) :
    ‖matrixAction (propagate H t) v - Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) • v‖ ≤
      |t| * ‖matrixAction H v - (E : ℂ) • v‖ := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  let C := (E : ℂ) • (1 : Matrix ι ι ℂ)
  let A := Complex.I • H
  let B := Complex.I • C
  let L : Matrix ι ι ℂ →L[ℂ] EuclideanSpace ℂ ι :=
    ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) v).toLinearMap.comp
      (toEuclideanCLM (𝕜 := ℂ) (n := ι)).toAlgEquiv.toLinearEquiv.toLinearMap).toContinuousLinearMap
  have hL (M : Matrix ι ι ℂ) : L M = matrixAction M v := rfl
  have hA (s : ℝ) : evolution A s = propagate H s := by
    simp [evolution, propagate, A, smul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), mul_comm]
  have hB (s : ℝ) :
      evolution B s =
        Complex.exp (-Complex.I * (s : ℂ) * (E : ℂ)) • (1 : Matrix ι ι ℂ) := by
    simp only [evolution, B, C, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    rw [show (RCLike.ofReal (K := ℂ) (-s)) * (Complex.I * (E : ℂ)) =
      -Complex.I * (s : ℂ) * (E : ℂ) by
        change Complex.ofReal (-s) * _ = _
        push_cast
        ring]
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.map_exp
      (algebraMap ℂ (Matrix ι ι ℂ)) (by fun_prop),
      ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one]
  have hnorm (s : ℝ) : ‖Complex.exp (-Complex.I * (s : ℂ) * (E : ℂ))‖ = 1 := by
    rw [show -Complex.I * (s : ℂ) * (E : ℂ) = ((-s * E : ℝ) : ℂ) * Complex.I by
      push_cast
      ring]
    exact Complex.norm_exp_ofReal_mul_I _
  let f : ℝ → Matrix ι ι ℂ := fun s => evolution A s * (B - A) * evolution B (t - s)
  have hf : Continuous f := by
    unfold f evolution
    fun_prop
  have hd := congrArg L (evolution_sub_eq_integral A B t)
  change L (_ - _) = L (∫ s in 0..t, f s) at hd
  rw [← L.intervalIntegral_comp_comm (hf.intervalIntegrable 0 t), map_sub, hL, hL, hA, hB] at hd
  simp only [matrixAction, map_smul, _root_.smul_apply, map_one, one_apply_eq_self] at hd
  rw [hd]
  suffices ‖∫ s in 0..t, L (f s)‖ ≤
      ‖matrixAction H v - (E : ℂ) • v‖ * |t - 0| by
    simpa only [sub_zero, mul_comm] using this
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s _
  simp only [f, hL, hA, hB, matrixAction, map_mul, mul_apply_eq_comp,
    map_smul, _root_.smul_apply, map_one, one_apply_eq_self,
    norm_smul, hnorm, one_mul]
  calc
    _ ≤ ‖matrixAction (propagate H s)‖ * ‖matrixAction (B - A) v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖matrixAction (B - A) v‖ := by
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      exact mul_le_mul_of_nonneg_right (norm_propagate_le_one H hH s) (norm_nonneg _)
    _ = ‖matrixAction H v - (E : ℂ) • v‖ := by
      have h : B - A = -Complex.I • (H - C) := by
        simp only [A, B, smul_sub, neg_smul]
        abel
      rw [one_mul, h]
      simp only [matrixAction, map_smul, _root_.smul_apply, norm_smul,
        norm_neg, Complex.norm_I, one_mul, map_sub, _root_.sub_apply, C, map_one, one_apply_eq_self]

open Qatlib.Papers.OneDimSim15.MainResults

/-- The position and momentum contributions to the discrete Jaynes–Cummings Hamiltonian
are Hermitian. The Fourier-conjugated position term is Hermitian by construction. -/
private theorem jcHam_isHermitian (N : ℕ) : (jcHam N).IsHermitian := by
  have hx : (posOp N).IsHermitian := by
    exact Matrix.isHermitian_diagonal_iff.mpr (fun i => Complex.conj_ofReal (gridCoord N i))
  have hp : (momOp N).IsHermitian := by
    simp [Matrix.IsHermitian, momOp, hx.eq, mul_assoc]
  have hsx : sigmaX.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sigmaX]
  have hsy : sigmaY.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sigmaY]
  have hkr {A : Matrix (Fin N) (Fin N) ℂ} {S : Matrix (Fin 2) (Fin 2) ℂ}
      (hA : A.IsHermitian) (hS : S.IsHermitian) :
      (Matrix.kroneckerMap (· * ·) A S).IsHermitian := by
    change (A ⊗ₖ S)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, hA.eq, hS.eq]
  exact ((hkr hx hsx).sub (hkr hp hsy)).smul (by
    simp [IsSelfAdjoint])

/-- At the time `π / (2√(n+1))`, the paper's discrete Jaynes–Cummings
propagator transfers the oscillator to the next level with qubit tag one and
phase `-i`. The error is at most `π` times the common Euclidean bound on the
two signed spectral residuals from [Somma2015], Eq. (40). -/
theorem norm_jc_transfer_le (N n : ℕ) (φ χ : Fin N → ℂ) (δ : ℝ)
    (hplus : ‖matrixAction (jcHam N) (toLp 2 (gammaVec φ χ 1)) -
      (Real.sqrt ((n : ℝ) + 1) : ℂ) • toLp 2 (gammaVec φ χ 1)‖ ≤ δ)
    (hminus : ‖matrixAction (jcHam N) (toLp 2 (gammaVec φ χ (-1))) +
      (Real.sqrt ((n : ℝ) + 1) : ℂ) • toLp 2 (gammaVec φ χ (-1))‖ ≤ δ) :
    ‖matrixAction (jcEvolve N (Real.pi / (2 * Real.sqrt ((n : ℝ) + 1))))
        (toLp 2 (tensorVec φ qubit0)) + Complex.I • toLp 2 (tensorVec χ qubit1)‖ ≤
      Real.pi * δ := by
  let r := Real.sqrt ((n : ℝ) + 1)
  let t := Real.pi / (2 * r)
  have hr : 1 ≤ r := by
    dsimp [r]
    exact Real.le_sqrt_of_sq_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hr0 : 0 < r := by linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htr : t * r = Real.pi / 2 := by
    dsimp [t]
    field_simp
  let U := matrixAction (jcEvolve N t)
  let a := toLp 2 (tensorVec φ qubit0)
  let b := toLp 2 (tensorVec χ qubit1)
  let p := toLp 2 (gammaVec φ χ 1)
  let m := toLp 2 (gammaVec φ χ (-1))
  have hangle : (t : ℂ) * (r : ℂ) = (Real.pi : ℂ) / 2 := by exact_mod_cast htr
  have hp : ‖U p + Complex.I • p‖ ≤ t * δ := by
    have he : Complex.exp (-Complex.I * (t : ℂ) * (r : ℂ)) = -Complex.I := by
      rw [show -Complex.I * (t : ℂ) * (r : ℂ) = -(((t : ℂ) * (r : ℂ)) * Complex.I) by ring,
        hangle, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
      simp
    have h := norm_propagate_sub_phase_le (jcHam N) (jcHam_isHermitian N) r t p
    rw [he, neg_smul, sub_neg_eq_add, abs_of_nonneg ht] at h
    exact h.trans (mul_le_mul_of_nonneg_left hplus ht)
  have hm : ‖U m - Complex.I • m‖ ≤ t * δ := by
    have he : Complex.exp (-Complex.I * (t : ℂ) * ((-r : ℝ) : ℂ)) = Complex.I := by
      rw [Complex.ofReal_neg,
        show -Complex.I * (t : ℂ) * -(r : ℂ) = ((t : ℂ) * (r : ℂ)) * Complex.I by ring,
        hangle, Complex.exp_pi_div_two_mul_I]
    have h := norm_propagate_sub_phase_le (jcHam N) (jcHam_isHermitian N) (-r) t m
    rw [he, abs_of_nonneg ht, Complex.ofReal_neg, neg_smul, sub_neg_eq_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left hminus ht)
  let k : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  have hpm : p = k • (a + b) ∧ m = k • (a - b) := by
    simp [p, m, k, a, b, gammaVec, sub_eq_add_neg]
  have hk : k + k = (Real.sqrt 2 : ℂ) := by
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    rw [← two_mul]
    exact (mul_inv_eq_iff_eq_mul₀ hn).2 (by simpa [pow_two] using hsq.symm)
  have hab : (U p + Complex.I • p) + (U m - Complex.I • m) =
      (Real.sqrt 2 : ℂ) • (U a + Complex.I • b) := by
    rw [hpm.1, hpm.2]
    simp only [map_smul, map_add, map_sub]
    rw [← hk]
    module
  have hs : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by simp
  have hd := (norm_add_le (U p + Complex.I • p) (U m - Complex.I • m)).trans
    (add_le_add hp hm)
  rw [hab, norm_smul, hs] at hd
  have hn : 0 ≤ δ := (norm_nonneg _).trans hplus
  have ht' : 2 * t ≤ Real.pi := by
    have := mul_le_mul_of_nonneg_left hr ht
    linarith
  have hs' : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  exact (le_mul_of_one_le_left (norm_nonneg _) hs').trans
    (hd.trans (by nlinarith [mul_le_mul_of_nonneg_right ht' hn]))

/-- A Jaynes–Cummings ladder acts at the paper's level-dependent times, flips
the ancillary qubit after each pulse, and compensates the known phase `-i`.
The initial vector carries qubit tag zero. -/
def jcLadder (N : ℕ) (v : EuclideanSpace ℂ (Fin N × Fin 2)) :
    ℕ → EuclideanSpace ℂ (Fin N × Fin 2)
  | 0 => v
  | n + 1 =>
    let flip := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.prodCongr (Equiv.refl (Fin N)) (Equiv.swap (0 : Fin 2) 1))
    Complex.I • flip
      (matrixAction (jcEvolve N (Real.pi / (2 * Real.sqrt ((n : ℝ) + 1))))
        (jcLadder N v n))

/-- The phase-corrected sequence of exact Jaynes–Cummings pulses realizes the
state-preparation step in [Somma2015], Eq. (44), with accumulated error at most
`π` times the sum of the certified residual bounds. Each link uses two signed
residuals. This estimate concerns exact evolutions before compilation. -/
theorem norm_jc_ladder_sub_target_le (N k : ℕ) (φ : ℕ → Fin N → ℂ) (δ : ℕ → ℝ)
    (hplus : ∀ n < k, ‖matrixAction (jcHam N) (toLp 2 (gammaVec (φ n) (φ (n + 1)) 1)) -
      (Real.sqrt ((n : ℝ) + 1) : ℂ) • toLp 2 (gammaVec (φ n) (φ (n + 1)) 1)‖ ≤ δ n)
    (hminus : ∀ n < k, ‖matrixAction (jcHam N) (toLp 2 (gammaVec (φ n) (φ (n + 1)) (-1))) +
      (Real.sqrt ((n : ℝ) + 1) : ℂ) • toLp 2 (gammaVec (φ n) (φ (n + 1)) (-1))‖ ≤ δ n) :
    ‖jcLadder N (toLp 2 (tensorVec (φ 0) qubit0)) k -
      toLp 2 (tensorVec (φ k) qubit0)‖ ≤ Real.pi * ∑ n ∈ Finset.range k, δ n := by
  let a (n : ℕ) := toLp 2 (tensorVec (φ n) qubit0)
  let b (n : ℕ) := toLp 2 (tensorVec (φ n) qubit1)
  let flip := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.prodCongr (Equiv.refl (Fin N)) (Equiv.swap (0 : Fin 2) 1))
  have hflip (n : ℕ) : flip (b n) = a n := by
    ext ⟨i, j⟩
    fin_cases j <;> simp [flip, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft', a, b, tensorVec, qubit0, qubit1]
  change ‖jcLadder N (a 0) k - a k‖ ≤ _
  induction k with
  | zero => simp [jcLadder]
  | succ k ih =>
    let t := Real.pi / (2 * Real.sqrt ((k : ℝ) + 1))
    let U := matrixAction (jcEvolve N t)
    let x := jcLadder N (a 0) k
    have hstep : ‖U (a k) + Complex.I • b (k + 1)‖ ≤ Real.pi * δ k :=
      norm_jc_transfer_le N k (φ k) (φ (k + 1)) (δ k) (hplus k (by omega)) (hminus k (by omega))
    have hU : ‖U‖ ≤ 1 := by
      rw [show ‖U‖ = ‖jcEvolve N t‖ from Matrix.l2_opNorm_toEuclideanCLM _]
      exact norm_propagate_le_one _ (jcHam_isHermitian N) t
    have heq : Complex.I • flip (U x) - a (k + 1) =
        Complex.I • flip (U (x - a k) + (U (a k) + Complex.I • b (k + 1))) := by
      simp only [map_add, map_sub, map_smul, hflip, smul_add, smul_sub, smul_smul,
        Complex.I_mul_I, neg_smul, one_smul]
      abel
    change ‖Complex.I • flip (U x) - a (k + 1)‖ ≤ _
    rw [heq, norm_smul, Complex.norm_I, one_mul, flip.norm_map, Finset.sum_range_succ, mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ hstep)
    exact (U.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hU (norm_nonneg _)).trans
      (by simpa [x] using ih (fun n hn => hplus n (by omega)) (fun n hn => hminus n (by omega))))

/-- Uniform logarithmic grid selection for the transfer in [Somma2015],
Theorem 5. A family with certified signed residuals bounded by `C exp(-β N)`
below the cutoff `c N` admits a single grid dimension for all levels up to
`k`. The residual constants and the family are fixed before the cutoff and
tolerance are chosen. -/
theorem exists_jc_transfer_grid (N₀ : ℕ) (c β C : ℝ) (hc : 0 < c) (hβ : 0 < β)
    (hC : 0 ≤ C) (φ : (N : ℕ) → ℕ → Fin N → ℂ)
    (hplus : ∀ N (n : ℕ), N₀ ≤ N → (n : ℝ) ≤ c * N →
      ‖matrixAction (jcHam N) (toLp 2 (gammaVec (φ N n) (φ N (n + 1)) 1)) -
        (Real.sqrt ((n : ℝ) + 1) : ℂ) • toLp 2 (gammaVec (φ N n) (φ N (n + 1)) 1)‖ ≤
          C * Real.exp (-β * N))
    (hminus : ∀ N (n : ℕ), N₀ ≤ N → (n : ℝ) ≤ c * N →
      ‖matrixAction (jcHam N) (toLp 2 (gammaVec (φ N n) (φ N (n + 1)) (-1))) +
        (Real.sqrt ((n : ℝ) + 1) : ℂ) • toLp 2 (gammaVec (φ N n) (φ N (n + 1)) (-1))‖ ≤
          C * Real.exp (-β * N))
    (k : ℕ) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ N : ℕ, N = N₀ + ⌈(k : ℝ) / c⌉₊ + ⌈Real.log (1 / ε) / β⌉₊ ∧
      N₀ ≤ N ∧ (k : ℝ) ≤ c * N ∧
      (N : ℝ) ≤ N₀ + 2 + (k : ℝ) / c + Real.log (1 / ε) / β ∧
      ∀ n ≤ k,
        ‖matrixAction (jcEvolve N (Real.pi / (2 * Real.sqrt ((n : ℝ) + 1))))
          (toLp 2 (tensorVec (φ N n) qubit0)) + Complex.I •
            toLp 2 (tensorVec (φ N (n + 1)) qubit1)‖ ≤ Real.pi * C * ε := by
  let x := (k : ℝ) / c
  let y := Real.log (1 / ε) / β
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by
    dsimp [y]
    exact div_nonneg (Real.log_nonneg ((le_div_iff₀ hε).mpr (by simpa))) hβ.le
  let N := N₀ + ⌈x⌉₊ + ⌈y⌉₊
  have hN₀ : N₀ ≤ N := by dsimp [N]; omega
  have hxN : x ≤ N := (Nat.le_ceil x).trans (by
    exact_mod_cast (show ⌈x⌉₊ ≤ N by dsimp [N]; omega))
  have hyN : y ≤ N := (Nat.le_ceil y).trans (by
    exact_mod_cast (show ⌈y⌉₊ ≤ N by dsimp [N]; omega))
  have hkN : (k : ℝ) ≤ c * N := by
    simpa [mul_comm] using (div_le_iff₀ hc).mp hxN
  have hlog : Real.log (1 / ε) ≤ β * N := by
    simpa [mul_comm] using (div_le_iff₀ hβ).mp hyN
  have he : Real.exp (-β * N) ≤ ε := by
    rw [← Real.exp_log hε]
    apply Real.exp_le_exp.mpr
    rw [one_div, Real.log_inv] at hlog
    linarith
  refine ⟨N, rfl, hN₀, hkN, ?_, ?_⟩
  · have hxceil := Nat.ceil_lt_add_one hx
    have hyceil := Nat.ceil_lt_add_one hy
    change (N : ℝ) ≤ N₀ + 2 + x + y
    dsimp [N]
    push_cast
    linarith
  · intro n hn
    have hnN : (n : ℝ) ≤ c * N := (by exact_mod_cast hn : (n : ℝ) ≤ k).trans hkN
    exact (norm_jc_transfer_le N n _ _ _ (hplus N n hN₀ hnN) (hminus N n hN₀ hnN)).trans
      (by rw [← mul_assoc]; gcongr)

end Qatlib.Papers.OneDimSim15.MainResults
