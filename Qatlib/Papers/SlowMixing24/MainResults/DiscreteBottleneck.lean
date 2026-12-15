/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SlowMixing24.MainResults.SourceModel
public import Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion
public import Qatlib.Concepts.Operator.Norms.SchattenDiamond.DiamondNorm.FiniteDiamondNorm
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Discrete quantum bottlenecks

This module formalizes the discrete bottleneck argument in
[GamarnikKianiZlokapa2024], Lemma 3.3 and Proposition 3.4
([arXiv v2](https://arxiv.org/html/2411.04300v2)). It uses the matrix Hamming support condition,
finite Kraus completeness, and the trace distance on density operators.
The stationary density may be any fixed state of the sampler. The family
bound assumes uniform mass and decay estimates. Constructing those estimates
for Ising models and passing to continuous time require separate arguments.
-/

set_option autoImplicit false

noncomputable section

open Matrix Function
open scoped BigOperators ComplexOrder ENNReal Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.SlowMixing24.MainResults

namespace Qatlib.Papers.SlowMixing24.MainResults

/-- A matrix of Hamming range at most `r` has a zero block from the `A` support to the
`C` support when the two computational-basis projectors are separated by at least `r + 1`.
This is the computational-basis case of the block-vanishing step in Lemma 3.3. -/
theorem hamming_separation_annihilates_kraus_block {n r : ℕ}
    (A C : Projector n) (K : Op n) (hA : DiagonalInZ A) (hC : DiagonalInZ C)
    (hsep : CompDistAtLeast C A (r + 1))
    (hrange : ∀ z w, r < hammingDistZ z w → K z w = 0) : C.mat * K * A.mat = 0 := by
  classical
  have hdiag (P : Projector n) (hP : DiagonalInZ P) :
      P.mat = diagonal (fun z => P.mat z z) := by
    ext z w
    by_cases he : z = w
    · subst w
      simp
    · simp [hP z w he, diagonal_apply_ne _ he]
  ext z w
  rw [hdiag A hA, hdiag C hC, mul_diagonal, diagonal_mul]
  by_cases hz : C.mat z z = 0
  · simp [hz]
  by_cases hw : A.mat w w = 0
  · simp [hw]
  have hd := hsep z w (by simp [Projector.compSupport, hz])
    (by simp [Projector.compSupport, hw])
  simp [hrange z w (by omega : r < hammingDistZ z w)]

/-- The adjoint effect for reaching `C` is bounded by `I - A` when every Kraus operator
has zero `C`-from-`A` block. The inequality is tested against arbitrary positive semidefinite
inputs, as in Lemma 3.3. -/
theorem dual_below_complement_of_kraus_block_zero {n m : ℕ}
    (A C : Projector n) (T : Chan n) (K : Fin m → Op n)
    (hK : ∀ X, T X = ∑ j, K j * X * (K j)ᴴ)
    (hcomplete : ∑ j, (K j)ᴴ * K j = 1)
    (hblock : ∀ j, C.mat * K j * A.mat = 0) : DualBelow T C.mat (1 - A.mat) := by
  intro X hX
  let Q : Op n := 1 - A.mat
  have hQ : Qᴴ = Q := by simp [Q, A.hermitian.eq]
  have hQQ : Q * Q = Q := by
    simp [Q, Matrix.sub_mul, Matrix.mul_sub, A.idempotent]
  have hCQ (j : Fin m) : C.mat * K j * Q = C.mat * K j := by
    simp [Q, Matrix.mul_sub, hblock j]
  have hcycle (P V : Op n) : tr (P * V) = tr (V * P) := by
    unfold tr
    rw [Matrix.trace_mul_comm]
  have heq (j : Fin m) :
      tr (C.mat * (K j * X * (K j)ᴴ)) =
        tr (C.mat * (K j * (Q * X * Q) * (K j)ᴴ)) := by
    have htrace (Y : Op n) : tr (C.mat * Y) = tr (C.mat * Y * C.mat) := by
      rw [hcycle (C.mat * Y), ← Matrix.mul_assoc, C.idempotent]
    rw [htrace (K j * X * (K j)ᴴ), htrace (K j * (Q * X * Q) * (K j)ᴴ)]
    have hright : Q * (K j)ᴴ * C.mat = (K j)ᴴ * C.mat := by
      simpa only [Matrix.conjTranspose_mul, hQ, C.hermitian.eq, Matrix.mul_assoc] using
        congrArg Matrix.conjTranspose (hCQ j)
    congr 1
    calc
      C.mat * (K j * X * (K j)ᴴ) * C.mat =
          (C.mat * K j) * X * ((K j)ᴴ * C.mat) := by simp only [Matrix.mul_assoc]
      _ = (C.mat * K j * Q) * X * (Q * (K j)ᴴ * C.mat) := by rw [hCQ, hright]
      _ = C.mat * (K j * (Q * X * Q) * (K j)ᴴ) * C.mat := by simp only [Matrix.mul_assoc]
  have hCcompl : ((1 : Op n) - C.mat).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self ((1 : Op n) - C.mat)
    simpa [Matrix.sub_mul, Matrix.mul_sub, C.hermitian.eq, C.idempotent] using h
  have hle (j : Fin m) : tr (C.mat * (K j * X * (K j)ᴴ)) ≤
      tr (K j * (Q * X * Q) * (K j)ᴴ) := by
    rw [heq j]
    have hY : (Q * X * Q).PosSemidef := by
      simpa only [hQ] using hX.mul_mul_conjTranspose_same Q
    have h := Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion.trace_mul_nonneg hCcompl
      (hY.mul_mul_conjTranspose_same (K j))
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h
    exact sub_nonneg.mp h
  rw [hK, Matrix.mul_sum]
  simp only [tr, Matrix.trace_sum, Complex.re_sum]
  calc
    _ ≤ ∑ j, (Matrix.trace (K j * (Q * X * Q) * (K j)ᴴ)).re :=
      Finset.sum_le_sum fun j _ => hle j
    _ = (Matrix.trace (Q * X * Q)).re := by
      simp only [Matrix.trace_mul_cycle (K _) (Q * X * Q) ((K _)ᴴ)]
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hcomplete, Matrix.one_mul]
    _ = (Matrix.trace (Q * X)).re := by
      rw [Matrix.trace_mul_comm (Q * X) Q, ← Matrix.mul_assoc, hQQ]

/-- Sandwiching `A` between a Hermitian square root of the stationary density and dividing
by its positive stationary weight produces a density dominated by the stationary density
after multiplication by that weight. This is the initial state in Proposition 3.4. -/
theorem conditioned_density_and_domination {n : ℕ} (A : Projector n) (S : Op n)
    (hS : S.IsHermitian) (ha : 0 < A.weight (S * S)) :
    let a := A.weight (S * S)
    let σ := a⁻¹ • (S * A.mat * S)
    IsDensityOperator σ ∧ (S * S - a • σ).PosSemidef := by
  dsimp only
  let a := A.weight (S * S)
  change IsDensityOperator (a⁻¹ • (S * A.mat * S)) ∧
    (S * S - a • (a⁻¹ • (S * A.mat * S))).PosSemidef
  have hA : A.mat.PosSemidef := by
    simpa only [A.hermitian.eq, A.idempotent] using posSemidef_conjTranspose_mul_self A.mat
  have hAc : ((1 : Op n) - A.mat).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self ((1 : Op n) - A.mat)
    simpa [Matrix.sub_mul, Matrix.mul_sub, A.hermitian.eq, A.idempotent] using h
  have hY : (S * A.mat * S).PosSemidef := by
    simpa only [hS.eq] using hA.mul_mul_conjTranspose_same S
  refine ⟨⟨hY.smul (inv_nonneg.mpr ha.le), ?_⟩, ?_⟩
  · have htrace : Matrix.trace (S * A.mat * S) = (a : ℂ) := by
      have him := (Complex.le_def.mp hY.trace_nonneg).2
      have hre : (Matrix.trace (S * A.mat * S)).re = a := by
        unfold a Projector.weight tr
        rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
      apply Complex.ext
      · simpa using hre
      · simpa [eq_comm] using him
    rw [Matrix.trace_smul, htrace, Complex.real_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (ne_of_gt ha), Complex.ofReal_one]
  · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ha), one_smul]
    have h := hAc.mul_mul_conjTranspose_same S
    simpa [Matrix.sub_mul, Matrix.mul_sub, hS.eq] using h

/-- Orthogonal projectors have spectral norm at most one, by the C-star identity. -/
private theorem projector_norm_le_one {n : ℕ} (P : Projector n) : ‖P.mat‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := P.mat)
  change ‖P.matᴴ * P.mat‖ = ‖P.mat‖ * ‖P.mat‖ at h
  rw [P.hermitian.eq, P.idempotent] at h
  nlinarith [norm_nonneg P.mat]

/-- An orthogonal projector tests a matrix difference with bias at most its trace norm. -/
private theorem weight_sub_le_trace_norm {n : ℕ} (P : Projector n) (X Y : Op n) :
    P.weight X - P.weight Y ≤ Matrix.traceNorm (X - Y) := by
  unfold Projector.weight tr
  rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub]
  calc
    _ ≤ ‖Matrix.trace (P.mat * (X - Y))‖ := Complex.re_le_norm _
    _ ≤ Matrix.traceNorm (P.mat * (X - Y)) := Matrix.abs_trace_le_traceNorm _
    _ ≤ ‖P.mat‖ * Matrix.traceNorm (X - Y) := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ ≤ _ := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (projector_norm_le_one P) (Matrix.traceNorm_nonneg (X - Y))

/-- The reference-dimension-one test turns a diamond norm bound into an output trace norm
bound on density operators. -/
private theorem output_trace_norm_le {n : ℕ} (T U : Chan n) (ε : ℝ) (hε : 0 ≤ ε)
    (hdiamond : finiteDiamondNorm (T - U) ≤ ENNReal.ofReal ε)
    (X : Op n) (hX : IsDensityOperator X) : Matrix.traceNorm (T X - U X) ≤ ε := by
  let e : Fin (2 ^ n) × Fin 1 ≃ Fin (2 ^ n) := Equiv.prodUnique _ _
  let Y := Matrix.reindex e.symm e.symm X
  have hY : Matrix.traceNorm Y = 1 := by
    dsimp only [Y]
    rw [diamond_traceNorm_reindex e.symm]
    have h := congrArg Complex.re (hX.1.traceNorm_eq_trace)
    simpa [hX.2] using h
  have h := (finiteDiamondNorm_le_iff_uniform (2 ^ n) (2 ^ n) (T - U) ε hε).mp hdiamond 1 Y
  have heq : tensorLeft (T - U) Y = Matrix.reindex e.symm e.symm (T X - U X) := by
    ext i j
    simp [tensorLeft, Y, e, Equiv.prodUnique]
    rfl
  rwa [heq, diamond_traceNorm_reindex e.symm, hY, mul_one] at h

/-- The finite-time bottleneck estimate of Proposition 3.4. A positive trace-preserving
step with stationary state `ρ` spends at most `B.weight ρ / a` mass in `B` at any iterate
of an initial density satisfying `a • σ ≤ ρ`. An approximating step with the stated
effect bound contributes at most `ε` additional mass per step, using the finite diamond
norm. The conclusion lower-bounds the true trace distance, including its factor `1/2`. -/
theorem trace_distance_lower_bound_of_bottleneck {n : ℕ}
    (T U : Chan n) (B C : Projector n) (ρ σ : Op n) (a ε : ℝ)
    (ha : 0 < a) (hε : 0 ≤ ε) (hσ : IsDensityOperator σ)
    (hdom : (ρ - a • σ).PosSemidef)
    (hpos : ∀ X : Op n, X.PosSemidef → (T X).PosSemidef)
    (htp : ∀ X : Op n, Matrix.trace (T X) = Matrix.trace X)
    (hfixed : T ρ = ρ) (hdual : DualBelow U C.mat (B.mat + C.mat))
    (hdiamond : finiteDiamondNorm (T - U) ≤ ENNReal.ofReal ε) (k : ℕ) :
    (C.weight ρ - C.weight σ - (k : ℝ) * (B.weight ρ / a + ε)) / 2 ≤
      traceDistance (((T : Op n → Op n)^[k]) σ) ρ := by
  have hiter (j : ℕ) :
      IsDensityOperator (((T : Op n → Op n)^[j]) σ) ∧
        (ρ - a • (((T : Op n → Op n)^[j]) σ)).PosSemidef := by
    induction j with
    | zero => exact ⟨hσ, hdom⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨⟨hpos _ ih.1.1, (htp _).trans ih.1.2⟩, ?_⟩
      have hreal (b : ℝ) (Z : Op n) : T (b • Z) = b • T Z := by
        have h : ∀ W : Op n, (b : ℝ) • W = (b : ℂ) • W := by
          intro W
          ext i j
          simp
        rw [h Z, map_smul, ← h (T Z)]
      simpa only [map_sub, hreal, hfixed] using hpos _ ih.2
  have hB : B.mat.PosSemidef := by
    simpa only [B.hermitian.eq, B.idempotent] using posSemidef_conjTranspose_mul_self B.mat
  have hBbound (j : ℕ) : B.weight (((T : Op n → Op n)^[j]) σ) ≤ B.weight ρ / a := by
    have hn := Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion.trace_mul_nonneg
      hB (hiter j).2
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hn
    apply (le_div_iff₀ ha).2
    simpa only [Projector.weight, tr, mul_comm, sub_nonneg] using hn
  have hCbound (j : ℕ) : C.weight (((T : Op n → Op n)^[j]) σ) ≤
      C.weight σ + (j : ℝ) * (B.weight ρ / a + ε) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ]
      let X := ((T : Op n → Op n)^[j]) σ
      have herr := (weight_sub_le_trace_norm C (T X) (U X)).trans
        (output_trace_norm_le T U ε hε hdiamond X (hiter j).1)
      have hs := hdual X (hiter j).1.1
      simp only [Matrix.add_mul, tr, Matrix.trace_add, Complex.add_re] at hs
      change (C.weight (U X)) ≤ B.weight X + C.weight X at hs
      linarith [hBbound j]
  unfold traceDistance
  have h := weight_sub_le_trace_norm C ρ (((T : Op n → Op n)^[k]) σ)
  rw [show ρ - (((T : Op n → Op n)^[k]) σ) = -((((T : Op n → Op n)^[k]) σ) - ρ) by abel,
    Matrix.traceNorm_neg] at h
  linarith [hCbound k]

/-- A uniform exponentially small bottleneck rate gives an exponential interval of
nonmixing at one fixed positive trace-distance threshold. The prefactor, exponent, and
threshold are independent of system size. The family hypotheses are required only from
`N` onward, so eventual mass and decoupling bounds suffice. -/
theorem exponential_nonmixing_of_bottlenecks
    (qubits : ℕ → ℕ) (T U : (j : ℕ) → Chan (qubits j))
    (B C : (j : ℕ) → Projector (qubits j)) (ρ σ : (j : ℕ) → Op (qubits j))
    (a ε scale : ℕ → ℝ) (mass exponent : ℝ) (N : ℕ) (hmass : 0 < mass)
    (hexponent : 0 < exponent)
    (h : ∀ j ≥ N, 0 < a j ∧ 0 ≤ ε j ∧ IsDensityOperator (σ j) ∧
      (ρ j - a j • σ j).PosSemidef ∧
      (∀ X : Op (qubits j), X.PosSemidef → (T j X).PosSemidef) ∧
      (∀ X : Op (qubits j), Matrix.trace (T j X) = Matrix.trace X) ∧
      T j (ρ j) = ρ j ∧ DualBelow (U j) (C j).mat ((B j).mat + (C j).mat) ∧
      finiteDiamondNorm (T j - U j) ≤ ENNReal.ofReal (ε j) ∧
      mass ≤ (C j).weight (ρ j) ∧ (C j).weight (σ j) ≤ mass / 4 ∧
      (B j).weight (ρ j) / a j + ε j ≤ Real.exp (-(exponent * scale j))) :
    ∃ threshold prefactor rate : ℝ, 0 < threshold ∧ 0 < prefactor ∧ 0 < rate ∧
      ∀ j ≥ N, ∀ k : ℕ, (k : ℝ) < prefactor * Real.exp (rate * scale j) →
        threshold < traceDistance (((T j : Op (qubits j) → Op (qubits j))^[k]) (σ j)) (ρ j) := by
  refine ⟨mass / 4, mass / 4, exponent, by positivity, by positivity, hexponent, ?_⟩
  intro j hj k hk
  obtain ⟨ha, hε, hσ, hdom, hpos, htp, hfixed, hdual, hdiamond, hC, hσC, hrate⟩ := h j hj
  have hfinite := trace_distance_lower_bound_of_bottleneck (T j) (U j) (B j) (C j)
    (ρ j) (σ j) (a j) (ε j) ha hε hσ hdom hpos htp hfixed hdual hdiamond k
  have hbudget : (k : ℝ) * ((B j).weight (ρ j) / a j + ε j) < mass / 4 := calc
    _ ≤ (k : ℝ) * Real.exp (-(exponent * scale j)) :=
      mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg _)
    _ < (mass / 4 * Real.exp (exponent * scale j)) * Real.exp (-(exponent * scale j)) :=
      mul_lt_mul_of_pos_right hk (Real.exp_pos _)
    _ = mass / 4 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linarith

end Qatlib.Papers.SlowMixing24.MainResults
