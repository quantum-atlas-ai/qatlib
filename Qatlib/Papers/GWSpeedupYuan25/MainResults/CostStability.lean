/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GWSpeedupYuan25.MainResults.Definitions
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

/-!
# Stability of GW and QUBO under spectral-norm perturbations

[YuanEtAl2025GWSpeedup], Appendix B, Equation (75).
[arXiv:2510.08292v1](https://arxiv.org/abs/2510.08292v1)

For any perturbation of the cost matrix, the absolute errors in both unnormalized optima
are at most the register dimension times the Euclidean operator norm of the perturbation.
The argument uses the trace norm of each positive semidefinite matrix with unit diagonal,
including the rank-one matrices associated with sign vectors. It applies to any pair of costs
and supplies the deterministic objective-error step of Pauli sparsification.
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.GWSpeedupYuan25.MainResults

open Matrix Qatlib.Papers.GWSpeedupYuan25.MainResults
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

/-- A positive semidefinite matrix with unit diagonal has trace norm equal to the dimension,
so its trace pairing with a cost perturbation is bounded by this dimension times the spectral norm. -/
private theorem abs_payoff_le {n : ℕ} (E Y : Matrix (Reg n) (Reg n) ℂ)
    (hY : Y.PosSemidef) (hdiag : ∀ i, Y i i = 1) :
    |((E * Y).trace).re| ≤ (2 : ℝ) ^ n * ‖E‖ := by
  have htrace : Y.trace = Complex.ofReal ((2 : ℝ) ^ n) := by
    rw [Complex.ofReal_pow, Complex.ofReal_ofNat]
    simp [Matrix.trace, Matrix.diag, hdiag, Reg]
  have hnorm : Y.traceNorm = (2 : ℝ) ^ n := by
    have h := congrArg Complex.re hY.traceNorm_eq_trace
    rw [htrace, Complex.ofReal_re] at h
    simpa using h
  calc
    _ ≤ ‖(E * Y).trace‖ := Complex.abs_re_le_norm _
    _ ≤ (E * Y).traceNorm := Matrix.abs_trace_le_traceNorm _
    _ ≤ ‖E‖ * Y.traceNorm := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ = _ := by rw [hnorm, mul_comm]

/-- Over a fixed nonempty feasible set, a uniform additive error bounds the error between
the two suprema when both ranges are bounded above. -/
private theorem abs_sSup_range_sub_le {ι : Type*} [Nonempty ι] {f g : ι → ℝ} {δ : ℝ}
    (hf : BddAbove (Set.range f)) (hg : BddAbove (Set.range g))
    (h : ∀ i, |f i - g i| ≤ δ) : |sSup (Set.range f) - sSup (Set.range g)| ≤ δ := by
  rw [abs_sub_le_iff]
  constructor <;> apply sub_le_iff_le_add.mpr <;> apply csSup_le (Set.range_nonempty _)
  · rintro _ ⟨i, rfl⟩
    have hi := (abs_sub_le_iff.mp (h i)).1
    have hs := le_csSup hg (Set.mem_range_self i)
    linarith
  · rintro _ ⟨i, rfl⟩
    have hi := (abs_sub_le_iff.mp (h i)).2
    have hs := le_csSup hf (Set.mem_range_self i)
    linarith

/-- The unnormalized Goemans–Williamson optimum is Lipschitz in the spectral norm
of the cost, with constant `2^n` for all pairs of costs on `n` qubits. -/
theorem abs_ugw_value_sub_le {n : ℕ} (C D : Matrix (Reg n) (Reg n) ℂ) :
    |ugwValue n C - ugwValue n D| ≤ (2 : ℝ) ^ n * ‖C - D‖ := by
  let ι := {Y : Matrix (Reg n) (Reg n) ℂ // Y.PosSemidef ∧ ∀ i, Y i i = 1}
  let f (E : Matrix (Reg n) (Reg n) ℂ) (Y : ι) := ((E * Y.val).trace).re
  have : Nonempty ι := ⟨⟨1, Matrix.PosSemidef.one, by simp⟩⟩
  have hrange (E : Matrix (Reg n) (Reg n) ℂ) : ugwValue n E = sSup (Set.range (f E)) := by
    unfold ugwValue
    congr 1
    ext v
    constructor
    · rintro ⟨Y, hY, hd, rfl⟩
      exact ⟨⟨Y, hY, hd⟩, rfl⟩
    · rintro ⟨Y, rfl⟩
      exact ⟨Y.val, Y.prop.1, Y.prop.2, rfl⟩
  have hbdd (E : Matrix (Reg n) (Reg n) ℂ) : BddAbove (Set.range (f E)) := by
    refine ⟨(2 : ℝ) ^ n * ‖E‖, ?_⟩
    rintro _ ⟨Y, rfl⟩
    exact (le_abs_self _).trans (abs_payoff_le E Y.val Y.prop.1 Y.prop.2)
  rw [hrange C, hrange D]
  apply abs_sSup_range_sub_le (hbdd C) (hbdd D)
  intro Y
  simpa [f, sub_mul, Matrix.trace_sub] using abs_payoff_le (C - D) Y.val Y.prop.1 Y.prop.2

/-- The quadratic payoff on a real sign vector is the trace pairing with its rank-one matrix. -/
private theorem sign_payoff_eq_trace {n : ℕ} (E : Matrix (Reg n) (Reg n) ℂ) (x : Reg n → ℝ) :
    (∑ i, ∑ j, x i * (E i j).re * x j) =
      ((E * Matrix.vecMulVec (fun i => (x i : ℂ)) (star fun i => (x i : ℂ))).trace).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Complex.re_sum, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The QUBO optimum is Lipschitz in the spectral norm of the cost, with constant `2^n`
for all pairs of costs on `n` qubits. Each sign vector has squared Euclidean norm `2^n`. -/
theorem abs_qubo_value_sub_le {n : ℕ} (C D : Matrix (Reg n) (Reg n) ℂ) :
    |quboValue n C - quboValue n D| ≤ (2 : ℝ) ^ n * ‖C - D‖ := by
  let ι := {x : Reg n → ℝ // IsPlusMinus x}
  let f (E : Matrix (Reg n) (Reg n) ℂ) (x : ι) :=
    ∑ i, ∑ j, x.val i * (E i j).re * x.val j
  have : Nonempty ι := ⟨⟨fun _ => 1, fun _ => Or.inl rfl⟩⟩
  have hrange (E : Matrix (Reg n) (Reg n) ℂ) : quboValue n E = sSup (Set.range (f E)) := by
    unfold quboValue
    congr 1
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.prop, rfl⟩
  let Y (x : ι) := Matrix.vecMulVec (fun i => (x.val i : ℂ)) (star fun i => (x.val i : ℂ))
  have hpos (x : ι) : (Y x).PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have hdiag (x : ι) (i : Reg n) : Y x i i = 1 := by
    rcases x.prop i with h | h <;> simp [Y, Matrix.vecMulVec_apply, Pi.star_apply, h]
  have hpay (E : Matrix (Reg n) (Reg n) ℂ) (x : ι) : f E x = ((E * Y x).trace).re :=
    sign_payoff_eq_trace E x.val
  have hbdd (E : Matrix (Reg n) (Reg n) ℂ) : BddAbove (Set.range (f E)) := by
    refine ⟨(2 : ℝ) ^ n * ‖E‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [hpay]
    exact (le_abs_self _).trans (abs_payoff_le E (Y x) (hpos x) (hdiag x))
  rw [hrange C, hrange D]
  apply abs_sSup_range_sub_le (hbdd C) (hbdd D)
  intro x
  simpa [hpay, sub_mul, Matrix.trace_sub] using abs_payoff_le (C - D) (Y x) (hpos x) (hdiag x)

end Qatlib.Papers.GWSpeedupYuan25.MainResults
