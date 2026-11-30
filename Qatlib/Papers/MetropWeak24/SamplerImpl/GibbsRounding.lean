/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

@[expose] public section

/-!
# Rounding the Gibbs energies

[JiangIrani2024MetropWeak], Lemma 22, bounds the change in Gibbs weights and in
trace norm when the energies are rounded down. Both sets of weights use the
exact partition function, as in Eq. (82) of [arXiv:2406.16023v1](https://arxiv.org/abs/2406.16023v1).
The rounding theorem takes the two spectra in a common orthonormal basis and
assumes the one-bin rounding bounds. It applies to any finite nonempty register.
-/

set_option autoImplicit false

namespace Qatlib.Papers.MetropWeak24.SamplerImpl

open Matrix
open scoped ComplexOrder

/-- Boltzmann weights of the supplied energies divided by the partition
function of the reference energies. -/
noncomputable def gibbsWeights {d : ℕ} (reference energy : Fin d → ℝ) (β : ℝ) :
    Fin d → ℝ :=
  fun i => Real.exp (-β * energy i) / ∑ j, Real.exp (-β * reference j)

/-- The operator with real diagonal weights in the orthonormal basis given
by the columns of the unitary. -/
noncomputable def spectralWeights {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (p : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  U.val * diagonal (fun i => (p i : ℂ)) * U.valᴴ

/-- With the original partition function and `2 * β * w ≤ 1`, downward energy rounding
by at most `w` increases each Gibbs weight by at most `2 * β * w` times its original
value when `0 ≤ β`. -/
theorem gibbs_weights_rounding {d : ℕ} (E E₀ : Fin d → ℝ) (β w : ℝ)
    (hβ : 0 ≤ β) (hsmall : 2 * β * w ≤ 1)
    (hdown : ∀ i, E₀ i ≤ E i) (hbin : ∀ i, E i - E₀ i ≤ w) :
    ∀ i, 0 ≤ gibbsWeights E E₀ β i - gibbsWeights E E β i ∧
      gibbsWeights E E₀ β i - gibbsWeights E E β i ≤
        gibbsWeights E E β i * (2 * β * w) := by
  intro i
  let x := β * (E i - E₀ i)
  have hx : 0 ≤ x := mul_nonneg hβ (sub_nonneg.mpr (hdown i))
  have hxw : x ≤ β * w := mul_le_mul_of_nonneg_left (hbin i) hβ
  have hx1 : x ≤ 1 := hxw.trans (by linarith)
  have htail := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := x)
    (by rwa [abs_of_nonneg hx]))).2
  have hsq : x ^ 2 ≤ x := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]
  have hexp : Real.exp x - 1 ≤ 2 * β * w := by linarith
  have hp : 0 ≤ gibbsWeights E E β i :=
    div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hfactor : gibbsWeights E E₀ β i = gibbsWeights E E β i * Real.exp x := by
    unfold gibbsWeights
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    dsimp [x]
    ring
  rw [hfactor, ← mul_sub_one]
  exact ⟨mul_nonneg hp (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx)),
    mul_le_mul_of_nonneg_left hexp hp⟩

set_option maxHeartbeats 1000000 in
/-- For common-basis Gibbs operators with downward rounding, the trace norm of their difference
using the original partition function is at most `2 * β * w` when `0 ≤ β` and
`2 * β * w ≤ 1`. -/
theorem trace_norm_gibbs_rounding {d : ℕ} [Nonempty (Fin d)]
    (U : Matrix.unitaryGroup (Fin d) ℂ) (E E₀ : Fin d → ℝ) (β w : ℝ)
    (hβ : 0 ≤ β) (hsmall : 2 * β * w ≤ 1)
    (hdown : ∀ i, E₀ i ≤ E i) (hbin : ∀ i, E i - E₀ i ≤ w) :
    traceNorm (spectralWeights U (gibbsWeights E E₀ β) -
      spectralWeights U (gibbsWeights E E β)) ≤ 2 * β * w := by
  let p := gibbsWeights E E β
  let q := gibbsWeights E E₀ β
  have h := gibbs_weights_rounding E E₀ β w hβ hsmall hdown hbin
  have hZ : 0 < ∑ j, Real.exp (-β * E j) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hp : ∑ j, p j = 1 := by
    simp only [p, gibbsWeights, ← Finset.sum_div, div_self hZ.ne']
  let D : Matrix (Fin d) (Fin d) ℂ := diagonal (fun i => ((q i - p i : ℝ) : ℂ))
  have hD : D.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨(h i).1, by simp⟩
  have hdiff : spectralWeights U q - spectralWeights U p = U.val * D * U.valᴴ := by
    simp [spectralWeights, D, Complex.ofReal_sub, ← diagonal_sub, mul_sub, sub_mul]
  change traceNorm (spectralWeights U q - spectralWeights U p) ≤ _
  rw [hdiff]
  have hU : U.valᴴ * U.val = 1 := Matrix.UnitaryGroup.star_mul_self U
  have htrace : trace (U.val * D * U.valᴴ) = trace D := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hnorm := congrArg (RCLike.re (K := ℂ)) (hD.mul_mul_conjTranspose_same U.val).traceNorm_eq_trace
  rw [htrace] at hnorm
  simp only [RCLike.ofReal_re] at hnorm
  rw [hnorm]
  calc
    (trace D).re = ∑ i, (q i - p i) := by
      simp [D, Matrix.trace, Complex.re_sum]
    _ ≤ ∑ i, p i * (2 * β * w) := Finset.sum_le_sum fun i _ => (h i).2
    _ = 2 * β * w := by rw [← Finset.sum_mul, hp, one_mul]

end Qatlib.Papers.MetropWeak24.SamplerImpl
