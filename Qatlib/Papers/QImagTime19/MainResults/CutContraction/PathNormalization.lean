/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.PathPair
public import Qatlib.Papers.QImagTime19.MainResults.FilterScale

@[expose] public section

/-!
# Normalization of the path contraction

For Eq. (28) in arXiv:1901.07653v3 the omitted normalizations are
a common nonzero multiplier of every output amplitude. Dividing the
observable contraction by the identity contraction cancels that factor.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] {m : ℕ} [NeZero m]
  (H : Fin m → Matrix A A ℂ) (τ : ℝ) {ψ : State A}

/-- The full filter matrix at time t in the fixed Trotter order. -/
def sequence (t : ℕ) : Matrix A A ℂ := FilterScale.filterOp (trotterFactor H t) τ

/-- For every prefix, including a partial sweep, all endpoint amplitudes
are a common nonzero multiple of the normalized Trotter state. -/
theorem endpoint_scale (hψ : ‖ψ‖ = 1) (L : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a, endpoint (sequence H τ) (amp ψ) L a =
      c * amp (trotterSeq H τ ψ L) a := by
  induction L with
  | zero => exact ⟨1,one_ne_zero,fun a => by rw [endpoint_zero, trotterSeq, one_mul]⟩
  | succ L ih =>
    obtain ⟨c,hc,he⟩ := ih
    let x := trotterSeq H τ ψ L
    let v := act (sequence H τ L) x
    have hv : ‖v‖ ≠ 0 := by
      have hw : 0 < ‖v‖ ^ 2 := FilterScale.weight_pos (trotterFactor H L) τ
        (trotterSeq_norm_eq_one H τ hψ L)
      exact fun h => by rw [h] at hw; norm_num at hw
    have hn := Complex.ofReal_ne_zero.mpr hv
    refine ⟨c * (‖v‖ : ℂ), mul_ne_zero hc hn, fun a => ?_⟩
    rw [endpoint_succ, trotterSeq]
    change (∑ b, sequence H τ L a b * endpoint (sequence H τ) (amp ψ) L b) =
      c * (‖v‖:ℂ) * amp (normalize v) a
    have hscale : amp (normalize v) a = (‖v‖:ℂ)⁻¹ * amp v a := rfl
    rw [hscale, ← mul_assoc, mul_assoc c, mul_inv_cancel₀ hn, mul_one]
    change _ = c * ∑ b, sequence H τ L a b * amp (trotterSeq H τ ψ L) b
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [he]
    ring

/-- The same scalar multiplies the full quadratic form of every readout. -/
theorem pair_scale (hψ : ‖ψ‖ = 1) (L : ℕ) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ M : Matrix A A ℂ,
      pairSum (sequence H τ) (amp ψ) L M =
        z * inner ℂ (trotterSeq H τ ψ L) (act M (trotterSeq H τ ψ L)) := by
  obtain ⟨c,hc,he⟩ := endpoint_scale H τ hψ L
  refine ⟨conj c * c, mul_ne_zero (by simpa using hc) hc, fun M => ?_⟩
  rw [pairSum_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  let x := trotterSeq H τ ψ L
  change _ = conj c * c * ∑ a, (∑ b, M a b * amp x b) * conj (amp x a)
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [he, map_mul, x]
  ring

/-- The identity denominator is nonzero even for noncommuting terms. -/
theorem normalized_readout (hψ : ‖ψ‖ = 1) (L : ℕ) (M : Matrix A A ℂ) :
    let Z := pairSum (sequence H τ) (amp ψ) L 1
    Z ≠ 0 ∧ pairSum (sequence H τ) (amp ψ) L M / Z =
      inner ℂ (trotterSeq H τ ψ L) (act M (trotterSeq H τ ψ L)) := by
  obtain ⟨z,hz,he⟩ := pair_scale H τ hψ L
  have hZ : pairSum (sequence H τ) (amp ψ) L 1 = z := by
    rw [he, act_one, inner_self_eq_norm_sq_to_K, trotterSeq_norm_eq_one H τ hψ]
    simp
  dsimp only
  rw [hZ, he M]
  exact ⟨hz,mul_div_cancel_left₀ _ hz⟩

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
