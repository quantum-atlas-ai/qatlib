/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.PureState
import Qatlib.Papers.ShadowHam24.MainResults.Definitions
import Qatlib.Concepts.Dynamics.Products.TrotterFormula.GeneralOrder.ConjugationCommutatorExpansion
import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The one-step energy estimate for DB-QITE

Section 3 of [Zander et al.](https://arxiv.org/abs/2504.01065v1)
cites earlier work for Eq. (15). Here the state is updated by the actual
three exponentials of Eq. (11). We derive an absolute remainder bound,
uniform over `0 ≤ s ≤ 1` and all unit inputs for each fixed Hamiltonian.

Write `r = √s` and `P` for the current pure-state projector. The updated
energy is the real trace of the product of the conjugates of `P` by
`exp(-irH)` and of `H` by `exp(-irP)`. Cyclicity of the trace cancels
the first and third derivatives at zero. The quadratic coefficient is
`−‖[P,H]‖²`. Taylor's theorem then bounds the remainder by a constant
times `r⁴ = s²`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.DiscreteCooling

open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius ContDiff
open Qatlib.Papers.DoubleBracket22.MainResults.Model (Mat commMat)
open Qatlib.Papers.DoubleBracket22.MainResults.Algebra
open Qatlib.Concepts.ImaginaryFlow.Normalize (State)
open Qatlib.Papers.RiemannQITE25.MainResults.PureState
open Qatlib.Concepts.TrotterFormula.GeneralOrder (pfConjExp pfConjExp_hasDerivAt)

variable {d : ℕ}

/-- Apply the three exponentials of Eq. (11) to the current vector. -/
def step (H : Mat d) (v : State d) (s : ℝ) : State d :=
  let t := (Real.sqrt s : ℂ) * Complex.I
  WithLp.toLp 2 (exp (t • H) *ᵥ (exp (t • density v) *ᵥ (exp (-t • H) *ᵥ v.ofLp)))

private def generator (H : Mat d) : Mat d := (-Complex.I) • H

/-- The product rule, iterated on a pair of conjugations with fixed generators. -/
private def moment (H P : Mat d) : ℕ → Mat d → Mat d → ℝ → ℝ
  | 0, A, B, r =>
      (pfConjExp (generator H) A r * pfConjExp (generator P) B r).trace.re
  | n + 1, A, B, r => moment H P n (commMat (generator H) A) B r +
      moment H P n A (commMat (generator P) B) r

private theorem moment_derivative (H P : Mat d) (n : ℕ) (A B : Mat d) (r : ℝ) :
    HasDerivAt (moment H P n A B) (moment H P (n + 1) A B r) r := by
  induction n generalizing A B with
  | zero =>
    let X := generator H
    let Y := generator P
    have hm : HasDerivAt (fun u => pfConjExp X A u * pfConjExp Y B u)
        (pfConjExp X (commMat X A) r * pfConjExp Y B r +
          pfConjExp X A r * pfConjExp Y (commMat Y B) r) r :=
      (pfConjExp_hasDerivAt X A r).mul (pfConjExp_hasDerivAt Y B r)
    have ht := Qatlib.Papers.ShadowHam24.MainResults.hasDerivAt_trace _ _ _ hm
    have he := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r ht
    rw [trace_add] at he
    exact he
  | succ n ih =>
    exact (ih (commMat (generator H) A) B).add (ih A (commMat (generator P) B))

private theorem iterated_moment (H P : Mat d) (n : ℕ) :
    iteratedDeriv n (moment H P 0 P H) = moment H P n P H := by
  induction n with
  | zero => rw [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun r => (moment_derivative H P n P H r).deriv

private theorem smooth_moment (H P : Mat d) (n : ℕ) :
    ContDiff ℝ n (moment H P 0 P H) := by
  have hd (j : ℕ) : Differentiable ℝ (iteratedDeriv j (moment H P 0 P H)) := by
    rw [iterated_moment]
    exact fun r => (moment_derivative H P j P H r).differentiableAt
  exact contDiff_nat_iff_iteratedDeriv.mpr ⟨fun j _ => (hd j).continuous, fun j _ => hd j⟩

private theorem moment_at_zero (H P A B : Mat d) :
    moment H P 0 A B 0 = (A * B).trace.re := by
  simp [moment, pfConjExp]

private theorem generator_commute (H : Mat d) : commMat H (generator H) = 0 := by
  rw [commMat, generator, mul_smul_comm, smul_mul_assoc, sub_self]

private theorem endpoint_trace (H A : Mat d) : (H * commMat (generator H) A).trace = 0 := by
  rw [lemma6_traceCyclicity, lemma6_traceCyclicity, generator_commute, mul_zero, trace_zero]

private theorem right_endpoint_trace (H A : Mat d) :
    (commMat (generator H) A * H).trace = 0 := by
  rw [trace_mul_comm, endpoint_trace]

private theorem opposite_brackets (H P : Mat d) :
    commMat (generator H) P = -commMat (generator P) H := by
  simp only [commMat, generator, mul_smul_comm, smul_mul_assoc]
  rw [neg_sub]

private theorem mixed_trace (H P : Mat d) (hH : H.IsHermitian) (hP : P.IsHermitian) :
    (commMat (generator H) P * commMat (generator P) H).trace.re =
      -(‖commMat P H‖ ^ 2) := by
  have hs : commMat (generator P) H = (-Complex.I) • commMat P H := by
    rw [commMat, generator, smul_mul_assoc, mul_smul_comm, ← smul_sub, commMat]
  have ha : (commMat P H)ᴴ = -commMat P H := by
    rw [commMat, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hP.eq, hH.eq, neg_sub]
  rw [Qatlib.Foundations.OperatorErrors.FrobeniusUnitary.frobenius_norm_sq_eq_trace_re,
    ha, opposite_brackets, hs, neg_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
    neg_mul_neg, Complex.I_mul_I, neg_one_smul, neg_neg, neg_mul, trace_neg,
    Complex.neg_re, neg_neg]

private theorem moment_one (H P : Mat d) : moment H P 1 P H 0 = 0 := by
  rw [moment, moment_at_zero, moment_at_zero, endpoint_trace, right_endpoint_trace]
  simp

private theorem moment_two (H P : Mat d) (hH : H.IsHermitian) (hP : P.IsHermitian) :
    moment H P 2 P H 0 = -2 * ‖commMat P H‖ ^ 2 := by
  simp only [moment, pfConjExp, zero_smul, neg_zero, exp_zero, one_mul, mul_one,
    endpoint_trace, right_endpoint_trace, Complex.zero_re, mixed_trace H P hH hP]
  ring

private theorem moment_three (H P : Mat d) : moment H P 3 P H 0 = 0 := by
  have hleft : (commMat (generator H) (commMat (generator H) P) *
      commMat (generator P) H).trace = 0 := by
    rw [opposite_brackets P H, mul_neg, trace_neg, trace_mul_comm,
      lemma6_traceSelfCommutator, neg_zero]
  have hright : (commMat (generator H) P *
      commMat (generator P) (commMat (generator P) H)).trace = 0 := by
    rw [opposite_brackets H P, neg_mul, trace_neg, lemma6_traceSelfCommutator, neg_zero]
  simp only [moment, pfConjExp, zero_smul, neg_zero, exp_zero, one_mul, mul_one,
    endpoint_trace, right_endpoint_trace, hleft, hright, Complex.zero_re, add_zero]


private theorem taylor_moment {H P : Mat d} (hH : H.IsHermitian) (hP : P.IsHermitian) (r : ℝ) :
    taylorWithinEval (moment H P 0 P H) 3 (Set.Icc 0 1) 0 r =
      (P * H).trace.re - r ^ 2 * ‖commMat P H‖ ^ 2 := by
  have hw (k : ℕ) :
      iteratedDerivWithin k (moment H P 0 P H) (Set.Icc 0 1) 0 = moment H P k P H 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (smooth_moment H P k).contDiffAt (Set.left_mem_Icc.mpr zero_le_one), iterated_moment]
  rw [taylorWithinEval_succ _ 2, taylorWithinEval_succ _ 1, taylorWithinEval_succ _ 0,
    taylor_within_zero_eval, hw 1, hw 2, hw 3, moment_at_zero, moment_one,
    moment_two H P hH hP, moment_three]
  norm_num [smul_eq_mul, Nat.factorial]
  ring

private def turn (H : Mat d) (r : ℝ) := exp (((r : ℂ) * Complex.I) • H)

private theorem turn_adjoint {H : Mat d} (hH : H.IsHermitian) (r : ℝ) :
    (turn H r)ᴴ = exp (-((r : ℂ) * Complex.I) • H) := by
  rw [turn, ← exp_conjTranspose, conjTranspose_smul, hH.eq]
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

private theorem turn_unitary {H : Mat d} (hH : H.IsHermitian) (r : ℝ) :
    turn H r ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  apply Qatlib.Foundations.PureStateMath.exp_unitary_of_skewHermitian
  rw [conjTranspose_smul, hH.eq, ← neg_smul]
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

private theorem conjugate {H : Mat d} (hH : H.IsHermitian) (A : Mat d) (r : ℝ) :
    pfConjExp (generator H) A r = (turn H r)ᴴ * A * turn H r := by
  have h : r • generator H = -((r : ℂ) * Complex.I) • H := by
    rw [generator, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    change ((r : ℂ) * -Complex.I) • H = _
    rw [mul_neg]
  rw [pfConjExp, turn_adjoint hH, neg_smul, h, neg_smul, neg_neg]
  rfl

private theorem step_coordinates {H : Mat d} (hH : H.IsHermitian) (v : State d) (s : ℝ) :
    let r := Real.sqrt s
    (step H v s).ofLp = (turn H r * turn (density v) r * (turn H r)ᴴ) *ᵥ v.ofLp := by
  intro r
  rw [turn_adjoint hH, ← mulVec_mulVec, ← mulVec_mulVec]
  rfl

/-- The exact three-exponential step preserves normalization. -/
theorem step_norm {H : Mat d} (hH : H.IsHermitian) {v : State d} (hv : ‖v‖ = 1) (s : ℝ) :
    ‖step H v s‖ = 1 := by
  let r := Real.sqrt s
  have hu := turn_unitary hH r
  have hz : (turn H r)ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hu
  have hm := (Matrix.unitaryGroup (Fin d) ℂ).mul_mem
    ((Matrix.unitaryGroup (Fin d) ℂ).mul_mem hu (turn_unitary (density_hermitian v) r)) hz
  have hn := Qatlib.Foundations.PureStateMath.BornBridge.normalized_iff_norm_toEuclidean_fromVec
    (I := Fin d)
  apply (hn (step H v s).ofLp).mp
  rw [step_coordinates hH]
  exact Qatlib.Foundations.PureStateMath.normalized_applyGate hm ((hn v.ofLp).mpr hv)

private theorem step_energy {H : Mat d} (hH : H.IsHermitian) (v : State d) (s : ℝ) :
    energy H (step H v s) = moment H (density v) 0 (density v) H (Real.sqrt s) := by
  let P := density v
  let r := Real.sqrt s
  let U := turn H r
  let V := turn P r
  let G := U * V * Uᴴ
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (turn_unitary hH r)
  have hcomm : H * U = U * H := ((Commute.refl H).smul_right _).exp_right.eq
  have hfixed : Uᴴ * H * U = H := by
    rw [mul_assoc, hcomm, ← mul_assoc, hU, one_mul]
  have hconj : Gᴴ * H * G = U * (Vᴴ * H * V) * Uᴴ := by
    calc
      _ = U * Vᴴ * (Uᴴ * H * U) * V * Uᴴ := by
        simp only [G, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
      _ = _ := by rw [hfixed]; simp only [mul_assoc]
  have hp : density (step H v s) = G * P * Gᴴ := by
    change vecMulVec (step H v s).ofLp (star (step H v s).ofLp) =
      G * vecMulVec v.ofLp (star v.ofLp) * Gᴴ
    rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, step_coordinates hH]
  have ht : (G * P * Gᴴ * H).trace = (Uᴴ * P * U * (Vᴴ * H * V)).trace := by
    rw [mul_assoc G P, mul_assoc G, trace_mul_comm G, mul_assoc P, mul_assoc P,
      hconj, ← mul_assoc P, trace_mul_comm _ Uᴴ]
    simp only [mul_assoc]
  rw [← Complex.ofReal_re (energy H (step H v s)), ← trace_density_mul hH, hp, ht,
    moment, conjugate hH, conjugate (density_hermitian v)]


private theorem continuous_moment {ι : Type} [TopologicalSpace ι] (H : Mat d)
    {P : ι → Mat d} {r : ι → ℝ} (hP : Continuous P) (hr : Continuous r)
    (n : ℕ) {A B : ι → Mat d} (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun x => moment H (P x) n (A x) (B x) (r x)) := by
  have hX : Continuous (fun _ : ι => generator H) := continuous_const
  have hY : Continuous (fun x => generator (P x)) :=
    (continuous_const (y := -Complex.I)).smul hP
  induction n generalizing A B with
  | zero =>
    have he : Continuous (exp : Mat d → Mat d) := continuous_iff_continuousAt.mpr
      fun _ => (NormedSpace.exp_analytic (𝕂 := ℝ) _).continuousAt
    have hc {X Z : ι → Mat d} (hx : Continuous X) (hz : Continuous Z) :
        Continuous (fun x => pfConjExp (X x) (Z x) (r x)) :=
      ((he.comp (hr.smul hx)).mul hz).mul (he.comp (hr.neg.smul hx))
    exact Complex.continuous_re.comp ((hc hX hA).mul (hc hY hB)).matrix_trace
  | succ n ih =>
    have hleft : Continuous (fun x => commMat (generator H) (A x)) :=
      (hX.mul hA).sub (hA.mul hX)
    have hright : Continuous (fun x => commMat (generator (P x)) (B x)) :=
      (hY.mul hB).sub (hB.mul hY)
    exact (ih hleft hB).add (ih hA hright)

private theorem fourth_derivative_bound (H : Mat d) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : State d, ‖v‖ = 1 → ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖moment H (density v) 4 (density v) H r‖ ≤ C := by
  have hp : Continuous (fun x : State d × ℝ => density x.1) := by
    apply continuous_matrix
    intro i j
    have hc (k : Fin d) : Continuous (fun x : State d × ℝ => x.1.ofLp k) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℂ) k).continuous.comp continuous_fst
    exact (hc i).mul (hc j).star
  have hm := continuous_moment H hp continuous_snd 4 hp
    (continuous_const (y := H))
  have hs : IsCompact (Metric.sphere (0 : State d) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_sphere _ _).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hm.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro v hv r hr
  exact (hC (v, r) ⟨by simpa only [Metric.mem_sphere, dist_zero_right] using hv,
    hr⟩).trans (le_max_left _ _)

/-- The remainder in Eq. (15) is quadratic in the step size. The same
constant works at every iteration, uniformly over all unit input states,
for a fixed finite-dimensional Hermitian Hamiltonian. -/
theorem step_energy_remainder {H : Mat d} (hH : H.IsHermitian) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : State d, ‖v‖ = 1 → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |energy H (step H v s) - (energy H v - 2 * s * variance H v)| ≤ C * s ^ 2 := by
  obtain ⟨C, hc, hb⟩ := fourth_derivative_bound H
  refine ⟨C / 6, div_pos hc (by norm_num), ?_⟩
  intro v hv s hs
  have hr : Real.sqrt s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg s, Real.sqrt_le_one.mpr hs.2⟩
  have hd := smooth_moment H (density v) 4
  have h4 (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin 4 (moment H (density v) 0 (density v) H) (Set.Icc 0 1) x‖ ≤ C := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hd.contDiffAt hx,
      iterated_moment]
    exact hb v hv x hx
  have ht := taylor_mean_remainder_bound (n := 3) zero_le_one hd.contDiffOn hr h4
  rw [taylor_moment hH (density_hermitian v), commutator_norm_sq hH hv,
    Real.sq_sqrt hs.1, trace_density_mul hH, Complex.ofReal_re, ← step_energy hH v s,
    Real.norm_eq_abs, sub_zero, show Real.sqrt s ^ (3 + 1) = s ^ 2 by
      rw [show 3 + 1 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hs.1]] at ht
  norm_num [Nat.factorial] at ht
  convert ht using 2 <;> ring

/-- At a state with positive variance, every sufficiently small positive
step decreases energy by at least the step size times that variance. -/
theorem step_decreases_energy {H : Mat d} (hH : H.IsHermitian) {v : State d}
    (hv : ‖v‖ = 1) (hV : 0 < variance H v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Ioc (0 : ℝ) δ,
      energy H (step H v s) ≤ energy H v - s * variance H v := by
  obtain ⟨C, hc, hb⟩ := step_energy_remainder hH
  refine ⟨min 1 (variance H v / C), lt_min zero_lt_one (div_pos hV hc), ?_⟩
  intro s hs
  have hm := le_min_iff.mp hs.2
  have he := (abs_le.mp (hb v hv s ⟨hs.1.le, hm.1⟩)).2
  have hsmall := (le_div_iff₀ hc).mp hm.2
  linarith only [he, mul_le_mul_of_nonneg_right hsmall hs.1.le]

/-- The same remainder estimate for the actual preparation recursion (12).
A single constant covers every preparation unitary and reference basis state. -/
theorem prepared_step_energy_remainder {H : Mat d} (hH : H.IsHermitian) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (z : Fin d)
      (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      let e : Fin d → ℂ := Pi.single z 1
      let t := (Real.sqrt s : ℂ) * Complex.I
      let W := exp (t • H) * U.val * exp (t • DBQITERecursion.outer e) * U.valᴴ *
        exp (-t • H) * U.val
      let v := WithLp.toLp 2 (U.val *ᵥ e)
      let w := WithLp.toLp 2 (W *ᵥ e)
      ‖w‖ = 1 ∧ |energy H w - (energy H v - 2 * s * variance H v)| ≤ C * s ^ 2 := by
  obtain ⟨C, hc, hb⟩ := step_energy_remainder hH
  refine ⟨C, hc, ?_⟩
  intro U z s hs e t W v w
  have he : Qatlib.Foundations.PureStateMath.Normalized e := by
    have hk : e = Qatlib.Foundations.PureStateMath.Ket z := by
      funext i
      simp [e, Pi.single_apply, Qatlib.Foundations.PureStateMath.Ket]
    rw [hk]
    exact Qatlib.Foundations.PureStateMath.normalized_ket z
  have hv : ‖v‖ = 1 :=
    (Qatlib.Foundations.PureStateMath.BornBridge.normalized_iff_norm_toEuclidean_fromVec
      (U.val *ᵥ e)).mp (Qatlib.Foundations.PureStateMath.normalized_applyGate U.property he)
  have hw : w = step H v s := by
    apply WithLp.ofLp_injective 2
    exact DBQITERecursion.dbqite_step_implements H U.val
      (Matrix.mem_unitaryGroup_iff.mp U.property) z t
  rw [hw]
  exact ⟨step_norm hH hv s, hb v hv s hs⟩

end Qatlib.Papers.RiemannQITE25.MainResults.DiscreteCooling
