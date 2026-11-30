/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.MetropWeak24.SamplerImpl.NormTheory
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Trace-norm error of the discrete sampler

[JiangIrani2024MetropWeak], Lemma 30 and Theorem 6, compare repeated channel
updates with the generator exponential. See [arXiv:2406.16023v1](https://arxiv.org/abs/2406.16023v1).
The estimates below use genuine quantum channels, the matrix trace norm, and
uniform one-step and mixing bounds. The local Taylor estimate, a bound on
the generator's Gibbs residual, and realization of the channels by the
weak-measurement circuit are inputs.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Qatlib.Papers.MetropWeak24.SamplerImpl

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.MetropWeak24.SamplerImpl

open scoped Matrix.Norms.L2Operator

local instance {n : ℕ} : SeminormedRing (QOp n →L[ℂ] QOp n) :=
  ContinuousLinearMap.toSeminormedRing

local instance {n : ℕ} : NormedAlgebra ℂ (QOp n →L[ℂ] QOp n) :=
  ContinuousLinearMap.toNormedAlgebra

local instance {n : ℕ} : NormedAlgebra ℝ (QOp n →L[ℂ] QOp n) :=
  NormedAlgebra.restrictScalars ℝ ℂ _

local instance {n : ℕ} : NormedAlgebra ℚ (QOp n →L[ℂ] QOp n) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

/-- Compare the `K`-fold channel iterate with evolution for time
`K * s`. A one-step trace error bound on density operators accumulates
at most linearly in `K` if the time-`s` exponential is a quantum channel. -/
theorem trace_norm_iterate_sub_evolve_le {n : ℕ}
    (E T : QuantumChannel (2 ^ n) (2 ^ n)) (L : SuperOp n) (s δ : ℝ)
    (hT : T.map = superExp L s)
    (hlocal : ∀ X : QOp n, IsDensityOperator X →
      Matrix.traceNorm (E.map X - T.map X) ≤ δ) (K : ℕ) :
    ∀ X : QOp n, IsDensityOperator X →
      Matrix.traceNorm ((E.map^[K]) X - evolve L ((K : ℝ) * s) X) ≤ (K : ℝ) * δ := by
  have hpow (k : ℕ) (Y : QOp n) :
      (T.map^[k]) Y = evolve L ((k : ℝ) * s) Y := by
    rw [hT]
    let A := (s : ℂ) • L.toContinuousLinearMap
    have ha : ((NormedSpace.exp A : QOp n →L[ℂ] QOp n)^[k]) Y =
        ((NormedSpace.exp A : QOp n →L[ℂ] QOp n) ^ k) Y := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', pow_succ']
        change NormedSpace.exp A (((NormedSpace.exp A : QOp n →L[ℂ] QOp n)^[k]) Y) = _
        rw [ih]
        rfl
    have hscale : ((↑((k : ℝ) * s) : ℂ) • L.toContinuousLinearMap) = k • A := by
      simp [A, Complex.ofReal_mul, mul_smul, ← Nat.cast_smul_eq_nsmul ℂ]
    change _ = (NormedSpace.exp (((↑((k : ℝ) * s) : ℂ)) • L.toContinuousLinearMap) :
      QOp n →L[ℂ] QOp n) Y
    rw [hscale, NormedSpace.exp_nsmul k A]
    exact ha
  intro X hX
  rw [← hpow]
  induction K with
  | zero => simp [Matrix.traceNorm_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    let Xₖ := (E.map^[k]) X
    let Yₖ := (T.map^[k]) X
    have hdensity (C : QuantumChannel (2 ^ n) (2 ^ n)) (j : ℕ) :
        IsDensityOperator ((C.map^[j]) X) := by
      induction j with
      | zero => exact hX
      | succ j hj => rw [Function.iterate_succ_apply']; exact C.preservesDensity hj
    have hcontract : Matrix.traceNorm (T.map (Xₖ - Yₖ)) ≤ Matrix.traceNorm (Xₖ - Yₖ) := by
      simpa only [schattenOne_eq_traceNorm] using
        (NormTheory.lemma38 T).2 _ ((hdensity E k).1.1.sub (hdensity T k).1.1)
    change Matrix.traceNorm (E.map Xₖ - T.map Yₖ) ≤ _
    calc
      _ = Matrix.traceNorm ((E.map Xₖ - T.map Xₖ) + T.map (Xₖ - Yₖ)) := by
        rw [map_sub]
        abel
      _ ≤ Matrix.traceNorm (E.map Xₖ - T.map Xₖ) +
          Matrix.traceNorm (T.map (Xₖ - Yₖ)) := Matrix.traceNorm_add_le _ _
      _ ≤ δ + (k : ℝ) * δ := add_le_add (hlocal Xₖ (hdensity E k)) (hcontract.trans ih)
      _ = ((k + 1 : ℕ) : ℝ) * δ := by push_cast; ring

set_option maxHeartbeats 1000000 in
/-- The displacement along a contractive channel exponential is bounded by
elapsed time times the trace norm of the generator's initial velocity. The
velocity is assumed Hermitian so the channel trace contraction applies. -/
theorem trace_norm_evolve_sub_le {n : ℕ} (L : SuperOp n) (X : QOp n) (t : ℝ)
    (ht : 0 ≤ t) (hLX : (L X).IsHermitian)
    (hchannel : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ∃ T : QuantumChannel (2 ^ n) (2 ^ n), T.map = superExp L s) :
    Matrix.traceNorm (evolve L t X - X) ≤ Matrix.traceNorm (L X) * t := by
  obtain ⟨U, hU⟩ := (Matrix.traceNorm_eq_max_re_tr_U (evolve L t X - X)).1
  let A := L.toContinuousLinearMap
  let F : (QOp n →L[ℂ] QOp n) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((Matrix.traceLinearMap (Fin (2 ^ n)) ℝ ℂ).toContinuousLinearMap.comp
      (((LinearMap.mulLeft ℝ U.val).toContinuousLinearMap).comp
        ((ContinuousLinearMap.apply ℂ (QOp n) X).restrictScalars ℝ)))
  let f := fun s : ℝ => F (NormedSpace.exp (s • A))
  let f' := fun s : ℝ => F (NormedSpace.exp (s • A) * A)
  have hf (s : ℝ) : HasDerivAt f (f' s) s := by
    have hA : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A))
        (NormedSpace.exp (s • A) * A) s :=
      hasDerivAt_exp_smul_const (𝕂 := ℝ) A s
    have hF : HasFDerivAt F F (NormedSpace.exp (s • A)) := F.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (F := (QOp n →L[ℂ] QOp n)) (E := ℝ)
      (f := fun u : ℝ => NormedSpace.exp (u • A)) (l := F) (l' := F) s hF hA
  have heval (s : ℝ) : f s = (Matrix.trace (U.val * evolve L s X)).re := rfl
  have hderiv (s : ℝ) : f' s = (Matrix.trace (U.val * evolve L s (L X))).re := rfl
  let c := Matrix.traceNorm (L X)
  let g := fun s : ℝ => f s - s * c
  have hg (s : ℝ) : HasDerivAt g (f' s - c) s := by
    have hmul : HasDerivAt (fun u : ℝ => u * c) c s := by
      simpa only [Function.id_def, one_mul] using! (hasDerivAt_id s).mul_const c
    simpa only [g, Pi.sub_apply] using! (hf s).sub hmul
  have hanti : AntitoneOn g (Set.Icc (0 : ℝ) t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s _ => (hg s).continuousAt.continuousWithinAt)
      (fun s _ => (hg s).hasDerivWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    obtain ⟨T, hT⟩ := hchannel s ⟨hs.1.le, hs.2.le⟩
    have hc : Matrix.traceNorm (evolve L s (L X)) ≤ Matrix.traceNorm (L X) := by
      simpa only [evolve, ← hT, schattenOne_eq_traceNorm] using
        (NormTheory.lemma38 T).2 (L X) hLX
    have hpair : (Matrix.trace (U.val * evolve L s (L X))).re ≤
        Matrix.traceNorm (evolve L s (L X)) :=
      (Matrix.traceNorm_eq_max_re_tr_U (evolve L s (L X))).2 ⟨U, rfl⟩
    exact sub_nonpos.mpr ((le_of_eq (hderiv s)).trans (hpair.trans hc))
  have hmean := hanti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  change f t - t * c ≤ f 0 - 0 * c at hmean
  have hzero : evolve L 0 X = X := by
    simp [evolve, superExp]
  rw [heval, heval, hzero] at hmean
  rw [← hU, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith only [hmean]

/-- At a time when evolution of the Gibbs input is within `ε` of the
stationary state, the stationary-state bias is bounded by `ε` plus elapsed
time times the trace norm of the Gibbs residual, as in Lemma 31. -/
theorem trace_norm_stationary_bias_le {n : ℕ} (L : SuperOp n) (ρβ ρL : QOp n)
    (t ε : ℝ) (ht : 0 ≤ t) (hLβ : (L ρβ).IsHermitian)
    (hchannel : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ∃ C : QuantumChannel (2 ^ n) (2 ^ n), C.map = superExp L s)
    (hmix : Matrix.traceNorm (evolve L t ρβ - ρL) ≤ ε) :
    Matrix.traceNorm (ρL - ρβ) ≤ ε + Matrix.traceNorm (L ρβ) * t := by
  let Z := evolve L t ρβ
  have hmix' : Matrix.traceNorm (ρL - Z) ≤ ε := by
    rw [← neg_sub, Matrix.traceNorm_neg]
    exact hmix
  calc
    _ = Matrix.traceNorm ((ρL - Z) + (Z - ρβ)) := by congr 1; abel
    _ ≤ Matrix.traceNorm (ρL - Z) + Matrix.traceNorm (Z - ρβ) :=
      Matrix.traceNorm_add_le _ _
    _ ≤ _ := add_le_add hmix' (trace_norm_evolve_sub_le L ρβ t ht hLβ hchannel)

/-- Bound the output trace error at a time that mixes every initial state.
The one-step Taylor bound contributes `2 * exp 4 * τ² * t`, and the
stationary-state bias is derived from mixing and the generator residual.
This gives the quantitative error in Theorem 6 conditional on the channel,
single-step, mixing, and residual hypotheses. -/
theorem trace_norm_sampler_error_le {n : ℕ}
    (E T : QuantumChannel (2 ^ n) (2 ^ n)) (L : SuperOp n)
    (ρβ ρL : QOp n) (τ ε b : ℝ) (K : ℕ)
    (hT : T.map = superExp L (τ ^ 2))
    (hlocal : ∀ X : QOp n, IsDensityOperator X →
      Matrix.traceNorm (E.map X - T.map X) ≤ 2 * Real.exp 4 * τ ^ 4)
    (hβ : IsDensityOperator ρβ) (hLβ : (L ρβ).IsHermitian)
    (hmix : ∀ X : QOp n, IsDensityOperator X →
      Matrix.traceNorm (evolve L ((K : ℝ) * τ ^ 2) X - ρL) ≤ ε)
    (hchannel : ∀ s ∈ Set.Icc (0 : ℝ) ((K : ℝ) * τ ^ 2),
      ∃ C : QuantumChannel (2 ^ n) (2 ^ n), C.map = superExp L s)
    (hresidual : Matrix.traceNorm (L ρβ) ≤ b) :
    ∀ X : QOp n, IsDensityOperator X →
      Matrix.traceNorm ((E.map^[K]) X - ρβ) ≤
        2 * ε + (b + 2 * Real.exp 4 * τ ^ 2) * ((K : ℝ) * τ ^ 2) := by
  intro X hX
  let t := (K : ℝ) * τ ^ 2
  let A := (E.map^[K]) X
  let Y := evolve L t X
  have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hmixβ : Matrix.traceNorm (evolve L t ρβ - ρL) ≤ ε := hmix ρβ hβ
  have hbias : Matrix.traceNorm (ρL - ρβ) ≤ ε + b * t :=
    (trace_norm_stationary_bias_le L ρβ ρL t ε ht hLβ hchannel hmixβ).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hresidual ht))
  have hstep : Matrix.traceNorm (A - Y) ≤ (K : ℝ) * (2 * Real.exp 4 * τ ^ 4) :=
    trace_norm_iterate_sub_evolve_le E T L (τ ^ 2) (2 * Real.exp 4 * τ ^ 4) hT hlocal K X hX
  have hmixX : Matrix.traceNorm (Y - ρL) ≤ ε := hmix X hX
  have hsplit : A - ρβ = ((A - Y) + (Y - ρL)) + (ρL - ρβ) := by abel
  change Matrix.traceNorm (A - ρβ) ≤ 2 * ε + (b + 2 * Real.exp 4 * τ ^ 2) * t
  rw [hsplit]
  calc
    _ ≤ Matrix.traceNorm ((A - Y) + (Y - ρL)) + Matrix.traceNorm (ρL - ρβ) :=
      Matrix.traceNorm_add_le _ _
    _ ≤ (Matrix.traceNorm (A - Y) + Matrix.traceNorm (Y - ρL)) + Matrix.traceNorm (ρL - ρβ) :=
      add_le_add (Matrix.traceNorm_add_le _ _) le_rfl
    _ ≤ ((K : ℝ) * (2 * Real.exp 4 * τ ^ 4) + ε) + (ε + b * t) :=
      add_le_add (add_le_add hstep hmixX) hbias
    _ = _ := by dsimp [t]; ring

end Qatlib.Papers.MetropWeak24.SamplerImpl
