/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.ChannelHelpers.RankOneTraceNormEquality
public import Qatlib.Concepts.Information.Channels.ReferenceError.DensityToRaw.ChannelTraceContraction
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryPostselect

@[expose] public section

/-!
# The conditional logical output of the geometric measurement

Theorem 4.1 and §4.5 of [AharonovEtAl2007Adiabatic] retain the
internal degrees of freedom of the active rows after reading the
shape. Tracing out the outcome label implements conditional
classical averaging over the accepted shapes.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped ComplexOrder
open Qatlib.Concepts.BlockEncoding.Postselection (stateVector)
open Qatlib.Concepts.MixedFidelity.FidelityMetric (traceNorm_rankOne_eq)
open Qatlib.Concepts.ReferenceError.DensityToRaw (traceRight_hermitian_trace_contraction)
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The decoded density conditioned on acceptance discards only the measured shape label. -/
def geometryOutcome {n R : ℕ} (k : Fin (clockLength n R + 1)) (ψ : Vector (Basis n R)) :
    Matrix (CompBasis n) (CompBasis n) ℂ :=
  partialTrace (ketDensity (geometryPostselect k ψ))

/-- The shape-label trace is exactly the mixture of the actual measurement branches. -/
theorem geometry_outcome_entries {n R : ℕ} (k : Fin (clockLength n R + 1)) (ψ : Vector (Basis n R))
    (x y : CompBasis n) :
    geometryOutcome k ψ x y =
      ∑ t : LateTimes k, ketDensity (geometrySlice t.val ψ) x y /
        (normSq (geometryAcceptVector k ψ) : ℂ) := by
  let a := ‖stateVector (geometryAcceptVector k ψ)‖⁻¹
  have ha : (a : ℂ) * (a : ℂ) = ((normSq (geometryAcceptVector k ψ) : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← pow_two]
    dsimp only [a]
    rw [inv_pow, geometry_euclidean_sq, Complex.ofReal_inv]
  change (∑ t : LateTimes k, ketDensity (geometryPostselect k ψ) (x, t) (y, t)) = _
  apply Finset.sum_congr rfl
  intro t _
  have hp (v : CompBasis n) : geometryPostselect k ψ (v, t) = (a : ℂ) * geometrySlice t.val ψ v := rfl
  simp only [ketDensity, hp, star_mul, Complex.star_def, Complex.conj_ofReal, div_eq_mul_inv, ← ha]
  ring

/-- Conditional readout on a padded ideal history gives the density of the original final circuit state. -/
theorem geometry_ideal_outcome {n R : ℕ} (hn : 0 < n) (C : ArrangedCircuit n R) (P : ℕ)
    (k : Fin (clockLength n (R + P) + 1)) (hk : k.val = clockLength n R)
    (hp : 0 < normSq (geometryAcceptVector k (geometryHistory hn (C.padRounds P)))) :
    geometryOutcome k (geometryHistory hn (C.padRounds P)) =
      ketDensity (C.logicalHistory (clockLength n R) (fun _ => 0)) := by
  let η := geometryHistory hn (C.padRounds P)
  let f := C.logicalHistory (clockLength n R) (fun _ => 0)
  let a := (↑(‖stateVector (geometryAcceptVector k η)‖⁻¹) : ℂ) *
    geometryUniformClock (clockLength n (R + P)) 0
  have hf : (∑ x : CompBasis n, Complex.normSq (f x)) = 1 :=
    geometry_prefix_normalized C (clockLength n R) (fun _ => 0)
  have ha (x : CompBasis n) (t : LateTimes k) : geometryPostselect k η (x, t) = a * f x := by
    have ht : clockLength n R ≤ t.val.val := by
      rw [← hk]
      exact Fin.le_def.mp t.property
    have he : (C.padRounds P).logicalHistory t.val.val (fun _ => 0) = f := by
      unfold f ArrangedCircuit.logicalHistory
      rw [ArrangedCircuit.padded_prefix_eq, C.terminal_prefix _ ht]
    change (↑(‖stateVector (geometryAcceptVector k η)‖⁻¹) : ℂ) * geometrySlice t.val η x = a * f x
    rw [geometry_history_slice, he]
    simp only [a, geometryUniformClock, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hNorm := geometry_postselect_normalized k η hp
  change (∑ b : AcceptedBasis k, Complex.normSq (geometryPostselect k η b)) = 1 at hNorm
  rw [Fintype.sum_prod_type_right] at hNorm
  change (∑ t : LateTimes k, ∑ x : CompBasis n, Complex.normSq (geometryPostselect k η (x, t))) = 1 at hNorm
  have hTerm (t : LateTimes k) :
      (∑ x : CompBasis n, Complex.normSq (geometryPostselect k η (x, t))) = Complex.normSq a := by
    simp only [ha, Complex.normSq_mul]
    rw [← Finset.mul_sum, hf, mul_one]
  simp_rw [hTerm] at hNorm
  ext x y
  change (∑ t : LateTimes k, ketDensity (geometryPostselect k η) (x, t) (y, t)) = f x * star (f y)
  calc
    _ = ∑ _ : LateTimes k, (Complex.normSq a : ℂ) * (f x * star (f y)) := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [ketDensity, ha, star_mul, Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
      ring
    _ = _ := by rw [← Finset.sum_mul, ← Complex.ofReal_sum, hNorm, Complex.ofReal_one, one_mul]

/-- The conditional density is invariant under a physical global phase. -/
theorem geometry_outcome_phase {n R : ℕ} (k : Fin (clockLength n R + 1)) (ψ : Vector (Basis n R))
    (z : ℂ) (hz : Complex.normSq z = 1) :
    geometryOutcome k (z • ψ) = geometryOutcome k ψ := by
  unfold geometryOutcome
  rw [geometry_postselect_phase k ψ z hz]
  congr 1
  ext x y
  simp only [ketDensity, Pi.smul_apply, smul_eq_mul, star_mul]
  have he : star z * z = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hz, Complex.ofReal_one]
  calc
    _ = (star z * z) * (geometryPostselect k ψ x * star (geometryPostselect k ψ y)) := by ring
    _ = _ := by rw [he, one_mul]

/-- The trace-distance error of the decoded output is bounded by the conditional vector error. -/
theorem geometry_outcome_close {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (u v : Vector (I × C)) (hu : IsNormalized u) (hv : IsNormalized v)
    (f : Vector I) (hf : partialTrace (ketDensity v) = ketDensity f) (ε : ℝ)
    (he : l2Dist u v ≤ ε) : StateClose (partialTrace (ketDensity u)) f ε := by
  let U := ketDensity u
  let V := ketDensity v
  have hHerm (w : Vector (I × C)) : (ketDensity w).IsHermitian :=
    (Matrix.posSemidef_vecMulVec_self_star w).isHermitian
  have hUV : (U - V).IsHermitian := (hHerm u).sub (hHerm v)
  have hd : partialTrace U - partialTrace V = Matrix.traceRight (U - V) := by
    ext i j
    change (∑ c : C, U (i, c) (j, c)) - (∑ c : C, V (i, c) (j, c)) =
      ∑ c : C, (U (i, c) (j, c) - V (i, c) (j, c))
    rw [Finset.sum_sub_distrib]
  have hTrace := traceRight_hermitian_trace_contraction (U - V) hUV
  have hSplit : U - V = Matrix.vecMulVec (u - v) (star u) + Matrix.vecMulVec v (star (u - v)) := by
    ext i j
    simp only [U, V, ketDensity, Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      Pi.sub_apply, Pi.star_apply, star_sub]
    ring
  have hL2 : (U - V).traceNorm ≤ 2 * l2Dist u v := by
    unfold IsNormalized normSq at hu hv
    rw [hSplit]
    apply (Matrix.traceNorm_add_le _ _).trans
    rw [traceNorm_rankOne_eq, traceNorm_rankOne_eq, hu, hv, mul_one, one_mul]
    unfold l2Dist normSq
    linarith
  have h : (partialTrace U - ketDensity f).IsHermitian := by
    rw [← hf, hd]
    exact hUV.traceRight
  refine ⟨h, ?_⟩
  have hEq : Qatlib.Papers.AdiabEquiv04.MainResults.Model.traceNorm (partialTrace U - ketDensity f) h =
      (partialTrace U - ketDensity f).traceNorm := by
    unfold Qatlib.Papers.AdiabEquiv04.MainResults.Model.traceNorm
    rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues h]
    exact (Fintype.sum_equiv (eigIdx I) _ _ (fun _ => rfl)).symm
  change (1 / 2 : ℝ) * Qatlib.Papers.AdiabEquiv04.MainResults.Model.traceNorm
    (partialTrace U - ketDensity f) h ≤ ε
  rw [hEq, ← hf, hd]
  linarith

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
