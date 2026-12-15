/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QsampleCoup25.MainResults.QuantizedCoupling
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ChannelStructureKraus

/-!
# Kraus operators of a shared-seed coupling

The shared seed in [TemmeWocjanQsample25], Lemma 10, couples deterministic
updates of both copies of a finite chain. Its transition sum gives the
seed-indexed Kraus operators in equations (54)–(57). The complex-linear map
defined by those operators extends the real matricization and is completely
positive. Trace preservation is a separate stationary-chain condition.

[Fixed preprint](https://arxiv.org/html/2504.02651v2#S3.SS1)
-/

@[expose] public section

open Finset
open Qatlib.Papers.QsampleCoup25.MainResults
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace

namespace Qatlib.Papers.QsampleCoup25.MainResults

variable {R Ω : Type*} [Fintype R] [Fintype Ω] [DecidableEq Ω]

/-- The joint transition matrix for a single seed applied to both coordinates. -/
def grandTransition (w : R → ℝ) (update : R → Ω → Ω) : Matrix (Ω × Ω) (Ω × Ω) ℝ :=
  fun p q ↦ ∑ r, if update r q.1 = p.1 ∧ update r q.2 = p.2 then w r else 0

/-- The real coefficients of the seed-indexed Kraus operator of equation (57). -/
noncomputable def grandKraus (w : R → ℝ) (π : Ω → ℝ) (update : R → Ω → Ω)
    (r : R) : Matrix Ω Ω ℝ :=
  fun x a ↦ if update r x = a then Real.sqrt (w r) * Real.sqrt (π x) * (Real.sqrt (π a))⁻¹ else 0

/-- Taking the adjoint matricization of the shared update gives a weighted sum
of deterministic pulls of the rescaled input matrix. -/
theorem grand_coupling_apply (w : R → ℝ) (π : Ω → ℝ) (update : R → Ω → Ω)
    (M : Matrix Ω Ω ℝ) (x y : Ω) :
    qCoup π (grandTransition w update) M x y =
      ∑ r, Real.sqrt (π x) *
        (w r * ((Real.sqrt (π (update r x)))⁻¹ * M (update r x) (update r y) *
          (Real.sqrt (π (update r y)))⁻¹)) * Real.sqrt (π y) := by
  let term (a b : Ω) (r : R) :=
    Real.sqrt (π x) *
      ((if update r x = a ∧ update r y = b then w r else 0) *
        ((Real.sqrt (π a))⁻¹ * M a b * (Real.sqrt (π b))⁻¹)) * Real.sqrt (π y)
  calc
    _ = ∑ a, ∑ b, ∑ r, term a b r := by
      simp only [qCoup, cStarTr, grandTransition, term, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ a, ∑ r, ∑ b, term a b r := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ r, ∑ a, ∑ b, term a b r := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hInner (a : Ω) :
          (∑ b, term a b r) = if update r x = a then Real.sqrt (π x) *
            (w r * ((Real.sqrt (π a))⁻¹ * M a (update r y) * (Real.sqrt (π (update r y)))⁻¹)) *
              Real.sqrt (π y) else 0 := by
        by_cases ha : update r x = a
        · simp [term, ha, ite_mul, mul_ite]
        · simp [term, ha]
      simp_rw [hInner]
      simp

/-- The real quantized grand coupling is exactly the sum of its Kraus branches. -/
theorem grand_coupling_kraus (w : R → ℝ) (π : Ω → ℝ) (update : R → Ω → Ω)
    (hw : ∀ r, 0 ≤ w r) (M : Matrix Ω Ω ℝ) :
    qCoup π (grandTransition w update) M =
      ∑ r, grandKraus w π update r * M * (grandKraus w π update r).transpose := by
  ext x y
  rw [grand_coupling_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [Matrix.mul_apply, Matrix.transpose_apply, grandKraus, ite_mul, mul_ite]
  have hw' : Real.sqrt (w r) * Real.sqrt (w r) = w r := Real.mul_self_sqrt (hw r)
  conv_lhs => rw [← hw']
  ring

/-- The complex-linear coupling defined by the real seed-indexed Kraus operators. -/
noncomputable def grandCouplingMap {n d : ℕ} (w : Fin n → ℝ) (π : Fin d → ℝ)
    (update : Fin n → Fin d → Fin d) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  krausMap (fun r ↦ (grandKraus w π update r).map Complex.ofReal)

/-- The complex-linear Kraus map is completely positive, as in Lemma 10. -/
theorem grand_coupling_completely_positive {n d : ℕ} (w : Fin n → ℝ) (π : Fin d → ℝ)
    (update : Fin n → Fin d → Fin d) :
    CompletelyPositive (grandCouplingMap w π update) :=
  completelyPositive_of_krausForm (krausForm_krausMap _)

/-- On real input matrices the complex-linear map agrees with the original
matricization, after entrywise inclusion into the complex matrices. -/
theorem grand_coupling_map_of_real {n d : ℕ} (w : Fin n → ℝ) (π : Fin d → ℝ)
    (update : Fin n → Fin d → Fin d) (hw : ∀ r, 0 ≤ w r) (M : Matrix (Fin d) (Fin d) ℝ) :
    grandCouplingMap w π update (M.map Complex.ofReal) =
      (qCoup π (grandTransition w update) M).map Complex.ofReal := by
  rw [grandCouplingMap, krausForm_krausMap, grand_coupling_kraus w π update hw]
  ext x y
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]

end Qatlib.Papers.QsampleCoup25.MainResults
