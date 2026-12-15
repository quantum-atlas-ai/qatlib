/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.StateDynamics.DensityImagFlow.ProjectiveMaps.NormalizedTargetPrecision
public import Qatlib.Concepts.Linear.Access.BlockEncoding.EncodingCore.CoordinateFiber
public import Qatlib.Concepts.Circuit.Measurement.MbqcFlow.FlowDecision.QuantumGibbs
import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.ResetDiscard.ObliviousAmplitudeAmplification
import Qatlib.Concepts.Execution.Programs.Execution.WorkspaceCP.ProjectedUnitaryEncoding
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polar alignment from a two-level successful corner

The two forward workspace calls and one inverse call produce a cubic
corner. For a saturated strong sector and a suitable weak phase, a
right-sector correction makes the successful corner unitary.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Concepts.FrameEncoding.SharedAncilla

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.ResetDiscard
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.ReferenceError.DensityToRaw
open Qatlib.Foundations.PureStateMath

/-- Multiply the range of a workspace projection by the chosen phase. -/
@[expose] public def polarWorkspacePhase {W : Type} [DecidableEq W]
    (P : Matrix W W ℂ) (z : ℂ) : Matrix W W ℂ :=
  1 + (z - 1) • P

/-- The exact workspace word uses the supplied unitary twice and its
adjoint once. The two other operations are selective workspace phases. -/
@[expose] public def polarThreePassWord {W : Type} [Fintype W] [DecidableEq W]
    (U P : Matrix W W ℂ) (α β : ℂ) : Matrix W W ℂ :=
  U * polarWorkspacePhase P α * Uᴴ * polarWorkspacePhase P β * U

/-- A selective phase on an orthogonal projection is unitary. -/
public theorem polar_workspace_phase_unitary {W : Type} [Fintype W] [DecidableEq W]
    (P : Matrix W W ℂ) (hP : Pᴴ = P) (hPP : P * P = P)
    (z : ℂ) (hz : star z * z = 1) :
    polarWorkspacePhase P z ∈ Matrix.unitaryGroup W ℂ := by
  have hCoeff : star (z - 1) + (z - 1) + star (z - 1) * (z - 1) = 0 := by
    rw [star_sub, star_one]
    calc
      _ = star z * z - 1 := by ring
      _ = 0 := by rw [hz, sub_self]
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose]
  simp only [polarWorkspacePhase, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, hP]
  calc
    _ = (1 : Matrix W W ℂ) +
        (star (z - 1) + (z - 1) + star (z - 1) * (z - 1)) • P := by
      let c := z - 1
      change (1 + star c • P) * (1 + c • P) =
        1 + (star c + c + star c * c) • P
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul,
        Matrix.smul_mul, hPP, smul_add, smul_smul, mul_comm c (star c)]
      module
    _ = _ := by rw [hCoeff, zero_smul, add_zero]

private theorem polar_workspace_projection {W I : Type} [Fintype W] [Fintype I]
    [DecidableEq I] (E : Matrix W I ℂ) (hE : Eᴴ * E = 1) :
    (E * Eᴴ)ᴴ = E * Eᴴ ∧ (E * Eᴴ) * (E * Eᴴ) = E * Eᴴ := by
  refine ⟨by simp [Matrix.conjTranspose_mul], ?_⟩
  rw [Matrix.mul_assoc E Eᴴ (E * Eᴴ), ← Matrix.mul_assoc Eᴴ E Eᴴ, hE,
    Matrix.one_mul]

/-- The complete workspace word is unitary, including its presently
unobserved workspace and failure sectors. -/
public theorem polar_three_pass_word_unitary {W I : Type} [Fintype W] [Fintype I]
    [DecidableEq W] [DecidableEq I]
    (E : Matrix W I ℂ) (hE : Eᴴ * E = 1) (U : Matrix W W ℂ)
    (hU : U ∈ Matrix.unitaryGroup W ℂ) (α β : ℂ)
    (hα : star α * α = 1) (hβ : star β * β = 1) :
    polarThreePassWord U (E * Eᴴ) α β ∈ Matrix.unitaryGroup W ℂ := by
  obtain ⟨hP, hPP⟩ := polar_workspace_projection E hE
  exact mul_mem (mul_mem (mul_mem (mul_mem hU
    (polar_workspace_phase_unitary (E * Eᴴ) hP hPP α hα)) (adjoint_unitary hU))
    (polar_workspace_phase_unitary (E * Eᴴ) hP hPP β hβ)) hU

private theorem expand_polar_three_pass {W : Type} [Fintype W] [DecidableEq W]
    (U P : Matrix W W ℂ) (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (α β : ℂ) :
    polarThreePassWord U P α β =
      U + (α - 1) • (U * P) + (β - 1) • (P * U) +
        ((α - 1) * (β - 1)) • (U * P * Uᴴ * P * U) := by
  let V := U * P * Uᴴ
  have hV : U * polarWorkspacePhase P α * Uᴴ = 1 + (α - 1) • V := by
    rw [polarWorkspacePhase, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      Matrix.add_mul, Matrix.smul_mul, hU']
  have hVU : V * U = U * P := by
    change U * P * Uᴴ * U = _
    rw [Matrix.mul_assoc (U * P) Uᴴ U, hU, Matrix.mul_one]
  have hExpand :
      (1 + (α - 1) • V) * (1 + (β - 1) • P) =
        1 + (α - 1) • V + (β - 1) • P + ((α - 1) * (β - 1)) • (V * P) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul,
      Matrix.smul_mul, smul_add, smul_smul, mul_comm (β - 1) (α - 1)]
    abel
  rw [polarThreePassWord, hV, polarWorkspacePhase, hExpand]
  simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  rw [hVU]

private def workspaceSandwichLinear {W I J : Type} [Fintype W]
    (L : Matrix I W ℂ) (R : Matrix W J ℂ) : Matrix W W ℂ →ₗ[ℂ] Matrix I J ℂ where
  toFun X := L * X * R
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    change L * (c • X) * R = c • (L * X * R)
    rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Compression of the actual three-call word gives the cubic corner on
the same success flag as the original supplied unitary. -/
public theorem polar_three_pass_corner {W I : Type} [Fintype W] [Fintype I]
    [DecidableEq W] [DecidableEq I]
    (E : Matrix W I ℂ) (hE : Eᴴ * E = 1) (U : Matrix W W ℂ)
    (hU : U ∈ Matrix.unitaryGroup W ℂ) (α β : ℂ) :
    let K := Eᴴ * U * E
    Eᴴ * polarThreePassWord U (E * Eᴴ) α β * E =
      (α + β - 1) • K + ((α - 1) * (β - 1)) • (K * Kᴴ * K) := by
  intro K
  have hUin : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hUout : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hL : Eᴴ * (U * (E * Eᴴ)) * E = K := by
    simp only [K, Matrix.mul_assoc, hE, Matrix.mul_one]
  have hR : Eᴴ * ((E * Eᴴ) * U) * E = K := by
    calc
      _ = (Eᴴ * E) * (Eᴴ * U * E) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hE, Matrix.one_mul]
  have hCube : Eᴴ * (U * (E * Eᴴ) * Uᴴ * (E * Eᴴ) * U) * E = K * Kᴴ * K := by
    simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  let F := workspaceSandwichLinear Eᴴ E
  change F (polarThreePassWord U (E * Eᴴ) α β) = _
  rw [expand_polar_three_pass U (E * Eᴴ) hUin hUout α β]
  simp only [map_add, map_smul]
  change K + (α - 1) • (Eᴴ * (U * (E * Eᴴ)) * E) +
    (β - 1) • (Eᴴ * ((E * Eᴴ) * U) * E) +
    ((α - 1) * (β - 1)) • (Eᴴ * (U * (E * Eᴴ) * Uᴴ * (E * Eᴴ) * U) * E) = _
  rw [hL, hR, hCube]
  module

/-- The discarded workspace component has an affine response in the
squared singular value. The original discarded component is its only
workspace factor. -/
public theorem polar_three_pass_leakage {W I : Type} [Fintype W] [Fintype I]
    [DecidableEq W] [DecidableEq I]
    (E : Matrix W I ℂ) (hE : Eᴴ * E = 1) (U : Matrix W W ℂ)
    (hU : U ∈ Matrix.unitaryGroup W ℂ) (α β : ℂ) :
    let P := E * Eᴴ
    let K := Eᴴ * U * E
    let B := (1 - P) * U * E
    (1 - P) * polarThreePassWord U P α β * E =
      B * (α • (1 : Matrix I I ℂ) +
        ((α - 1) * (β - 1)) • (Kᴴ * K)) := by
  intro P K B
  have hUin : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hUout : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hPP : P * P = P := (polar_workspace_projection E hE).2
  have hPE : P * E = E := by simp only [P, Matrix.mul_assoc, hE, Matrix.mul_one]
  have hLeft : (1 - P) * (U * P) * E = B := by
    simp only [B, Matrix.mul_assoc, hPE]
  have hRight : (1 - P) * (P * U) * E = 0 := by
    rw [← Matrix.mul_assoc (1 - P) P U, Matrix.sub_mul, Matrix.one_mul, hPP,
      sub_self, Matrix.zero_mul, Matrix.zero_mul]
  have hCube : (1 - P) * (U * P * Uᴴ * P * U) * E = B * (Kᴴ * K) := by
    simp only [B, P, K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  let F := workspaceSandwichLinear (1 - P) E
  change F (polarThreePassWord U P α β) = _
  rw [expand_polar_three_pass U P hUin hUout α β]
  simp only [map_add, map_smul]
  change B + (α - 1) • ((1 - P) * (U * P) * E) +
    (β - 1) • ((1 - P) * (P * U) * E) +
    ((α - 1) * (β - 1)) • ((1 - P) * (U * P * Uᴴ * P * U) * E) = _
  rw [hLeft, hRight, hCube]
  simp only [smul_zero, add_zero, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  module

/-- Two distinct squared singular values cannot both have zero affine
leakage coefficient in one three-call word with a nonzero phase. -/
public theorem polar_three_pass_two_distinct_roots_impossible
    (α β x y : ℂ) (hα : α ≠ 0) (hxy : x ≠ y)
    (hx : α + (α - 1) * (β - 1) * x = 0)
    (hy : α + (α - 1) * (β - 1) * y = 0) : False := by
  have hd : ((α - 1) * (β - 1)) * (x - y) = 0 := by
    calc
      _ = (α + (α - 1) * (β - 1) * x) -
          (α + (α - 1) * (β - 1) * y) := by ring
      _ = _ := by rw [hx, hy, sub_zero]
  have h0 := (mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr hxy)
  rw [h0, zero_mul, add_zero] at hx
  exact hα hx

/-- On a single singular sector, the matching phase removes all workspace
leakage even if another sector uses a different phase. This identity is
before erasing any coherent sector label. -/
public theorem polar_three_pass_matching_sector {W I : Type} [Fintype W] [Fintype I]
    [DecidableEq W] [DecidableEq I]
    (E : Matrix W I ℂ) (hE : Eᴴ * E = 1) (U : Matrix W W ℂ)
    (hU : U ∈ Matrix.unitaryGroup W ℂ) (T : Matrix I I ℂ) (s : ℝ) (α : ℂ)
    (hWeak : α + (α - 1) ^ 2 * (s : ℂ) ^ 2 = 0) :
    let P := E * Eᴴ
    let K := Eᴴ * U * E
    let A := polarThreePassWord U P α α
    (Kᴴ * K) * T = ((s : ℂ) ^ 2) • T →
    A * E * T = (α - 1) • (E * (K * T)) := by
  intro P K A hK
  let B := (1 - P) * U * E
  have hLeak : (1 - P) * A * E =
      B * (α • (1 : Matrix I I ℂ) + ((α - 1) * (α - 1)) • (Kᴴ * K)) :=
    polar_three_pass_leakage E hE U hU α α
  have hL0 : (1 - P) * A * E * T = 0 := by
    rw [hLeak, Matrix.mul_assoc B, Matrix.add_mul, smul_mul_assoc, Matrix.one_mul,
      smul_mul_assoc, hK, smul_smul, ← add_smul]
    rw [← pow_two (α - 1), hWeak, zero_smul, Matrix.mul_zero]
  have hCorner : Eᴴ * A * E =
      (α + α - 1) • K + ((α - 1) * (α - 1)) • (K * Kᴴ * K) :=
    polar_three_pass_corner E hE U hU α α
  have hCube : (K * Kᴴ * K) * T = K * ((Kᴴ * K) * T) := by
    simp only [Matrix.mul_assoc]
  have hC : (Eᴴ * A * E) * T = (α - 1) • (K * T) := by
    rw [hCorner, Matrix.add_mul, smul_mul_assoc, smul_mul_assoc, hCube, hK,
      mul_smul_comm, smul_smul, ← add_smul]
    have hcoef : (α + α - 1) + ((α - 1) * (α - 1)) * (s : ℂ) ^ 2 = α - 1 := by
      calc
        _ = α - 1 + (α + (α - 1) ^ 2 * (s : ℂ) ^ 2) := by ring
        _ = _ := by rw [hWeak, add_zero]
    rw [hcoef]
  have hKeep : A * E * T = P * (A * E * T) := by
    apply sub_eq_zero.mp
    calc
      _ = (1 - P) * A * E * T := by
        simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = 0 := hL0
  calc
    _ = P * (A * E * T) := hKeep
    _ = E * ((Eᴴ * A * E) * T) := by simp only [P, Matrix.mul_assoc]
    _ = E * ((α - 1) • (K * T)) := congrArg (fun X : Matrix I I ℂ => E * X) hC
    _ = _ := Matrix.mul_smul E (α - 1) (K * T)

/-- A right-sector operator with separately supplied coefficients. -/
@[expose] public def polarSectorWeights {d : ℕ} (P Q : Operator d) (x y : ℂ) : Operator d :=
  x • P + y • Q

private theorem polar_sector_weights_mul {d : ℕ} (P Q : Operator d)
    (hPP : P * P = P) (hQQ : Q * Q = Q) (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (a b c e : ℂ) :
    polarSectorWeights P Q a b * polarSectorWeights P Q c e =
      polarSectorWeights P Q (a * c) (b * e) := by
  simp only [polarSectorWeights, Matrix.mul_add, Matrix.add_mul, smul_mul_assoc,
    mul_smul_comm, smul_smul, hPP, hQQ, hPQ, hQP, smul_zero, add_zero, zero_add,
    mul_comm c a, mul_comm e b]

private theorem weak_phase_norm {s : ℝ} {z : ℂ} (hz : star z * z = 1)
    (hWeak : z + (z - 1) ^ 2 * (s : ℂ) ^ 2 = 0) :
    star ((s : ℂ) * (z - 1)) * ((s : ℂ) * (z - 1)) = 1 := by
  have hz' : (1 - star z) * (z - 1) = (z - 1) ^ 2 * star z := by
    calc
      _ = (z - 1) ^ 2 * star z + (z - 1) * (1 - star z * z) := by ring
      _ = _ := by rw [hz, sub_self, mul_zero, add_zero]
  have hW : (z - 1) ^ 2 * (s : ℂ) ^ 2 = -z := eq_neg_of_add_eq_zero_left
    (by simpa only [add_comm] using hWeak)
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, map_sub, map_one]
  change ((star z - 1) * (s : ℂ)) * ((s : ℂ) * (z - 1)) = 1
  calc
    _ = -((1 - star z) * (z - 1)) * (s : ℂ) ^ 2 := by ring
    _ = -star z * ((z - 1) ^ 2 * (s : ℂ) ^ 2) := by rw [hz']; ring
    _ = _ := by rw [hW, neg_mul_neg, hz]

private theorem polar_sector_cubic {d : ℕ} (P Q V : Operator d)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q)
    (hPP : P * P = P) (hQQ : Q * Q = Q) (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (hV : Vᴴ * V = 1) (s : ℝ) (a b : ℂ) :
    let K := V * polarSectorWeights P Q 1 s
    a • K + b • (K * Kᴴ * K) =
      V * polarSectorWeights P Q (a + b) (a * (s : ℂ) + b * (s : ℂ) ^ 3) := by
  intro K
  let D := polarSectorWeights P Q 1 s
  let D3 := polarSectorWeights P Q 1 ((s : ℂ) ^ 3)
  have hDH : Dᴴ = D := by
    simp only [D, polarSectorWeights, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      star_one, Complex.star_def, Complex.conj_ofReal, hP, hQ]
  have hD3 : D * D * D = D3 := by
    simp only [D, D3, polar_sector_weights_mul P Q hPP hQQ hPQ hQP,
      pow_succ, pow_zero, one_mul, mul_one]
  have hK3 : K * Kᴴ * K = V * D3 := by
    change (V * D) * (V * D)ᴴ * (V * D) = _
    rw [Matrix.conjTranspose_mul, hDH]
    calc
      _ = V * (D * D * (Vᴴ * V) * D) := by noncomm_ring
      _ = _ := by rw [hV, Matrix.mul_one, hD3]
  change a • (V * D) + b • (K * Kᴴ * K) = _
  rw [hK3]
  calc
    _ = V * (a • D + b • D3) := by rw [Matrix.mul_add, mul_smul_comm, mul_smul_comm]
    _ = _ := by
      congr 1
      apply Matrix.ext
      intro i j
      simp only [D, D3, polarSectorWeights, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring

/-- Remove the known high and low phases of the amplified corner using a
single operator on the right spectral sectors. -/
@[expose] public def polarRightCorrection {d : ℕ} (P Q : Operator d) (s : ℝ)
    (α : ℂ) : Operator d :=
  polarSectorWeights P Q (star (α ^ 2)) (star ((s : ℂ) * (α - 1)))

/-- A unit weak phase certificate makes the payload correction unitary. -/
public theorem polar_right_correction_unitary {d : ℕ} (P Q : Operator d)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q)
    (hPP : P * P = P) (hQQ : Q * Q = Q) (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (hSum : P + Q = 1) (s : ℝ) (α : ℂ)
    (hα : star α * α = 1)
    (hWeak : α + (α - 1) ^ 2 * (s : ℂ) ^ 2 = 0) :
    polarRightCorrection P Q s α ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  have hStrong : star (α ^ 2) * α ^ 2 = 1 := by
    rw [star_pow, ← mul_pow, hα, one_pow]
  have hSmall := weak_phase_norm hα hWeak
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose]
  have hAdj : (polarRightCorrection P Q s α)ᴴ =
      polarSectorWeights P Q (α ^ 2) ((s : ℂ) * (α - 1)) := by
    simp only [polarRightCorrection, polarSectorWeights, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_add, star_star, hP, hQ]
  rw [hAdj, polarRightCorrection, polar_sector_weights_mul P Q hPP hQQ hPQ hQP,
    mul_comm (α ^ 2) (star (α ^ 2)),
    mul_comm ((s : ℂ) * (α - 1)) (star ((s : ℂ) * (α - 1))), hStrong, hSmall]
  simpa only [polarSectorWeights, one_smul] using hSum

/-- With the strong singular value saturated, the two workspace phases
and the right-sector correction implement the polar unitary in the
actual successful corner. -/
public theorem polar_three_pass_corrected_corner {W : Type} [Fintype W] [DecidableEq W]
    {d : ℕ} (E : Matrix W (Fin d) ℂ) (hE : Eᴴ * E = 1)
    (U : Matrix W W ℂ) (hU : U ∈ Matrix.unitaryGroup W ℂ) (P Q V : Operator d)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q)
    (hPP : P * P = P) (hQQ : Q * Q = Q) (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (hSum : P + Q = 1) (hV : Vᴴ * V = 1) (s : ℝ) (α : ℂ)
    (hα : star α * α = 1) (hWeak : α + (α - 1) ^ 2 * (s : ℂ) ^ 2 = 0)
    (hK : Eᴴ * U * E = V * polarSectorWeights P Q 1 s) :
    (Eᴴ * polarThreePassWord U (E * Eᴴ) α α * E) *
        polarRightCorrection P Q s α = V := by
  have hResponse := polar_three_pass_corner E hE U hU α α
  change Eᴴ * polarThreePassWord U (E * Eᴴ) α α * E =
    (α + α - 1) • (Eᴴ * U * E) +
      ((α - 1) * (α - 1)) • ((Eᴴ * U * E) * (Eᴴ * U * E)ᴴ * (Eᴴ * U * E)) at hResponse
  rw [hK, polar_sector_cubic P Q V hP hQ hPP hQQ hPQ hQP hV] at hResponse
  have hHigh : (α + α - 1) + (α - 1) * (α - 1) = α ^ 2 := by ring
  have hLow : (α + α - 1) * (s : ℂ) + ((α - 1) * (α - 1)) * (s : ℂ) ^ 3 =
      (s : ℂ) * (α - 1) := by
    calc
      _ = (s : ℂ) * (α - 1) + (s : ℂ) * (α + (α - 1) ^ 2 * (s : ℂ) ^ 2) := by ring
      _ = _ := by rw [hWeak, mul_zero, add_zero]
  have hStrong : star (α ^ 2) * α ^ 2 = 1 := by
    rw [star_pow, ← mul_pow, hα, one_pow]
  have hSmall := weak_phase_norm hα hWeak
  rw [hResponse, hHigh, hLow, Matrix.mul_assoc, polarRightCorrection,
    polar_sector_weights_mul P Q hPP hQQ hPQ hQP, mul_comm (α ^ 2) (star (α ^ 2)),
    mul_comm ((s : ℂ) * (α - 1)) (star ((s : ℂ) * (α - 1))), hStrong, hSmall]
  simp only [polarSectorWeights, one_smul, hSum, Matrix.mul_one]

private theorem polar_word_preserves_clean {W I : Type} [Fintype W] [Fintype I]
    [DecidableEq W] [DecidableEq I]
    (E : Matrix W I ℂ) (hE : Eᴴ * E = 1) (U : Matrix W W ℂ)
    (hU : U ∈ Matrix.unitaryGroup W ℂ) (R V : Matrix I I ℂ)
    (hR : R ∈ Matrix.unitaryGroup I ℂ) (hV : Vᴴ * V = 1)
    (hAlign : (Eᴴ * U * E) * R = V) :
    (U * E) * R = E * V := by
  let P := E * Eᴴ
  let K := Eᴴ * U * E
  obtain ⟨hPh, hPP⟩ := polar_workspace_projection E hE
  have hP : IsStarProjection P := ⟨hPP, hPh⟩
  have hRR : R * Rᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hR
  have hVK : K = V * Rᴴ := by
    change K * R = V at hAlign
    rw [← hAlign, Matrix.mul_assoc K R Rᴴ, hRR, Matrix.mul_one]
  have hK : Kᴴ * K = 1 := by
    rw [hVK, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = R * (Vᴴ * V) * Rᴴ := by noncomm_ring
      _ = _ := by rw [hV, Matrix.mul_one, hRR]
  have hComp : P * U * P = E * K * Eᴴ := by
    simp only [P, K, Matrix.mul_assoc]
  have hGram : (P * U * P)ᴴ * (P * U * P) = P := by
    rw [hComp, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc
      _ = E * (Kᴴ * ((Eᴴ * E) * K)) * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = P := by rw [hE, Matrix.one_mul, hK, Matrix.mul_one]
  have hKeep := unitary_preserves_projector_of_compressed_isometry P U hP hU hGram
  have hPE : P * E = E := by
    simp only [P, Matrix.mul_assoc, hE, Matrix.mul_one]
  have hLift : U * E = E * K := by
    calc
      _ = (U * P) * E := by rw [Matrix.mul_assoc, hPE]
      _ = _ := by rw [hKeep, hComp, Matrix.mul_assoc (E * K) Eᴴ E, hE, Matrix.mul_one]
  rw [hLift, Matrix.mul_assoc, hAlign]

/-- The same alignment is the literal accepting branch of the measured
workspace, composed with the paid payload correction. -/
public theorem polar_readout_alignment {n m : ℕ}
    (U : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ) (a : Fin m)
    (P Q V : Operator n) (hP : Pᴴ = P) (hQ : Qᴴ = Q)
    (hPP : P * P = P) (hQQ : Q * Q = Q) (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (hSum : P + Q = 1) (hV : Vᴴ * V = 1)
    (s : ℝ) (α : ℂ) (hα : star α * α = 1)
    (hWeak : α + (α - 1) ^ 2 * (s : ℂ) ^ 2 = 0)
    (hK : readoutKraus U a a = V * polarSectorWeights P Q 1 s) :
    let E := encodingFiber (I := Fin n) a
    let W := polarThreePassWord U (E * Eᴴ) α α
    let hW := polar_three_pass_word_unitary E (encodingFiber_isIsometry a) U hU α α hα hα
    let R := polarRightCorrection P Q s α
    R ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      ((readoutInstrument W hW a).branch a).comp (conjBranch R) = conjBranch V ∧
      (W * E) * R = E * V := by
  intro E W hW R
  have encode_corner (G : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :
      Eᴴ * G * E = readoutKraus G a a := by
    apply Matrix.ext
    intro i j
    exact compress_encodingFiber_eq a G i j
  have hKE : Eᴴ * U * E = V * polarSectorWeights P Q 1 s :=
    (encode_corner U).trans hK
  have hCorr := polar_three_pass_corrected_corner E (encodingFiber_isIsometry a)
    U hU P Q V hP hQ hPP hQQ hPQ hQP hSum hV s α hα hWeak hKE
  change (Eᴴ * W * E) * R = V at hCorr
  have hRun := polar_right_correction_unitary P Q hP hQ hPP hQQ hPQ hQP hSum s α hα hWeak
  have hClean : (W * E) * R = E * V :=
    polar_word_preserves_clean E (encodingFiber_isIsometry a) W hW R V hRun hV hCorr
  rw [encode_corner W] at hCorr
  refine ⟨hRun, ?_, hClean⟩
  change (conjBranch (readoutKraus W a a)).comp (conjBranch R) = _
  rw [conjBranch_comp, hCorr]

/-- The reflection phase is an exact certificate at the weak threshold. -/
public theorem polar_half_phase_certificate :
    star (-1 : ℂ) * (-1) = 1 ∧
    (-1 : ℂ) + ((-1 : ℂ) - 1) ^ 2 * (((1 / 2 : ℝ) : ℂ) ^ 2) = 0 := by
  constructor <;> norm_num [star_neg, star_one]

end Qatlib.Concepts.FrameEncoding.SharedAncilla
