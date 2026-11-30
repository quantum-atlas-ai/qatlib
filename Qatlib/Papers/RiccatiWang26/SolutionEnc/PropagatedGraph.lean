/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiccatiWang26.SolutionEnc.Graph.GraphRecovery

/-!
# Propagated Riccati graph projectors

[WangWangLiLiuJi2026], Theorem 3.2 and Theorem E.2 construct an oblique
projector from two invariant branches and a full-rank projected initial column.
The same factorization applies to the matrix exponential and to inverse powers.
Lemma D.3 and Corollary E.3 control the upper-row pseudoinverse in the spectral norm.

The branch projector and its spanning condition are inputs. Identifying the
propagated range with a finite Riccati graph uses the flow or recurrence separately.
See the [versioned preprint](https://arxiv.org/abs/2609.37207v1).
-/

@[expose] public section

open Matrix NormedSpace
open Qatlib.Papers.RiccatiWang26.SolutionEnc
open Qatlib.Papers.RiccatiWang26.SolutionEnc.Graph
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.RiccatiWang26.SolutionEnc

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The propagated oblique projector formula with branch projector `Π`, initial
column `R`, initializer pseudoinverse `L`, and forward and backward lifts `U`, `V`. -/
noncomputable def propagatedProjector (proj : Sq (Sum n n)) (R : Rect (Sum n n) n)
    (L : Rect n (Sum n n)) (U V : Sq (Sum n n)) : Sq (Sum n n) :=
  proj + U * (1 - proj) * R * L * V * proj

/-- A full-rank projected column spanning the selected branch yields an idempotent
with range the propagated column and kernel the complementary branch. The branch
projector may be oblique, and the lift need only be invertible and commute with it. -/
theorem propagated_projector_properties (proj U V : Sq (Sum n n))
    (R : Rect (Sum n n) n) (L : Rect n (Sum n n))
    (hproj : proj * proj = proj) (hUV : U * V = 1) (hVU : V * U = 1)
    (hcomm : Commute proj U)
    (hrank : FullColumnRank (proj * R))
    (hspan : LinearMap.range (proj * R).mulVecLin = LinearMap.range proj.mulVecLin)
    (hMP : IsMPPseudoinverse (proj * R) L) :
    let E := propagatedProjector proj R L U V
    E * E = E ∧ LinearMap.range E.mulVecLin = LinearMap.range (U * R).mulVecLin ∧
      LinearMap.ker E.mulVecLin = LinearMap.range (1 - proj).mulVecLin := by
  let A := proj * R
  have hALA : A * L * A = A := hMP.1
  have hLA : L * A = 1 := by
    apply matrix_ext_of_mulVec_eq
    intro v
    apply hrank
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hALA, one_mulVec]
  have hALproj : A * L * proj = proj := by
    apply matrix_ext_of_mulVec_eq
    intro v
    have hv : proj *ᵥ v ∈ LinearMap.range A.mulVecLin := by
      rw [hspan]
      exact ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := hv
    change A *ᵥ w = proj *ᵥ v at hw
    rw [← mulVec_mulVec, ← hw, mulVec_mulVec, hALA]
  have hVcomm : proj * V = V * proj := by
    calc
      proj * V = V * (U * proj) * V := by rw [← Matrix.mul_assoc V U proj, hVU, Matrix.one_mul]
      _ = V * proj := by rw [← hcomm.eq, Matrix.mul_assoc _ _ V, Matrix.mul_assoc proj U V, hUV, Matrix.mul_one]
  let W := U * R
  let B := L * V * proj
  have hBW : B * W = 1 := by
    calc
      B * W = L * V * (proj * U) * R := by simp only [B, W, Matrix.mul_assoc]
      _ = L * (V * U) * A := by rw [hcomm.eq]; simp only [A, Matrix.mul_assoc]
      _ = L * A := by rw [hVU, Matrix.mul_one]
      _ = 1 := hLA
  have hbranch : U * proj * R * L * V * proj = proj := by
    calc
      U * proj * R * L * V * proj = U * (A * L * (V * proj)) := by simp only [A, Matrix.mul_assoc]
      _ = U * (A * L * proj) * V := by rw [← hVcomm]; simp only [Matrix.mul_assoc]
      _ = proj := by rw [hALproj, ← hcomm.eq, Matrix.mul_assoc, hUV, Matrix.mul_one]
  let E := propagatedProjector proj R L U V
  have hE : E = W * B := by
    change proj + U * (1 - proj) * R * L * V * proj = (U * R) * (L * V * proj)
    have hcorr : U * (1 - proj) * R * L * V * proj =
        U * R * L * V * proj - U * proj * R * L * V * proj := by
      simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    calc
      _ = U * R * L * V * proj := by rw [hcorr, hbranch]; abel
      _ = _ := by simp only [Matrix.mul_assoc]
  have hEW : E * W = W := by rw [hE, Matrix.mul_assoc, hBW, Matrix.mul_one]
  have hprojE : proj * E = proj := by
    have hzero : proj * (1 - proj) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hproj, sub_self]
    calc
      proj * E = proj * proj + (proj * U) * (1 - proj) * R * L * V * proj := by
        simp only [E, propagatedProjector, mul_add, Matrix.mul_assoc]
      _ = proj := by
        rw [hproj, hcomm.eq, Matrix.mul_assoc U proj, hzero,
          Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  have hEcomp : E * (1 - proj) = 0 := by
    rw [hE, Matrix.mul_assoc]
    change W * (L * V * proj * (1 - proj)) = 0
    rw [Matrix.mul_assoc _ proj, Matrix.mul_sub, Matrix.mul_one, hproj, sub_self,
      Matrix.mul_zero, Matrix.mul_zero]
  refine ⟨?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · calc
      E * E = E * (W * B) := congrArg (E * ·) hE
      _ = E := by rw [← Matrix.mul_assoc, hEW, ← hE]
  · rintro _ ⟨v, rfl⟩
    exact ⟨B *ᵥ v, by change W *ᵥ (B *ᵥ v) = E *ᵥ v; rw [mulVec_mulVec, hE]⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨W *ᵥ v, by change E *ᵥ (W *ᵥ v) = W *ᵥ v; rw [mulVec_mulVec, hEW]⟩
  · intro v hv
    change E *ᵥ v = 0 at hv
    have hp : proj *ᵥ v = 0 := by rw [← hprojE, ← mulVec_mulVec, hv, mulVec_zero]
    exact ⟨v, by change (1 - proj) *ᵥ v = v; rw [sub_mulVec, one_mulVec, hp, sub_zero]⟩
  · rintro _ ⟨v, rfl⟩
    change E *ᵥ ((1 - proj) *ᵥ v) = 0
    rw [mulVec_mulVec, hEcomp, zero_mulVec]

/-- The continuous projector of (3.7) is idempotent with kernel the opposite
branch, and has the range of the evolved column. On the interval where the
evolved column spans the DRE solution graph, this is precisely that graph range. -/
theorem exponential_graph_projector (H proj : Sq (Sum n n)) (t : ℝ)
    (R : Rect (Sum n n) n) (L : Rect n (Sum n n)) (P : Sq n)
    (hproj : proj * proj = proj) (hcomm : Commute proj H)
    (hrank : FullColumnRank (proj * R))
    (hspan : LinearMap.range (proj * R).mulVecLin = LinearMap.range proj.mulVecLin)
    (hMP : IsMPPseudoinverse (proj * R) L)
    (hgraph : LinearMap.range (exp ((t : ℂ) • H) * R).mulVecLin =
      LinearMap.range (graph P).mulVecLin) :
    let E := propagatedProjector proj R L (exp ((t : ℂ) • H)) (exp (-((t : ℂ) • H)))
    E * E = E ∧ LinearMap.range E.mulVecLin = LinearMap.range (graph P).mulVecLin ∧
      LinearMap.ker E.mulVecLin = LinearMap.range (1 - proj).mulVecLin := by
  let X := (t : ℂ) • H
  let _ := NormedAlgebra.restrictScalars ℚ ℂ (Sq (Sum n n))
  have hUV : exp X * exp (-X) = 1 := by
    rw [← exp_add_of_commute (Commute.refl X).neg_right, add_neg_cancel, exp_zero]
  have hVU : exp (-X) * exp X = 1 := by
    rw [← exp_add_of_commute (Commute.refl X).neg_left, neg_add_cancel, exp_zero]
  rw [← hgraph]
  exact propagated_projector_properties proj _ _ R L hproj hUV hVU
    (hcomm.smul_right (t : ℂ)).exp_right hrank hspan hMP

/-- The finite-step projector of Theorem E.2 is idempotent with kernel the
interior branch and range the iterate graph when the propagated column spans it. -/
theorem power_graph_projector (S T proj : Sq (Sum n n)) (k : ℕ)
    (R : Rect (Sum n n) n) (L : Rect n (Sum n n)) (P : Sq n)
    (hproj : proj * proj = proj) (hST : S * T = 1) (hTS : T * S = 1) (hcomm : Commute proj S)
    (hrank : FullColumnRank (proj * R))
    (hspan : LinearMap.range (proj * R).mulVecLin = LinearMap.range proj.mulVecLin)
    (hMP : IsMPPseudoinverse (proj * R) L)
    (hgraph : LinearMap.range (S ^ k * R).mulVecLin = LinearMap.range (graph P).mulVecLin) :
    let E := propagatedProjector proj R L (S ^ k) (T ^ k)
    E * E = E ∧ LinearMap.range E.mulVecLin = LinearMap.range (graph P).mulVecLin ∧
      LinearMap.ker E.mulVecLin = LinearMap.range (1 - proj).mulVecLin := by
  rw [← hgraph]
  exact propagated_projector_properties proj _ _ R L hproj
    (pow_mul_pow_of_mul_eq_one S T hST hTS k) (pow_mul_pow_of_mul_eq_one T S hTS hST k)
    (hcomm.pow_right k) hrank hspan hMP

/-- The spectral-norm estimate in Lemma F.1 is uniform over the propagation
parameter. Opposite-branch forward decay and selected-branch backward decay
therefore multiply, with one constant determined by the initialization. -/
theorem propagated_projector_error_bound {ι : Type*} (proj : Sq (Sum n n))
    (R : Rect (Sum n n) n) (L : Rect n (Sum n n)) (U V : ι → Sq (Sum n n))
    (a b : ι → ℝ) (C D : ℝ)
    (ha : ∀ i, ‖U i * (1 - proj)‖ ≤ C * a i)
    (hb : ∀ i, ‖V i * proj‖ ≤ D * b i) :
    ∀ i, ‖propagatedProjector proj R L (U i) (V i) - proj‖ ≤
      (C * D * ‖R‖ * ‖L‖) * (a i * b i) := by
  intro i
  rw [propagatedProjector, add_comm proj, add_sub_cancel_right]
  calc
    ‖U i * (1 - proj) * R * L * V i * proj‖ =
        ‖((U i * (1 - proj)) * R * L) * (V i * proj)‖ := by rw [Matrix.mul_assoc _ (V i) proj]
    _ ≤ ‖U i * (1 - proj) * R * L‖ * ‖V i * proj‖ := l2_opNorm_mul _ _
    _ ≤ (‖U i * (1 - proj)‖ * ‖R‖ * ‖L‖) * ‖V i * proj‖ := by
      exact mul_le_mul_of_nonneg_right
        ((l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg L))) (norm_nonneg _)
    _ ≤ (C * a i * ‖R‖ * ‖L‖) * (D * b i) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ha i) (norm_nonneg R)) (norm_nonneg L))
        (hb i) (norm_nonneg _) (mul_nonneg (mul_nonneg ((norm_nonneg _).trans (ha i))
          (norm_nonneg R)) (norm_nonneg L))
    _ = _ := by ring

/-- Lemma D.3 and Corollary E.3, including the spectral-norm bound: an
idempotent with graph range recovers the slope from its upper and lower rows.
The Moore–Penrose inverse of the upper row has norm at most `√(1 + ‖P‖²)`. -/
theorem graph_projector_recovery_norm (P : Sq n) (E : Sq (Sum n n))
    (L : Rect (Sum n n) n) (hE : E * E = E)
    (hgraph : LinearMap.range E.mulVecLin = LinearMap.range (graph P).mulVecLin)
    (hMP : IsMPPseudoinverse ((E1 n)ᴴ * E) L) :
    ((E1 n)ᴴ * E) * graph P = 1 ∧ (E2 n)ᴴ * E = P * ((E1 n)ᴴ * E) ∧
      P = ((E2 n)ᴴ * E) * L ∧ FullRowRank ((E1 n)ᴴ * E) ∧
      ‖L‖ ≤ Real.sqrt (1 + ‖P‖ ^ 2) := by
  have hfix : E * graph P = graph P := by
    apply matrix_ext_of_mulVec_eq
    intro v
    have hv : graph P *ᵥ v ∈ LinearMap.range E.mulVecLin := by rw [hgraph]; exact ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := hv
    change E *ᵥ w = graph P *ᵥ v at hw
    rw [← mulVec_mulVec, ← hw, mulVec_mulVec, hE]
  have hact (v : Sum n n → ℂ) : E *ᵥ v = graph P *ᵥ ((E1 n)ᴴ *ᵥ (E *ᵥ v)) := by
    have hv : E *ᵥ v ∈ LinearMap.range (graph P).mulVecLin := by rw [← hgraph]; exact ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := hv
    change graph P *ᵥ w = E *ᵥ v at hw
    rw [← hw, mulVec_mulVec _ (E1 n)ᴴ, E1_adj_mul_graph, one_mulVec]
  obtain ⟨hupper, hlower, hrecover, hrank⟩ :=
    lemma_D_3_upper_block_inverse_bound P E L hE hfix hact hMP
  let A := (E1 n)ᴴ * E
  let K := L * A
  have hK : K * K = K := by
    change (L * A) * (L * A) = L * A
    rw [← Matrix.mul_assoc, hMP.2.1]
  have hKnorm : ‖K‖ ≤ 1 := by
    have h := l2_opNorm_conjTranspose_mul_self K
    have hself : Kᴴ = K := hMP.2.2.2
    rw [hself, hK] at h
    by_contra! hn
    have hlt := mul_lt_mul_of_pos_right hn (zero_lt_one.trans hn)
    rw [one_mul, ← h] at hlt
    exact (lt_irrefl _ hlt)
  have hL : L = K * graph P := by
    change L = (L * ((E1 n)ᴴ * E)) * graph P
    rw [Matrix.mul_assoc, hupper, Matrix.mul_one]
  have hgram : (graph P)ᴴ * graph P = 1 + Pᴴ * P := by
    ext i j
    simp [graph, blockCol, mul_apply, conjTranspose_apply, Fintype.sum_sum_type, one_apply, eq_comm]
  have hgraphNorm : ‖graph P‖ ≤ Real.sqrt (1 + ‖P‖ ^ 2) := by
    have h := l2_opNorm_conjTranspose_mul_self (graph P)
    rw [hgram] at h
    have hOne : ‖(1 : Sq n)‖ ≤ 1 := by
      rw [← diagonal_one, l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
    have hsq : ‖graph P‖ * ‖graph P‖ ≤ 1 + ‖P‖ ^ 2 := by
      rw [← h, pow_two, ← l2_opNorm_conjTranspose_mul_self]
      exact (norm_add_le _ _).trans (add_le_add_left hOne _)
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (by simpa only [pow_two] using hsq)
  refine ⟨hupper, hlower, hrecover, hrank, ?_⟩
  calc
    ‖L‖ = ‖K * graph P‖ := congrArg norm hL
    _ ≤ ‖K‖ * ‖graph P‖ := l2_opNorm_mul _ _
    _ ≤ ‖graph P‖ := by simpa using mul_le_mul_of_nonneg_right hKnorm (norm_nonneg (graph P))
    _ ≤ _ := hgraphNorm

end Qatlib.Papers.RiccatiWang26.SolutionEnc
