/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.ComputationDefs
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.EigenRayleigh
public import Qatlib.Papers.AdiabEquiv04.MainResults.WireRestoreMap

@[expose] public section

/-!
# Output restoration preserves the source trace-distance guarantee

On an exactly supported circuit state, the restoration channel
returns the original pure state. On an approximate normalized
output, complete positivity and trace preservation preserve the
same trace-distance upper bound.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize

/-- The successful Kraus operator restores the matched pure vector. -/
private theorem restore_vector {n : ℕ} (table : List WirePair) (src : CompBasis n → ℂ)
    (dst : CompBasis (normalize table).1 → ℂ) (h : StateMatch table src dst) :
    restoreOp n table *ᵥ dst = src := by
  classical
  funext x
  rw [Matrix.mulVec, dotProduct]
  by_cases hx : SourceZero table x
  · let y := normalizeBasis table x
    have hy : TargetZero n table y := norm_zero table x
    rw [Finset.sum_eq_single y]
    · have he : restoreBasis table y = x := restore_norm table x hx
      have hc : dst y = src x := (h.coefficient ⟨x, hx⟩).symm
      simp [restoreOp, hy, he, hc]
    · intro v _ hv
      by_cases good : TargetZero n table v
      · have different : x ≠ restoreBasis (n := n) table v := by
          intro e
          have he := congrArg (normalizeBasis table) e
          rw [norm_restore table v good] at he
          exact hv he.symm
        simp [restoreOp, good, different]
      · simp [restoreOp, good]
    · simp
  · rw [h.sourceZero x hx]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : TargetZero n table y
    · have hr : SourceZero table (restoreBasis (n := n) table y) :=
        (restore_matches table y hy).sourceIdle
      have different : x ≠ restoreBasis (n := n) table y := fun e => hx (e.symm ▸ hr)
      simp [restoreOp, hy, different]
    · simp [restoreOp, hy]

/-- A state supported on the normalized layout has no reset outcome. -/
private theorem reset_vector {n : ℕ} (table : List WirePair) (src : CompBasis n → ℂ)
    (dst : CompBasis (normalize table).1 → ℂ) (h : StateMatch table src dst) (k : CompBasis (normalize table).1) :
    resetOp n table k *ᵥ dst = (0 : CompBasis n → ℂ) := by
  classical
  funext x
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro y _
  by_cases hgood : TargetZero n table k
  · simp [resetOp, hgood]
  · by_cases hy : y = k
    · subst y
      rw [h.targetZero k hgood, mul_zero]
    · simp [resetOp, hgood, hy]

/-- A rectangular conjugation of a ket density is the density of the
correspondingly transformed vector. -/
private theorem ket_conjugate {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (K : Matrix J I ℂ) (ψ : I → ℂ) :
    K * ketDensity ψ * Kᴴ = ketDensity (K *ᵥ ψ) := by
  change K * Matrix.vecMulVec ψ (fun i => star (ψ i)) * Kᴴ =
    Matrix.vecMulVec (K *ᵥ ψ) (fun j => star ((K *ᵥ ψ) j))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  congr 1
  funext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_mul, star_sum]

/-- The restoration channel sends the normalized pure output exactly
to the original circuit's pure output. -/
theorem restore_ket {n : ℕ} (table : List WirePair) (src : CompBasis n → ℂ)
    (dst : CompBasis (normalize table).1 → ℂ) (h : StateMatch table src dst) :
    restoreMap n table (ketDensity dst) = ketDensity src := by
  classical
  have hZero : ketDensity (0 : CompBasis n → ℂ) = 0 := by
    ext i j
    simp [ketDensity]
  have hmain : restoreOp n table * ketDensity dst * (restoreOp n table)ᴴ = ketDensity src :=
    (ket_conjugate _ _).trans (congrArg ketDensity (restore_vector table src dst h))
  have hrest (k : CompBasis (normalize table).1) :
      resetOp n table k * ketDensity dst * (resetOp n table k)ᴴ = 0 :=
    (ket_conjugate _ _).trans ((congrArg ketDensity (reset_vector table src dst h k)).trans hZero)
  unfold restoreMap MatrixMap.of_kraus
  rw [LinearMap.sum_apply, Fintype.sum_option]
  change restoreOp n table * ketDensity dst * (restoreOp n table)ᴴ +
    (∑ k, resetOp n table k * ketDensity dst * (resetOp n table k)ᴴ) = ketDensity src
  have hsum : (∑ k, resetOp n table k * ketDensity dst * (resetOp n table k)ᴴ) = 0 :=
    Finset.sum_eq_zero fun k _ => hrest k
  exact (congrArg₂ (· + ·) hmain hsum).trans (add_zero _)

/-- The source model uses half the Hermitian matrix trace norm. -/
private theorem wire_dist_eq {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (h : (A - B).IsHermitian) :
    Qatlib.Papers.AdiabEquiv04.MainResults.Model.traceDistance A B h =
      (1 / 2 : ℝ) * (A - B).traceNorm := by
  unfold Qatlib.Papers.AdiabEquiv04.MainResults.Model.traceDistance
    Qatlib.Papers.AdiabEquiv04.MainResults.Model.traceNorm
  rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues h]
  congr 1
  exact (Fintype.sum_equiv (eigIdx I) _ _ (fun _ => rfl)).symm

/-- Restoring the source layout retains an existing trace-distance
guarantee for any approximate normalized output. -/
theorem restore_close {n : ℕ} (table : List WirePair) (src : CompBasis n → ℂ)
    (dst : CompBasis (normalize table).1 → ℂ) (h : StateMatch table src dst)
    (ρ : Matrix (CompBasis (normalize table).1) (CompBasis (normalize table).1) ℂ) (ε : ℝ)
    (error : StateClose ρ dst ε) : StateClose (restoreMap n table ρ) src ε := by
  obtain ⟨herm, bound⟩ := error
  have hd : restoreMap n table (ρ - ketDensity dst) =
      restoreMap n table ρ - ketDensity src := by
    rw [map_sub, restore_ket table src dst h]
  have hp : (restoreMap n table).IsPositive := MatrixMap.of_kraus_isPositive (restoreKraus n table)
  have hout₀ : (restoreMap n table (ρ - ketDensity dst)).IsHermitian :=
    hp.IsHermitianPreserving herm
  have hout : (restoreMap n table ρ - ketDensity src).IsHermitian := hd ▸ hout₀
  refine ⟨hout, ?_⟩
  rw [wire_dist_eq] at bound ⊢
  rw [← hd]
  exact (mul_le_mul_of_nonneg_left (restore_contract n table herm) (by norm_num)).trans bound

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize
