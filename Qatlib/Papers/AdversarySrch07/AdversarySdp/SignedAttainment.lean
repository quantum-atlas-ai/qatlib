/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.SignedObjective
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Attainment of the signed Toeplitz maximum

[ChildsLee2008], §4, p. 5, takes a maximum over real signed coefficients.
The image of the Toeplitz map is a finite-dimensional subspace of matrices.
Its closed unit ball is compact, and a continuous first-row functional reads
the objective. No restriction on coefficients beyond the used diagonals is needed.
-/

public section

set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

private def toeplitzLinear (n : ℕ) : (ℕ → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun := toeplitz n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def scoreLinear (n : ℕ) (hn : 0 < n) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun M := M ⟨0, hn⟩ ⟨0, hn⟩ +
    2 * ∑ i : Fin (n-1), M ⟨0, hn⟩ ⟨n-(i.val+1), by have := i.isLt; omega⟩
  map_add' A B := by simp [Matrix.add_apply, Finset.sum_add_distrib]; ring
  map_smul' t A := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

private theorem score_toeplitz {n : ℕ} (hn : 0 < n) (γ : ℕ → ℝ) :
    scoreLinear n hn (toeplitz n γ) = objective n γ := by
  have hentry (j : Fin n) : toeplitz n γ ⟨0, hn⟩ j = γ (n-j.val) := by
    simp [toeplitz]
  change toeplitz n γ _ _ + 2 * ∑ i : Fin (n-1), toeplitz n γ _ _ = _
  simp only [hentry, Nat.sub_zero, objective]
  congr 2
  rw [← Fin.sum_univ_eq_sum_range (fun i => γ (i+1))]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have hi := i.isLt
  omega

/-- The supremum of the size-n signed Toeplitz program is attained by a feasible
coefficient sequence at every positive size. -/
theorem signed_program_maximum {n : ℕ} (hn : 0 < n) :
    ∃ γ : ℕ → ℝ, ‖toeplitz n γ‖ ≤ 1 ∧ objective n γ = signedProgramValue n := by
  classical
  let S := (LinearMap.range (toeplitzLinear n) : Set (Matrix (Fin n) (Fin n) ℝ)) ∩
    Metric.closedBall 0 1
  have hc : IsCompact S := (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℝ) 1).inter_left
    (LinearMap.range (toeplitzLinear n)).closed_of_finiteDimensional
  have he : S.Nonempty := ⟨0, (LinearMap.range (toeplitzLinear n)).zero_mem, by simp⟩
  obtain ⟨M, hM, hmax⟩ := hc.exists_isMaxOn he (scoreLinear n hn).continuous_of_finiteDimensional.continuousOn
  obtain ⟨γ, hγ⟩ := hM.1
  change toeplitz n γ = M at hγ
  have hcap : ‖toeplitz n γ‖ ≤ 1 := by simpa [hγ, Metric.mem_closedBall, dist_zero_right] using hM.2
  refine ⟨γ, hcap, ?_⟩
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨γ,hcap,rfl⟩, ?_⟩
  rintro z ⟨δ, hδ, rfl⟩
  have hd : toeplitz n δ ∈ S := ⟨⟨δ,rfl⟩, by simpa [Metric.mem_closedBall] using hδ⟩
  have h := hmax hd
  change scoreLinear n hn (toeplitz n δ) ≤ scoreLinear n hn M at h
  rw [← hγ, score_toeplitz, score_toeplitz] at h
  exact h

end Qatlib.Papers.AdversarySrch07.AdversarySdp
