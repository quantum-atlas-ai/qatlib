/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.CoherentOAA.OperatorResponse
public import Qatlib.Concepts.Search.Walks.WalkSearch.RankOneSpectralSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Singular phases and reconstructed mode weights

For the Hermitian snapshot extension in
[Xue et al.](https://doi.org/10.34133/icomputing.0045), Eq. (33), a nonzero singular
pair gives two signed eigenvectors. The matrix exponential acts with the
corresponding complex phases. The mode lemmas give the finite coordinate
reconstruction and the squared mass bound of Eqs. (49)–(50) from a supplied
norm error or vector residual. A positive physical normalization scale and the
linear-combination circuit are needed to interpret this mass as a success
probability. Phase-estimation accuracy and circuit costs remain separate.
-/

@[expose] public section

namespace Qatlib.Concepts.QuantumDmd

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.CoherentSim.CoherentOAA (hermitianDilation)

variable {I J K : Type}

/-- Place the left singular component and the signed right component in the dilation space. -/
def signedSingularPair (u : I → ℂ) (v : J → ℂ) (sign : ℂ) : I ⊕ J → ℂ :=
  Sum.elim u (sign • v)

/-- The Hermitian dilation acts on a signed singular pair by its signed singular value. -/
theorem signed_singular_pair_action [Fintype I] [Fintype J]
    (X : Matrix I J ℂ) (u : I → ℂ) (v : J → ℂ) (σ : ℝ) (sign : ℂ)
    (hs : sign * sign = 1)
    (hu : X *ᵥ v = (σ : ℂ) • u) (hv : Xᴴ *ᵥ u = (σ : ℂ) • v) :
    hermitianDilation X *ᵥ signedSingularPair u v sign =
      (sign * (σ : ℂ)) • signedSingularPair u v sign := by
  have hscalar : (sign * (σ : ℂ)) * sign = (σ : ℂ) := by
    calc (sign * (σ : ℂ)) * sign = (sign * sign) * (σ : ℂ) := by ring
         _ = (σ : ℂ) := by rw [hs, one_mul]
  rw [hermitianDilation, Matrix.fromBlocks_mulVec]
  funext i
  cases i with
  | inl i =>
    change (((0 : Matrix I I ℂ) *ᵥ u) + (X *ᵥ (sign • v))) i =
      (((sign * (σ : ℂ)) • u) : I → ℂ) i
    rw [Matrix.zero_mulVec, zero_add, Matrix.mulVec_smul, hu, smul_smul]
  | inr j =>
    change ((Xᴴ *ᵥ u) + ((0 : Matrix J J ℂ) *ᵥ (sign • v))) j =
      (((sign * (σ : ℂ)) • (sign • v)) : J → ℂ) j
    rw [Matrix.zero_mulVec, add_zero, hv, smul_smul, hscalar]

/-- The matrix exponential sends each signed singular vector to itself with its signed phase. -/
theorem signed_singular_phase [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (X : Matrix I J ℂ) (u : I → ℂ) (v : J → ℂ) (σ scale : ℝ) (sign : ℂ)
    (hs : sign * sign = 1)
    (hu : X *ᵥ v = (σ : ℂ) • u) (hv : Xᴴ *ᵥ u = (σ : ℂ) • v) :
    NormedSpace.exp ((Complex.I * (scale : ℂ)⁻¹) • hermitianDilation X) *ᵥ
        signedSingularPair u v sign =
      Complex.exp ((Complex.I * (scale : ℂ)⁻¹) * (sign * (σ : ℂ))) •
        signedSingularPair u v sign := by
  apply Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch.matrix_exp_mulVec_of_eigen
  rw [Matrix.smul_mulVec, signed_singular_pair_action X u v σ sign hs hu hv, smul_smul]

/-- Mode amplitudes obtained by applying the right singular basis and then the shifted snapshots. -/
noncomputable def reconstructedMode [Fintype J] [Fintype K]
    (Y : Matrix I J ℂ) (V : Matrix J K ℂ) (σ : K → ℝ) (ω : K → ℂ) : I → ℂ :=
  Y *ᵥ (V *ᵥ (fun k => (σ k : ℂ)⁻¹ * ω k))

/-- Applying the matrix of shifted right singular vectors gives the same mode as first forming
the mode weights and then combining the snapshots. -/
theorem reconstructed_mode_mul [Fintype J] [Fintype K]
    (Y : Matrix I J ℂ) (V : Matrix J K ℂ) (σ : K → ℝ) (ω : K → ℂ) :
    reconstructedMode Y V σ ω = (Y * V) *ᵥ (fun k => (σ k : ℂ)⁻¹ * ω k) := by
  rw [reconstructedMode, Matrix.mulVec_mulVec]

/-- Squared norm of the reconstructed amplitude divided by the squared scale. -/
noncomputable def reconstructedModeMass [Fintype I] [Fintype J] [Fintype K]
    (Y : Matrix I J ℂ) (V : Matrix J K ℂ) (σ : K → ℝ) (ω : K → ℂ) (κ : ℝ) : ℝ :=
  ‖(WithLp.toLp 2 (reconstructedMode Y V σ ω) : EuclideanSpace ℂ I)‖ ^ 2 / κ ^ 2

/-- An error bound on the reconstructed norm gives a squared mass bound. Clamping at zero
keeps the bound valid when the error is larger than the target norm. -/
theorem reconstructed_mode_mass_lower_of_norm_error [Fintype I] [Fintype J] [Fintype K]
    (Y : Matrix I J ℂ) (V : Matrix J K ℂ) (σ : K → ℝ) (ω : K → ℂ)
    (targetNorm ε κ : ℝ)
    (herr : |‖(WithLp.toLp 2 (reconstructedMode Y V σ ω) : EuclideanSpace ℂ I)‖ -
      targetNorm| ≤ ε) :
    (max 0 (targetNorm - ε)) ^ 2 / κ ^ 2 ≤ reconstructedModeMass Y V σ ω κ := by
  let w : EuclideanSpace ℂ I := WithLp.toLp 2 (reconstructedMode Y V σ ω)
  have hnorm : targetNorm - ε ≤ ‖w‖ := by
    have h := (abs_le.mp herr).1
    change -ε ≤ ‖w‖ - targetNorm at h
    linarith
  have hmax : max 0 (targetNorm - ε) ≤ ‖w‖ := max_le (norm_nonneg _) hnorm
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_left _ _) hmax 2) (sq_nonneg κ)

/-- A reconstructed mode within error `ε` of `λ` times a unit mode has accepted mass
bounded below by the squared surviving norm divided by the squared scale. -/
theorem reconstructed_mode_mass_lower [Fintype I] [Fintype J] [Fintype K]
    (Y : Matrix I J ℂ) (V : Matrix J K ℂ) (σ : K → ℝ) (ω : K → ℂ)
    (ray : EuclideanSpace ℂ I) (eigenvalue : ℂ) (ε κ : ℝ)
    (hnorm : ‖ray‖ = 1) (hε : ε ≤ ‖eigenvalue‖)
    (herr : ‖(WithLp.toLp 2 (reconstructedMode Y V σ ω) : EuclideanSpace ℂ I) -
      eigenvalue • ray‖ ≤ ε) :
    (‖eigenvalue‖ - ε) ^ 2 / κ ^ 2 ≤ reconstructedModeMass Y V σ ω κ := by
  let w : EuclideanSpace ℂ I := WithLp.toLp 2 (reconstructedMode Y V σ ω)
  have ht := (abs_norm_sub_norm_le w (eigenvalue • ray)).trans herr
  rw [norm_smul, hnorm, mul_one] at ht
  simpa only [max_eq_right (sub_nonneg.mpr hε)] using
    reconstructed_mode_mass_lower_of_norm_error Y V σ ω ‖eigenvalue‖ ε κ ht

end Qatlib.Concepts.QuantumDmd
