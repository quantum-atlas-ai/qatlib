/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.FreeBands
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Energy
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Free hopping on the orthogonal complement of the uniform input

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

open Qatlib.Foundations.MatrixAlgebra.SpectralPerturb.PhaseResidual

/-- Sum of all vertex amplitudes. -/
def amplitudeSum (m : ℕ) : Vec m →ₗ[ℂ] ℂ := innerₛₗ ℂ (whole m)

/-- Read the sum in the original coordinates. -/
theorem sum_coords (x : Vec m) : amplitudeSum m x = ∑ v, x v := by
  change ⟪whole m,x⟫_ℂ = _
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  simp [whole,ind_at]

/-- The free uniform energy belongs only to constant functions. -/
theorem constant_at_zero (hm : 0 < m) (hg : 0 < γ) {e : ℝ}
    (hy : op (hopping m γ) y = (e:ℂ) • y) (he : e+(m:ℝ)*γ = 0)
    (u v : Vertex m) : y u = y v := by
  have hl := free_to_laplacian hg hy
  rw [he,zero_div,Complex.ofReal_zero,zero_smul] at hl
  have hz : weighted (laplacian m) (fun _ => 1) 0 y.ofLp := by
    intro j
    rw [← at_vertex,hl]
    simp
  have h := equation hz
  rw [Complex.ofReal_zero,sub_zero] at h
  have h₁ : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : m+1 ≠ 0)
  have h₂ : (m:ℂ)+1 ≠ -1 := by
    have hq : (m:ℝ)+1 ≠ -1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    intro e
    apply hq
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_neg] using e
  exact constant_mode h h₁ (by simp) (by simp [hm.ne']) h₂ u v

/-- No spectral component on the constant mode for a vector of sum zero. -/
theorem away_from_constant (hm : 0 < m) (hg : 0 < γ) (hz : amplitudeSum m x = 0)
    (h : (hopping m γ).IsHermitian) (j : Vertex m)
    (he : h.eigenvalues j + (m:ℝ)*γ = 0) : h.eigenvectorBasis.repr x j = 0 := by
  have hc := constant_at_zero hm hg (basis_level h j) he
  rw [OrthonormalBasis.repr_apply_apply,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  simp only [Pi.star_apply]
  rw [sum_coords] at hz
  refine (Finset.sum_congr rfl (g := fun i => x i * star (h.eigenvectorBasis j j))
    (fun i _ => by rw [hc i j])).trans ?_
  rw [← Finset.sum_mul,hz,zero_mul]

/-- Every nonuniform free direction costs at least the energy γ. -/
theorem uniform_gap (hm : 0 < m) (hg : 0 < γ) (hz : amplitudeSum m x = 0) :
    γ*‖x‖ ≤ ‖op (hopping m γ) x - ((-(m*γ):ℝ):ℂ) • x‖ := by
  let h := hopping_hermitian m γ
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,← repr_norm_sum h.eigenvectorBasis x,Finset.mul_sum,energy_sum h]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [sub_neg_eq_add]
  have hl : Level (hopping m γ) (h.eigenvalues j) :=
    ⟨h.eigenvectorBasis j,h.eigenvectorBasis.orthonormal.norm_eq_one j,basis_level h j⟩
  by_cases he : h.eigenvalues j+(m:ℝ)*γ = 0
  · simp [away_from_constant hm hg hz h j he]
  have hi : γ ≤ h.eigenvalues j+(m:ℝ)*γ := by
    rcases (free_levels hg hl).resolve_left he with e|e
    · exact e.ge
    · exact (le_mul_of_one_le_left hg.le (by exact_mod_cast hm)).trans e
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le hi 2) (sq_nonneg _)

end Qatlib.Papers.WongMultimark16.Search.Physical
