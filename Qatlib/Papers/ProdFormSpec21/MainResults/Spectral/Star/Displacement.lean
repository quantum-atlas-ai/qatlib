/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Reverse
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Gap
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform lower bound for every branch and every matched energy

We use the normalized local Hamiltonian assumption in Lemma 3 of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D r n m k L : ℕ} {t δ a b c d h E F x y : ℝ}
variable {σ : Fin D ≃ (Fin (r+r+1) → Bool)} {j : Fin (r+r+1)}
variable {i l : Fin r} {u v z : Fin D}
variable {P Q A B : Matrix (Fin D) (Fin D) ℂ}
variable {f g : Fin D → ℂ}

/-- The cosine identity is independent of the choice of logarithm. -/
theorem label_cosine (h : HamiltonianEvolution A δ =
    productStep δ (labelledLayers (term σ) (rows r))) (he : A *ᵥ f = (E:ℂ) • f)
    (hu : f u ≠ 0) :
    Real.cos (E*δ) = Real.cos (count σ false u*δ) * Real.cos (count σ true u*δ) := by
  have hx := eigen_cosine he δ u
  rw [backward h, h, forward, ← mulVec_mulVec, ← mulVec_mulVec, sector_trace] at hx
  have hh := mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) (mul_right_cancel₀ hu hx)
  exact_mod_cast hh.symm

/-- Both counts are bounded by the bank size. At short times this orders
the cosines without assuming a sector for the effective eigenvector. -/
theorem cosine_bound (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (u : Fin D) (hδ : 0 < δ)
    (hx : r*δ ≤ 1/4) :
    (Real.cos (r*δ))^2 ≤ Real.cos (count σ false u*δ)*Real.cos (count σ true u*δ) := by
  have hm (b : Bool) : Real.cos (r*δ) ≤ Real.cos (count σ b u*δ) :=
    Real.cos_le_cos_of_nonneg_of_le_pi
      (mul_nonneg (count_bounds σ b u).1 hδ.le) (by linarith [Real.pi_gt_three])
        (mul_le_mul_of_nonneg_right (count_bounds σ b u).2 hδ.le)
  have hp : 0 ≤ Real.cos (r*δ) := Real.cos_nonneg_of_mem_Icc
    ⟨by have h : 0 ≤ r*δ := by positivity
        linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  rw [pow_two]
  exact mul_le_mul (hm false) (hm true) hp (hp.trans (hm false))

/-- All real eigenvalues of any exact generator for this product miss the
isolated upper energy by at least a cubic-in-size coefficient times δ². -/
theorem displacement (hr : 0 < r) (hδ : 0 < δ) (hx : r*δ ≤ 1/4)
    (h : HamiltonianEvolution A δ = productStep δ (labelledLayers (term σ) (rows r)))
    (he : A *ᵥ f = (E:ℂ) • f) (hf : ∃ u, f u ≠ 0) :
    (r:ℝ)^3*δ^2/16 ≤ |E - target r| := by
  obtain ⟨u,hu⟩ := hf
  apply energy_lower hr hδ hx
  rw [label_cosine h he hu]
  exact cosine_bound σ u hδ hx

/-- An effective Hamiltonian exists for every positive duration. -/
theorem admitted (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (hδ : 0 < δ) :
    ∃ A, Effective (productStep δ (labelledLayers (term σ) (rows r))) A δ :=
  effective_exists (product_step_unitary δ _ (layers_hermitian σ)) hδ

/-- In particular the principal branch has no matching eigenvalue closer
than the same explicit lower bound. -/
theorem all_levels (hr : 0 < r) (hδ : 0 < δ) (hx : r*δ ≤ 1/4)
    (h : Effective (productStep δ (labelledLayers (term σ) (rows r))) A δ) (j : Fin D) :
    (r:ℝ)^3*δ^2/16 ≤ |h.1.eigenvalues j - target r| := by
  let e := h.1.eigenvectorBasis
  have he : A *ᵥ (e j).ofLp = (h.1.eigenvalues j:ℂ) • (e j).ofLp :=
    congrArg WithLp.ofLp (hermitian_basis h.1 j)
  apply displacement hr hδ hx h.2.1 he
  by_contra! hz
  have hv : e j = 0 := WithLp.ofLp_injective 2 (funext hz)
  have hm := e.orthonormal.1 j
  simp [hv] at hm

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
