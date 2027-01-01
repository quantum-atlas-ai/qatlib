/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Total
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Operator norm of each term and spectral separation off the empty chain

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D n w m r L : ℕ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)}
variable {i k : Fin n} {j q : Fin (n+1)} {x y : Fin D}
variable {us vs : List (Fin n)} {gs : List (List (Fin n))}
variable {v u : Fin D → ℂ} {A B : Matrix (Fin D) (Fin D) ℂ}
variable {t a E : ℝ}

/-- Choose a maximal nonzero coordinate of a vector on a nonempty subset. -/
theorem maximum_on {s : Finset (Fin D)} (h : ∃ x ∈ s, v x ≠ 0) :
    ∃ x ∈ s, 0 < ‖v x‖ ∧ ∀ y ∈ s, ‖v y‖ ≤ ‖v x‖ := by
  obtain ⟨y, hy, hv⟩ := h
  obtain ⟨x, hx, hb⟩ := Finset.exists_max_image s (fun q => ‖v q‖) ⟨y,hy⟩
  exact ⟨x, hx, (norm_pos_iff.mpr hv).trans_le (hb y hy), hb⟩

/-- Row comparison for a real eigenvalue of a single bond. -/
theorem bond_eigen_bound (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n)
    (hv : ∃ x, v x ≠ 0) (he : bond σ i *ᵥ v = (E:ℂ) • v) :
    |E| ≤ 4 := by
  obtain ⟨x, _, hx, hm⟩ := maximum_on (s := Finset.univ) (v := v) (by simpa)
  have he' := congrFun he x
  rw [bond_action, Pi.smul_apply, smul_eq_mul] at he'
  have heq : ((price σ i x - E:ℝ):ℂ) * v x = v (swapBits σ i x) := by
    rw [Complex.ofReal_sub, sub_mul, ← he']
    ring
  have hh := hm (swapBits σ i x) (Finset.mem_univ _)
  rw [← heq, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hh
  have hu := (mul_le_mul_iff_left₀ hx).mp (hh.trans_eq (one_mul _).symm)
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  obtain ⟨ha, hb⟩ := price_bounds σ i x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Independently of register size, each layer has norm at most four. -/
theorem bond_norm (σ : Fin D ≃ (Fin (n+1) → Bool)) (i : Fin n) : ‖bond σ i‖ ≤ 4 := by
  have hh := bond_hermitian σ i
  have he := hermitian_basis hh
  apply he.norm_le (by norm_num)
  intro j
  apply bond_eigen_bound σ i _ (congrArg WithLp.ofLp (he j))
  by_contra! h
  have hz : hh.eigenvectorBasis j = 0 := by
    apply WithLp.ofLp_injective 2
    exact funext h
  have heq := hh.eigenvectorBasis.orthonormal.1 j
  simp [hz] at heq

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
