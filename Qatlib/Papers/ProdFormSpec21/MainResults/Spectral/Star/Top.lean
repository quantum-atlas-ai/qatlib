/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Line
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A nonzero target component in every diagonalization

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

variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))} {p : Fin D → ℝ}

/-- The target vector is nonzero already in the coordinate representation. -/
theorem peak_ne (σ : Fin D ≃ (Fin (r+r+1) → Bool)) :
    WithLp.toLp 2 (peak σ) ≠ (0 : EuclideanSpace ℂ (Fin D)) := by
  intro h
  have he := congrArg (fun y : EuclideanSpace ℂ (Fin D) => y.ofLp (empty σ)) h
  change peak σ (empty σ) = 0 at he
  rw [peak_empty] at he
  exact one_ne_zero he

/-- Every diagonalization contains the target level. -/
theorem target_present (h : Energies (total σ) e p) : ∃ j, p j = target r := by
  let v : EuclideanSpace ℂ (Fin D) := WithLp.toLp 2 (peak σ)
  have hv : act (total σ) v = (target r:ℂ) • v :=
    WithLp.ofLp_injective 2 (peak_eigen σ)
  have hx : ∃ j, ⟪e j, v⟫_ℂ ≠ 0 := by
    by_contra! hk
    have he := e.sum_repr' v
    simp only [hk, zero_smul, Finset.sum_const_zero] at he
    exact peak_ne σ he.symm
  obtain ⟨j,hj⟩ := hx
  have hb : Diagonalizes (total σ) e (fun i => (p i:ℂ)) := h
  have he := hb.coeff v j
  rw [hv, inner_smul_right] at he
  have ht := mul_right_cancel₀ hj he.symm
  exact ⟨j, by exact_mod_cast ht⟩

/-- Orthogonality separates the top label from every other vector. -/
theorem unique_top (hr : 0 < r) (h : Energies (total σ) e p)
    {i j : Fin D} (hi : p i = target r) (hj : p j = target r) : i = j := by
  let v : EuclideanSpace ℂ (Fin D) := WithLp.toLp 2 (peak σ)
  have hs (k : Fin D) (hk : p k = target r) : ∃ c : ℂ, e k = c • v := by
    have he : total σ *ᵥ (e k).ofLp = (p k:ℂ) • (e k).ofLp := congrArg WithLp.ofLp (h k)
    rw [hk] at he
    exact ⟨_, WithLp.ofLp_injective 2 (top_line hr he)⟩
  obtain ⟨a, ha⟩ := hs i hi
  obtain ⟨b, hb⟩ := hs j hj
  have hu : b • e i = a • e j := by rw [ha, hb, smul_comm]
  by_contra hn
  have hz := congrArg (fun z : EuclideanSpace ℂ (Fin D) => ⟪e i,z⟫_ℂ) hu
  simp [e.inner_eq_ite, hn] at hz
  have hp := e.orthonormal.1 j
  simp [hb, hz] at hp

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
