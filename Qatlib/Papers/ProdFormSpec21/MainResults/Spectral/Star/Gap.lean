/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Top
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Leading cancellation at a uniformly isolated energy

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

/-- The upper level is simple and is separated by more than a quarter, uniformly
over all positive bank sizes. -/
theorem isolated (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (hr : 0 < r) :
    ∃ (e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (p : Fin D → ℝ) (j : Fin D),
      Energies (total σ) e p ∧ p j = target r ∧
      (∀ i, i ≠ j → p i < target r-1/4) ∧ EnergyGap p {j} (1/4) ∧
      Cancels (labelledLayers (term σ) (rows r)) (e j) := by
  let e := (hermitian_total σ).eigenvectorBasis
  let p := (hermitian_total σ).eigenvalues
  have h : Energies (total σ) e p := hermitian_basis (hermitian_total σ)
  obtain ⟨j, hj⟩ := target_present h
  have hb (i : Fin D) (hi : i ≠ j) : p i < target r-1/4 := by
    by_contra! hn
    have he : total σ *ᵥ (e i).ofLp = (p i:ℂ) • (e i).ofLp := congrArg WithLp.ofLp (h i)
    have hv : ∃ u, (e i).ofLp u ≠ 0 := by
      by_contra! hz
      have hx : e i = 0 := WithLp.ofLp_injective 2 (funext hz)
      have hm := e.orthonormal.1 i
      simp [hx] at hm
    exact hi (unique_top hr h (top_value hr he hn hv) hj)
  have hg : EnergyGap p {j} (1/4) := by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx, hj]
    have ha := hb y (by simpa using hy)
    exact le_trans (by linarith : 1/4 ≤ -(p y-target r)) (neg_le_abs _)
  refine ⟨e,p,j,h,hj,hb,hg,?_⟩
  apply labelled_real_cancels (fun a _ => hermitian σ a) (fun a _ => symmetric σ a) _
    (by norm_num : (0:ℝ) < 1/4) hg
  rwa [assembled]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
