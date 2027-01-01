/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.ComplexTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Theorem 4 and Lemma 1 on the original complex amplitude space

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {V : Type} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℝ}
variable {x y u v z : V → ℝ} {E F G a b c d t s : ℝ}


variable [Nonempty V] {K : Matrix V V ℂ}

/-- Theorem 4. Each complex row quotient is real, and their minimum
is a lower bound for the smallest eigenvalue of the complex matrix. -/
theorem theorem_four (h : K.IsHermitian) (hs : Signed K) (hu : ∀ i, 0 < u i) :
    let r := fun i => (K *ᵥ (fun j => (u j:ℂ))) i / (u i:ℂ)
    (∀ i, (r i).im = 0) ∧
      Finset.univ.inf' Finset.univ_nonempty (fun i => (r i).re) ≤ complexLow h := by
  dsimp only
  simp only [row_real h hs,Complex.ofReal_im,Complex.ofReal_re]
  refine ⟨fun _ => trivial,?_⟩
  exact stoquastic_groundEnergy_ge_min_quotient (reMatrix K)
    (isStoquastic_reMatrix h fun i j hij => (hs i j hij).2) _
    (least_real h hs) u hu

/-- Lemma 1. Strictly positive computational amplitudes determine the
ground energy without any irreducibility or spectral simplicity assumption. -/
theorem lemma_one (h : K.IsHermitian) (hs : Signed K) (hu : ∀ i, 0 < u i)
    (z : ℂ) (hz : K *ᵥ (fun j => (u j:ℂ)) = z • (fun j => (u j:ℂ))) :
    z = (complexLow h:ℂ) := by
  have he (i : V) :
      ((reMatrix K *ᵥ u) i:ℂ) = z*(u i:ℂ) := by
    rw [← real_action h hs,hz,Pi.smul_apply,smul_eq_mul]
  have hv : reMatrix K *ᵥ u = z.re • u := by
    funext i
    have e := congrArg Complex.re (he i)
    simpa [Complex.mul_re] using e
  have hZ := stoquastic_positive_eigenvector_lowest (reMatrix K)
    (isStoquastic_reMatrix h fun i j hij => (hs i j hij).2) u hu _ hv
  have hL := least_real h hs
  obtain ⟨⟨a,ha,hea⟩,le1⟩ := hZ
  obtain ⟨⟨b,hb,heb⟩,le2⟩ := hL
  have ef := le_antisymm (le1 _ _ hb heb) (le2 _ _ ha hea)
  obtain ⟨i⟩ := ‹Nonempty V›
  have hi := he i
  rw [hv,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,ef] at hi
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (hu i).ne') hi.symm

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
