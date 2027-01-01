/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Segments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A physical star with one bounded interaction per edge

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

open Filter

/-- The same decomposition has all of the explicitly listed weak normalization
properties and has an isolated cancelling target. The central site has
unbounded strength along this sequence. -/
theorem instance_facts (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (hr : 0 < r) :
    (rows r).flatten.Nodup ∧ (rows r).flatten.length = 2*r ∧
    Function.Injective (sites (r := r)) ∧
    (∀ p : Bool × Fin r, (sites p).card = 2 ∧ LocalOn σ (sites p) (term σ p) ∧
      (term σ p).IsHermitian ∧ (term σ p).IsSymm ∧ ‖term σ p‖ = 1) ∧
    (∀ b, CommutingTerms (term σ) (bank r b)) ∧
    (∀ b, productStep t ((bank r b).map (term σ)) = HamiltonianEvolution (layer σ b) t) ∧
    ‖total σ‖ ≤ (size r:ℝ) ∧ strength (term σ) sites 0 (rows r).flatten = 2*(r:ℝ) ∧
    ∃ (e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (p : Fin D → ℝ) (j : Fin D),
      Energies ((rows r).flatten.map (term σ)).sum e p ∧ p j = target r ∧
      EnergyGap p {j} (1/4) ∧ Cancels (labelledLayers (term σ) (rows r)) (e j) := by
  obtain ⟨e,p,j,he,hj,_,hg,hc⟩ := isolated σ hr
  rw [← assembled] at he
  refine ⟨(no_repeats r).1, (no_repeats r).2.1, distinct_sites r, fun p =>
    ⟨support_size _, term_local _ _, hermitian _ _, symmetric _ _, term_norm _ _⟩,
    bank_commutes σ, fun b => commuting_exponential (bank_commutes σ b) t,
    (extensive σ).trans (size_bounds hr).1, ?_, e,p,j,he,hj,hg,hc⟩
  rw [central_strength, (no_repeats r).2.1, Nat.cast_mul, Nat.cast_ofNat]

/-- Arbitrarily small fixed multiples of gap divided by size still admit a
strict violation on actual qubit registers, for every proposed coefficient.
This tests the extensive interpretation only. -/
theorem quadratic_failure (hc : 0 < c) (hC : 0 ≤ a) :
    ∀ᶠ r : ℕ in atTop, let σ := register r
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ c*(1/4)/(size r:ℝ) ∧
      (∃ A, Effective (productStep δ (labelledLayers (term σ) (rows r))) A δ) ∧
      ∀ A, ∀ h : Effective (productStep δ (labelledLayers (term σ) (rows r))) A δ,
        ∀ j, a*(size r:ℝ)^2*δ^2*max 1 (1/(1/4:ℝ)^2) <
          |h.1.eigenvalues j - target r| := by
  filter_upwards [uniform_failure a hC, eventually_ge_atTop 1] with r hh hr
  obtain ⟨δ,hδ,ht,hx⟩ := test_step hr hc
  exact ⟨δ, hδ, ht, admitted (register r) hδ, hh _ (register r) δ hδ hx⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
