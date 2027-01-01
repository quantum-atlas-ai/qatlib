/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Generator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Commutation relations for disjoint edge terms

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

/-- The diagonal value depends only on the advertised pair of bits. -/
theorem price_eq (h : ∀ j ∈ ends i, σ x j = σ y j) :
    price σ i x = price σ i y := by
  unfold price occupied
  rw [h i.castSucc (by simp [ends]), h i.succ (by simp [ends])]

/-- An exchange outside the edge cannot change its diagonal value. -/
theorem price_off (σ : Fin D ≃ (Fin (n+1) → Bool)) (hd : Disjoint (ends i) (ends k))
    (x : Fin D) : price σ i (swapBits σ k x) = price σ i x := by
  apply price_eq
  intro j hj
  rw [swap_bits, outside (Finset.disjoint_left.mp hd hj)]

/-- Disjoint transpositions commute on all computational labels. -/
theorem independent (σ : Fin D ≃ (Fin (n+1) → Bool)) (hd : Disjoint (ends i) (ends k))
    (x : Fin D) :
    swapBits σ k (swapBits σ i x) = swapBits σ i (swapBits σ k x) := by
  have hh : (exchange i).Disjoint (exchange k) := by
    intro j
    by_cases h : j ∈ ends i
    · exact Or.inr (outside (Finset.disjoint_left.mp hd h))
    exact Or.inl (outside h)
  apply σ.injective
  funext j
  simp only [swap_bits]
  exact congrArg (σ x) (DFunLike.congr_fun hh.commute.eq j)

/-- The original generators commute on disjoint supports. -/
theorem commute_off (σ : Fin D ≃ (Fin (n+1) → Bool)) (hd : Disjoint (ends i) (ends k)) :
    Commute (bond σ i) (bond σ k) := by
  show bond σ i * bond σ k = bond σ k * bond σ i
  apply Matrix.ext_of_mulVec_single
  intro j
  funext x
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  simp only [bond_action, price_off σ hd, price_off σ hd.symm, independent σ hd]
  ring

/-- The support condition holds for every ordered list of the edges. -/
theorem supported (σ : Fin D ≃ (Fin (n+1) → Bool)) (us : List (Fin n)) :
    Supported (bond σ) ends us :=
  ⟨fun a _ _ => (ends_size a).1, fun _ _ _ _ => commute_off σ⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
