/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.StrengthScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted local energy improvement on the actual principal generator
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
variable {τ : Type*} {N : ℕ} {J₀ : ℝ}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs : List (List τ)} {a₀ b₀ : τ}


/-- A weighted form of Lemma 3 with an explicit scale for each
smallness condition and a single inverse gap in the shift.
Every term is counted at its labelled sites, without a cutoff
on the number of terms meeting a site. -/
theorem strength_shift (hj : 0 ≤ J₀) (h : Supported op sites gs.flatten)
    (hm : ∑ j, (strength op sites j gs.flatten)^2 ≤ J₀^2*N)
    (hl : ∀ a ∈ gs.flatten, (op a).IsHermitian) (ht : 0 < t)
    (ha : t*(J₀*N) ≤ 1/10) (hb : t*(J₀^2*N) ≤ gap/4)
    (he : Energies (gs.flatten.map op).sum e u) (hg : 0 < gap)
    (hs : EnergyGap u {i} gap) (hc : Cancels (labelledLayers op gs) (e i)) :
    let xs := labelledLayers op gs
    ∃ F, Effective (productStep t xs) F t ∧
      (∀ G, Effective (productStep t xs) G t → G = F) ∧
      ‖⟪e i,act (F-(gs.flatten.map op).sum) (e i)⟫_ℂ‖ ≤ 8*J₀^3*N^2*t^2 ∧
      ∀ (f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (r : Fin D → ℝ),
        Energies F f r →
        ∃ j, |r j-u i| ≤ gap/2 ∧
          (∀ j', |r j'-u i| ≤ gap/2 → j' = j) ∧
          |r j-u i| ≤ (8*J₀^3 + 4*J₀^4/gap)*N^2*t^2 := by
  have hw := labelled_hermitian hl
  obtain ⟨h₁,h₂⟩ := strength_scale hj h hm
  have h₃ := (mul_le_mul_of_nonneg_left h₁ ht.le).trans ha
  have h₄ := (mul_le_mul_of_nonneg_left h₂ ht.le).trans hb
  obtain ⟨F,hf⟩ := effective_exists (product_step_unitary t _ hw) ht
  rw [← labelled_sum] at he
  refine ⟨F,hf,fun G hG => effective_unique hw ht h₃ hG hf,?_,?_⟩
  · rw [← labelled_sum]
    exact (diagonal_energy hw ht h₃ hf (e.orthonormal.1 i) hc).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 8*t^2))
        h₂ (sums_nonneg _).2 (by positivity)).trans_eq (by ring))
  intro f r hr
  have hn : ‖(labelledLayers op gs).sum-F‖ ≤ gap/4 := by
    rw [norm_sub_rev]
    exact (generator_difference hw ht h₃ hf).trans h₄
  obtain ⟨j,hj',hu⟩ := matched he hr hg hs hn
  exact ⟨j,hj',hu,(matched_bound hw ht h₃ he hg hs h₄ hf hr hc hj').trans
    (strength_error hj h hm hg t)⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
