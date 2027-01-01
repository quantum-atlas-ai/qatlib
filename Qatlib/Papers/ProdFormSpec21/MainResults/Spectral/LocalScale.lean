/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Grouping
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Sites
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LemmaThree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From local supports to the uniform physical energy bound
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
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
variable {xs ys : List (Matrix (Fin D) (Fin D) ℂ)}
open scoped Classical
variable {d₀ N : ℕ} {J₀ : ℝ} {gs : List (List (Matrix (Fin D) (Fin D) ℂ))}
variable {support : Matrix (Fin D) (Fin D) ℂ → Finset (Fin N)}

/-- A uniform size coefficient, depending on the individual
term norm, the support size and the number of terms per site. -/
def localFactor (J₀ : ℝ) (k d₀ : ℕ) := (d₀:ℝ)*(J₀ + 2*J₀^2*((k*d₀:ℕ):ℝ))

/-- For arbitrary groups of local Hermitian terms, the
hypotheses used in the uniform energy estimate follow
from the actual supports and their degrees. -/
theorem local_size (hj : 0 ≤ J₀)
    (h : ∀ F ∈ gs.flatten, (support F).Nonempty ∧ ‖F‖ ≤ J₀ ∧ (support F).card ≤ k)
    (hd : ∀ i, visits support i gs.flatten ≤ d₀)
    (hc : ∀ F ∈ gs.flatten, ∀ G ∈ gs.flatten,
      Disjoint (support F) (support G) → Commute F G) :
    LinearSize (grouped gs) N (localFactor J₀ k d₀) := by
  have hL := degree_length (fun F hF => (h F hF).1) hd
  have hL' : (gs.flatten.length:ℝ) ≤ (d₀:ℝ)*N := by exact_mod_cast hL
  have hs := degree_links (fun F hF => (h F hF).2) hd hc
  obtain ⟨hm,hb⟩ := grouped_bounds hs
  have he : localFactor J₀ k d₀ * N =
      J₀*(d₀*N) + (2*J₀^2*((k*d₀:ℕ):ℝ))*(d₀*N) := by unfold localFactor;ring
  unfold LinearSize
  rw [he]
  exact ⟨hm.trans ((mul_le_mul_of_nonneg_left hL' hj).trans (le_add_of_nonneg_right
    (by positivity))),hb.trans ((mul_le_mul_of_nonneg_left hL' (by positivity)).trans
      (le_add_of_nonneg_left (by positivity)))⟩

/-- Summing Hermitian terms within each group yields a
Hermitian layer list with the original order. -/
theorem grouped_hermitian (h : HermitianLayers gs.flatten) : HermitianLayers (grouped gs) := by
  intro F hF
  obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hF
  exact HermitianLayers.total (xs := xs) (fun G hG => h G (List.mem_flatten.mpr ⟨xs,hx,hG⟩))

/-- Lemma 3 for explicit bounded-degree supports. The estimate
uses the actual generated spectrum. Only support information,
the physical cancellation and small-step inequalities are supplied. -/
theorem local_shift (hj : 0 ≤ J₀)
    (h : ∀ F ∈ gs.flatten, (support F).Nonempty ∧ ‖F‖ ≤ J₀ ∧ (support F).card ≤ k)
    (hd : ∀ i, visits support i gs.flatten ≤ d₀)
    (hc : ∀ F ∈ gs.flatten, ∀ G ∈ gs.flatten,
      Disjoint (support F) (support G) → Commute F G)
    (hh : HermitianLayers gs.flatten) (ht : 0 < t)
    (hm : t*(localFactor J₀ k d₀*N) ≤ 1/10) (hb : t*(localFactor J₀ k d₀*N) ≤ gap/4)
    (he : Energies gs.flatten.sum e u) (hg : 0 < gap) (hs : EnergyGap u {i} gap)
    (ho : Cancels (grouped gs) (e i)) :
    ∃ F, Effective (productStep t (grouped gs)) F t ∧
      ∀ (f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (r : Fin D → ℝ),
        Energies F f r → ∃ j, |r j-u i| ≤ 12*(localFactor J₀ k d₀)^2*N^2*t^2*
          max 1 (1/gap^2) := by
  have hn := local_size hj h hd hc
  rw [← grouped_sum] at he
  obtain ⟨F,hf,_,_,h₁⟩ := lemma_three (grouped_hermitian hh) hn ht hm hb he hg hs ho
  refine ⟨F,hf,fun f r hr => ?_⟩
  obtain ⟨j,_,_,hj'⟩ := h₁ f r hr
  exact ⟨j,hj'⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
