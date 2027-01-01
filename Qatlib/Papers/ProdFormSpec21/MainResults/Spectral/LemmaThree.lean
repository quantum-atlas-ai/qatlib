/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.EnergyScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An actual principal generator and its unique matched energy in Lemma 3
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


/-- Positive-time branch of Lemma 3. The same principal
Hamiltonian both generates the physical product and has the
stated energy shift on the uniquely matched eigenvalue. The
constants are explicit and uniform in the system size. -/
theorem lemma_three {N : ℕ} {K : ℝ}
    (hl : HermitianLayers xs) (hN : LinearSize xs N K)
    (ht : 0 < t) (hm : t*(K*N) ≤ 1/10) (hb : t*(K*N) ≤ gap/4)
    (he : Energies xs.sum e u) (hg : 0 < gap) (hs : EnergyGap u {i} gap)
    (hc : Cancels xs (e i)) :
    ∃ F, Effective (productStep t xs) F t ∧
      (∀ G, Effective (productStep t xs) G t → G = F) ∧
      ‖⟪e i,act (F-xs.sum) (e i)⟫_ℂ‖ ≤ 8*K^2*N^2*t^2 ∧
      ∀ (f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (r : Fin D → ℝ),
        Energies F f r →
        ∃ j, |r j-u i| ≤ gap/2 ∧
          (∀ j', |r j'-u i| ≤ gap/2 → j' = j) ∧
          |r j-u i| ≤ 12*K^2*N^2*t^2*max 1 (1/gap^2) := by
  obtain ⟨F,hf⟩ := effective_exists (product_step_unitary t xs hl) ht
  have hm' := (mul_le_mul_of_nonneg_left hN.1 ht.le).trans hm
  have hb' := (mul_le_mul_of_nonneg_left hN.2 ht.le).trans hb
  have hn : ‖xs.sum-F‖ ≤ gap/4 := by
    rw [norm_sub_rev]
    exact (generator_difference hl ht hm' hf).trans hb'
  refine ⟨F,hf,fun G hG => effective_unique hl ht hm' hG hf,
    hN.diagonal hl ht hm hf (e.orthonormal.1 i) hc,?_⟩
  intro f r hr
  obtain ⟨j,hj,hj'⟩ := matched he hr hg hs hn
  exact ⟨j,hj,hj',(matched_bound hl ht hm' he hg hs hb' hf hr hc hj).trans (hN.shift hg t)⟩

/-- The small-step requirements can be met uniformly by the
usual inverse-size step combined with the gap-to-size step.
This retains the small-step hypothesis preceding Lemma 3. -/
theorem sufficient_step {N : ℕ} {K : ℝ} (hn : 0 < N) (hk : 0 < K) (hg : 0 < gap)
    (ht : t ≤ min 1 gap / (10*K*N)) :
    t*(K*N) ≤ 1/10 ∧ t*(K*N) ≤ gap/4 := by
  have he := (le_div_iff₀ (by positivity)).mp ht
  constructor
  · linarith only [he.trans (min_le_left _ _)]
  linarith only [he.trans (min_le_right _ _),hg]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
