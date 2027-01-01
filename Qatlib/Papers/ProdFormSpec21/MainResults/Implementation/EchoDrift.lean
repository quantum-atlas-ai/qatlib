/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unique principal generator and separation from every one of its levels

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace EchoFamily

variable {a r : ℕ}
variable {ρ : Fin D ≃ (Fin (size a + 1) → Bool)} {p q : Fin D}
open PhaseCircuit


/-- Even the bottom of the range of bank sizes used here keeps the angles small. -/
theorem short (ha : 3 ≤ a) (hδ : 0 < δ) (hr : (a:ℝ)^3*δ ≤ 1) :
    27*δ ≤ 1 := by
  have hu : (27:ℝ) ≤ (a:ℝ)^3 := by exact_mod_cast Nat.pow_le_pow_left ha 3
  exact (mul_le_mul_of_nonneg_right hu hδ.le).trans hr

/-- The principal generator used for the comparison exists and is unique as an operator. -/
theorem generator (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (ha : 3 ≤ a)
    (hδ : 0 < δ) (hr : (a:ℝ)^3*δ ≤ 1) :
    ∃! F, Effective (productStep δ (labelledLayers (term ρ) (groups a))) F δ := by
  have hh := labelled_hermitian (op:=term ρ) (gs:=groups a) (fun w _ => (physical ρ w).1)
  obtain ⟨F,hf⟩ := effective_exists (product_step_unitary δ _ hh) hδ
  refine ⟨F,hf,fun G hg => ?_⟩
  have hu := small ρ (by omega) hδ hr
  have he := inverse_estimate hg.1 hf.1 hδ.le
  rw [hg.2.1,hf.2.1,sub_self,norm_zero] at he
  have hp : 0 < 1-δ*(‖G‖+‖F‖) := by
    linarith only [short ha hδ hr,hu,(le_div_iff₀ hδ).mp (hf.norm_le hδ),
      (le_div_iff₀ hδ).mp (hg.norm_le hδ)]
  by_contra hn
  exact he.not_gt (mul_pos (mul_pos hδ hp) (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))

/-- No matching rule can bring a principal energy closer to the true top level than this. -/
theorem drift (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (ha : 3 ≤ a)
    (hδ : 0 < δ) (hr : (a:ℝ)^3*δ ≤ 1)
    (hf : Effective (productStep δ (labelledLayers (term ρ) (groups a))) F δ)
    (he : Energies F e u) (j : Fin D) :
    (a:ℝ)^6/128*δ^2 ≤ |u j-level ρ (top ρ)| := by
  have hl := loss ρ (by omega) hδ hr
  have hc := principal_chord_bound hf hδ (small ρ (by omega) hδ hr) he j
  have hu : (729:ℝ) ≤ (a:ℝ)^6 := by exact_mod_cast Nat.pow_le_pow_left ha 6
  rw [level_top]
  apply le_of_mul_le_mul_left _ hδ
  have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (u j)) hδ.le
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (u j-1)) hδ.le
  linarith only [h₁,h₂,hc,hl,mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ δ^3),
    show 0 ≤ δ^3 by positivity]

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
