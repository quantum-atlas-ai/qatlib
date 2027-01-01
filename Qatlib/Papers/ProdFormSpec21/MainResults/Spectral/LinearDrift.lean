/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.DiagonalEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ruling out a quadratic diagonal bound in the absence of cancellation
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


/-- A first-order diagonal of magnitude two in the signed
commutator sum forces a genuine term of size t in the logarithm. -/
theorem drift_floor (hl : HermitianLayers xs) (ht : 0 < t)
    (hm : t*mass xs ≤ 1/10) (hf : Effective (productStep t xs) F t)
    (hv : ‖v‖ = 1) (hc : ‖⟪v,act (leading xs) v⟫_ℂ‖ = 2) :
    t - 8*t^2*mass xs*budget xs ≤ ‖⟪v,act (F-xs.sum) v⟫_ℂ‖ := by
  have hh := diagonal_expansion hl ht hm hf hv
  let a := ((t/2:ℝ):ℂ)*(-Complex.I)*⟪v,act (leading xs) v⟫_ℂ
  have ha : ‖a‖ = t := by
    unfold a
    rw [norm_mul,hc,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity),norm_neg,Complex.norm_I]
    ring
  have he := norm_sub_norm_le a ⟪v,act (F-xs.sum) v⟫_ℂ
  rw [ha,norm_sub_rev a] at he
  linarith only [he.trans hh]

/-- A concrete failure of the second-order diagonal estimate
if cancellation is dropped. Every sufficiently small step
violates the proposed quadratic bound at any fixed constant. -/
theorem drift_not_quadratic (hl : HermitianLayers xs)
    (hv : ‖v‖ = 1) (hc : ‖⟪v,act (leading xs) v⟫_ℂ‖ = 2)
    (hC : 0 ≤ x) :
    ∃ η > 0, ∀ t : ℝ, 0 < t → t ≤ η →
      ∃ F, Effective (productStep t xs) F t ∧
        x*t^2 < ‖⟪v,act (F-xs.sum) v⟫_ℂ‖ := by
  obtain ⟨ha,hb⟩ := sums_nonneg xs
  refine ⟨min (1/(10*(1+mass xs))) (1/(1+8*mass xs*budget xs+x)),
    lt_min (by positivity) (by positivity),fun t ht hu => ?_⟩
  have h₁ := (le_div_iff₀ (by positivity)).mp (hu.trans (min_le_left _ _))
  have h₂ := (le_div_iff₀ (by positivity)).mp (hu.trans (min_le_right _ _))
  have hm : t*mass xs ≤ 1/10 := by linarith only [ht,h₁]
  obtain ⟨F,hf⟩ := effective_exists (product_step_unitary t xs hl) ht
  refine ⟨F,hf,lt_of_lt_of_le ?_ (drift_floor hl ht hm hf hv hc)⟩
  linarith only [mul_le_mul_of_nonneg_left h₂ ht.le,sq_pos_of_pos ht]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
