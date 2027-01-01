/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LogControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An operator-norm remainder for the physical logarithm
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


/-- A quantitative perturbation bound for the effective
generator defined by the actual ordered product. -/
theorem generator_difference (hl : HermitianLayers xs) (ht : 0 < t)
    (hm : t*mass xs ≤ 1/10) (hf : Effective (productStep t xs) F t) :
    ‖F-xs.sum‖ ≤ t*budget xs := by
  have hh := inverse_estimate hf.1 hl.total ht.le
  rw [hf.2.1] at hh
  have hh' := hh.trans (list_first hl t)
  have ha := mul_le_mul_of_nonneg_left (hf.mass_bound hl ht) ht.le
  have hb := mul_le_mul_of_nonneg_left (mass_bound xs) ht.le
  have hi : 1/2 ≤ 1-t*(‖F‖+‖xs.sum‖) := by linarith only [ha,hb,hm]
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi ht.le)
    (norm_nonneg (F-xs.sum))
  exact le_of_mul_le_mul_left (by linarith only [hu,hh']) ht

/-- Remainder in (10) after the linear term, for the written
order of the physical product. -/
def omitted (F : Matrix (Fin D) (Fin D) ℂ) (xs : List (Matrix (Fin D) (Fin D) ℂ))
    (t : ℝ) := F - xs.sum - (t/2) • rotate (leading xs)

/-- Comparing two actual remainders isolates the generator
correction with its sign fixed by matrix multiplication order. -/
theorem correction_identity (hf : Effective (productStep t xs) F t) :
    t • rotate (omitted F xs t) = corrected xs t - linearRest F xs.sum t := by
  rw [omitted,rotate_sub,rotate_scale,rotate_twice,smul_sub,smul_neg,smul_neg,← mul_smul,
    show t*(t/2) = t^2/2 by ring,corrected,errorTerm,linearRest,hf.2.1]
  abel

/-- The actual effective generator differs from the sum
and the signed first commutator correction by at most
8 t² times the two measured layer sums. -/
theorem log_expansion (hl : HermitianLayers xs) (ht : 0 < t)
    (hm : t*mass xs ≤ 1/10) (hf : Effective (productStep t xs) F t) :
    ‖omitted F xs t‖ ≤ 8*t^2*mass xs*budget xs := by
  have he := generator_difference hl ht hm hf
  have hx : ‖F‖+‖xs.sum‖ ≤ 5*mass xs := by
    linarith only [hf.mass_bound hl ht,mass_bound xs]
  have hn := (sums_nonneg xs).1
  have hh : ‖linearRest F xs.sum t‖ ≤ t^2*(5*mass xs)*(t*budget xs) :=
    (linear_bound hf.1 hl.total ht.le).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) he (norm_nonneg _) (by positivity))
  apply le_of_mul_le_mul_left _ ht
  have hr : ‖t • rotate (omitted F xs t)‖ = t * ‖omitted F xs t‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,rotate_norm]
  rw [← hr,correction_identity hf]
  have hu := (norm_sub_le _ _).trans (add_le_add (list_cubic hl ht.le) hh)
  exact hu.trans_eq (by ring)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
