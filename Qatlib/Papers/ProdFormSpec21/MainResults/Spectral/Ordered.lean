/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reduced
public import Qatlib.Concepts.Linear.Sketches.SpectralSketch.SpectrumPerturb.OrderedSpectralPerturbation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Following the same ordered level of a small-step generator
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
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

/-- Weyl's bound with the same spectral rank at both points,
using the reindexing of the matrix spectral theorem. -/
theorem ordered_label (hf : F.IsHermitian) (hh : H.IsHermitian) (i : Fin D) :
    |hf.eigenvalues i - hh.eigenvalues i| ≤ ‖F-H‖ :=
  (ordered_hermitian_weyl_and_hoffman_wielandt (Fin D) F H hf hh).1
    ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)

/-- A slightly sharper chord estimate leaves room to invert
the exponential at the quarter-step boundary. -/
theorem principal_chord (h : |x| ≤ Real.pi) : |x| ≤ (5/3)*‖phase x-1‖ := by
  have hx : |x/2| ≤ Real.pi/2 := by rw [abs_div];norm_num;linarith
  have hh := Real.mul_abs_le_abs_sin hx
  rw [phase,Complex.norm_exp_I_mul_ofReal_sub_one,
    show ‖2 * Real.sin (x/2)‖ = 2 * |Real.sin (x/2)| by simp]
  have hp : 3/5 ≤ 2/Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith only [Real.pi_lt_d2]
  have hl := (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans hh
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hl
  linarith only [hl]

/-- A unitary inside the quarter-ball around the identity
has a small principal generator, with a uniform margin. -/
theorem Effective.quarter (he : Effective U F δ) (hδ : 0 < δ)
    (hu : ‖U-1‖ ≤ 1/4) : δ*‖F‖ ≤ 5/12 := by
  obtain ⟨_,hs,f,u,hf,hr⟩ := he
  have hd := hf.evolution δ
  rw [hs] at hd
  rw [← le_div_iff₀' hδ]
  refine hf.norm_le (by positivity) (fun j => ?_)
  have hh := Complex.abs_arg_le_pi (phases u δ j)
  rw [← hr j] at hh
  have hp := principal_chord hh
  rw [le_div_iff₀' hδ]
  rw [abs_mul,abs_neg,abs_of_pos hδ] at hp
  exact hp.trans ((mul_le_mul_of_nonneg_left ((eigen_distance hd j).trans hu)
    (by norm_num : (0:ℝ) ≤ 5/3)).trans_eq (by norm_num))

/-- Distance of signed scalar phases never exceeds the
unwrapped angular distance. -/
theorem phase_lipschitz (x y : ℝ) : ‖phase x-phase y‖ ≤ |x-y| := by
  rw [phase_distance,phase,Complex.norm_exp_I_mul_ofReal_sub_one,
    show ‖2 * Real.sin ((x-y)/2)‖ = 2 * |Real.sin ((x-y)/2)| by simp]
  have hh := Real.abs_sin_le_abs (x := (x-y)/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  linarith only [hh]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
