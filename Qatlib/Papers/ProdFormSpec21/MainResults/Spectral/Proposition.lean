/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.DigitalBound
public import Qatlib.Papers.ProdFormSpec21.MainResults.AdiabaticTrotterOptimization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical two-term estimate and Appendix F upper bound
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


/-- Equation (35) for the right-endpoint products in
(23)–(26). The constant is independent of the dimension,
sample count, duration, endpoints and gap. Even the
discretization-error assumption (33) can be omitted here. -/
theorem proposition_one (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hm : 0 < M) (ht : 0 < t) (hl : 0 < gap) (hx : gap ≤ ‖F-G‖)
    (hs : (‖F‖+3*‖F-G‖/2)*t < (M:ℝ)/4) (hd : DriveGap hf hg M i gap)
    (hd' : SplitGap hf hg (by positivity : 0 < t/M) M i gap) :
    totalTrotterError (idealSweep F G t M) (splitSweep F G t M) (level hf i) ≤
      249600*twoTermBound ‖F-G‖ ‖pfComm F G‖ M gap t := by
  refine (digital_bound hf hg hm ht hl hx (short_pulse hm hs) hd hd').trans ?_
  rw [twoTermBound,mul_add,mul_div_assoc]
  exact le_add_of_nonneg_right (by positivity)

/-- For the actual Trotterized evolution the simpler direct
bound also implies the larger squared-numerator estimate
used in Appendix F. No separate claim that the error
minimizes this bound is made. -/
theorem appendix_bound (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hm : 0 < M) (ht : 0 < t) (hl : 0 < gap) (hx : gap ≤ ‖F-G‖)
    (hs : (‖F‖+3*‖F-G‖/2)*t < (M:ℝ)/4)
    (hd : SplitGap hf hg (by positivity : 0 < t/M) M i gap) :
    trotterErr (splitSweep F G t M) (level hf i) (level hg i) ≤
      124800*errorBound ‖F-G‖ ‖pfComm F G‖ M gap t := by
  refine (split_bound hf hg hm ht hl hx (short_pulse hm hs) hd).trans ?_
  rw [errorBound,depthBound,div_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact le_add_of_nonneg_right (by positivity)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
