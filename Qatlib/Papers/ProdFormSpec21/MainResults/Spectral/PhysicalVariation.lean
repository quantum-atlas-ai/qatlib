/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Checking the physical first and second variation hypotheses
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


/-- The exact right-endpoint steps have the required finite
differences. The bound retains the actual endpoint distance. -/
theorem exact_variation (hf : F.IsHermitian) (hg : G.IsHermitian) (M : ℕ)
    (hδ : 0 < δ) (hs : 2*δ*‖F-G‖ ≤ 1) :
    Variation (exactStep F G δ M) M δ ‖F-G‖ := by
  let H := fun n => drive F G (sampleAt M n)
  have hh (n : ℕ) : (H n).IsHermitian := drive_hermitian hf hg _
  constructor
  · intro n _
    have he := hermitian_evolution_noncommuting_stability_fintype (H (n+1)) (H n)
      δ (hh _) (hh _)
    rw [abs_of_pos hδ,show ‖H (n+1)-H n‖ = _ from drive_distance F G M n] at he
    exact he.trans_eq (by ring)
  intro n _
  have hd : H (n+2)-H (n+1) = H (n+1)-H n :=
    (drive_increment F G M (n+1)).trans (drive_increment F G M n).symm
  have he := affine_second (hh _) (hh _) (hh _) hd hδ.le
  rw [show ‖H (n+2)-H (n+1)‖ = _ from drive_distance F G M (n+1)] at he
  refine he.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ δ*(1/(M:ℝ))^2*‖F-G‖)]

/-- Adjacent split samples differ by the transfer of
exactly one subdivision of the pulse duration. -/
theorem split_next (F G : Matrix (Fin D) (Fin D) ℂ) (δ : ℝ) (M n : ℕ) :
    splitStep F G δ M (n+1) =
      pulse F G δ (δ*sampleAt M n+δ*(1/(M:ℝ))) := by
  rw [splitStep,sample_next,mul_add]

/-- The true Trotterized path satisfies the same variation
bounds as the unsplit path under the short-pulse condition. -/
theorem split_variation (hf : F.IsHermitian) (hg : G.IsHermitian) (M : ℕ)
    (hδ : 0 < δ) (hs : δ*(‖F‖+‖G‖) ≤ 1) :
    Variation (splitStep F G δ M) M δ ‖F-G‖ := by
  have hh : 0 ≤ δ*(1/(M:ℝ)) := by positivity
  constructor
  · intro n _
    rw [split_next]
    exact pulse_first hf hg δ _ hh
  intro n _
  rw [split_next F G δ M (n+1),sample_next,mul_add,split_next]
  refine (pulse_second hf hg δ (δ*sampleAt M n) hh).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ δ*(1/(M:ℝ))^2*‖F-G‖)]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
