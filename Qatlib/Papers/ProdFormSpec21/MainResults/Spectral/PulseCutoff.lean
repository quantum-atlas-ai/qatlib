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
# The actual quarter-step cutoff at every interpolation point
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


/-- The physical short-pulse condition of Proposition 1,
expressed at duration δ = T/M. -/
def ShortPulse (F G : Matrix (Fin D) (Fin D) ℂ) (δ : ℝ) :=
  δ*(‖F‖+3*‖F-G‖/2) < 1/4

/-- The strict inequality on total time yields the same
inequality on the actual duration of a sample. -/
theorem short_pulse (hm : 0 < M)
    (hs : (‖F‖+3*‖F-G‖/2)*t < (M:ℝ)/4) : ShortPulse F G (t/M) := by
  rw [ShortPulse,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith only [hs]

/-- The single printed cutoff implies all generator and
variation cutoffs used to analyze the two evolutions. -/
theorem ShortPulse.bounds (hs : ShortPulse F G δ) (hδ : 0 < δ) :
    δ*(‖F‖+‖F-G‖) ≤ 1/4 ∧ 2*δ*‖F-G‖ ≤ 1 ∧ δ*(‖F‖+‖G‖) ≤ 1 ∧ δ*‖F-G‖ ≤ 1 := by
  have hh : ‖G‖ ≤ ‖F‖+‖F-G‖ := by
    have ha := norm_sub_le_norm_sub_add_norm_sub G F 0
    rw [sub_zero,sub_zero,norm_sub_rev] at ha
    linarith only [ha]
  unfold ShortPulse at hs
  have hn := mul_nonneg hδ.le (norm_nonneg F)
  have hd := mul_nonneg hδ.le (norm_nonneg (F-G))
  have hm := mul_le_mul_of_nonneg_left hh hδ.le
  exact ⟨by linarith only [hs,hd],by linarith only [hs,hn],
    by linarith only [hs,hm,hd],by linarith only [hs,hn]⟩

/-- Under the cutoff the unperturbed path has small
generator norm at every sample. -/
theorem ShortPulse.drive (hs : ShortPulse F G δ) (hδ : 0 < δ)
    (hm : 0 < M) (hn : n ≤ M) :
    δ*‖Spectral.drive F G (sampleAt M n)‖ ≤ 1/4 :=
  (mul_le_mul_of_nonneg_left (drive_norm F G (sample_interval hm hn).1
    (sample_interval hm hn).2) hδ.le).trans (hs.bounds hδ).1

/-- For each split sample the distance to the identity is
bounded via its left endpoint and the physical pulse rate. -/
theorem ShortPulse.split (hs : ShortPulse F G δ) (hδ : 0 < δ)
    (hf : F.IsHermitian) (hg : G.IsHermitian) (hm : 0 < M) (hn : n ≤ M) :
    ‖splitStep F G δ M n - 1‖ ≤ 1/4 := by
  obtain ⟨h₀,h₁⟩ := sample_interval hm hn
  have he := pulse_first hf hg δ 0 (mul_nonneg hδ.le h₀)
  rw [zero_add,show pulse F G δ 0 = HamiltonianEvolution F δ by simp [pulse]] at he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (HamiltonianEvolution F δ) _).trans ?_
  refine (add_le_add he (identity_distance hf hδ.le)).trans ?_
  linarith only [(hs.bounds hδ).1,
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hδ.le h₁) (norm_nonneg (F-G))]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
