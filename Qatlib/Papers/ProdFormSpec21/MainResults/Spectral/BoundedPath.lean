/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.PathControl
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An endpoint extension of a bounded Hamiltonian path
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
variable {i j : Fin D} {J : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Set Filter
open scoped Topology
variable {K K₁ K₂ P₁ R₁ A₁ U₁ : ℝ → Matrix (Fin D) (Fin D) ℂ} {η : ℝ → ℝ}


/-- The one-sided bound in the path data gives ordinary continuity. -/
theorem ControlledPath.continuous (h : ControlledPath K) : ContinuousOn K (Icc (0:ℝ) 1) := by
  have hl : LipschitzOnWith 12 K (Icc (0:ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,Real.dist_eq]
    norm_num
    rcases le_total x y with hxy | hyx
    · rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact h.2.2 _ hx _ hy hxy
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h.2.2 _ hy _ hx hyx
  exact hl.continuousOn

/-- An extension of a generator which agrees throughout the closed
simulation interval. Outside it the value at the closest endpoint
is used to handle ordinary derivatives at the endpoints. -/
def extendedPath (K : ℝ → Matrix (Fin D) (Fin D) ℂ) (s : ℝ) :=
  K (max 0 (min s 1))

/-- The extension has the same uniform bound and is continuous
on the real line. -/
theorem ControlledPath.extension (h : ControlledPath K) :
    Continuous (extendedPath K) ∧ (∀ s, ‖extendedPath K s‖ ≤ 4) ∧
      ∀ s ∈ Icc (0:ℝ) 1, extendedPath K s = K s := by
  have hi (s : ℝ) : max 0 (min s 1) ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
  have hc : Continuous fun s : ℝ => max 0 (min s 1) :=
    continuous_const.max (continuous_id.min continuous_const)
  exact ⟨h.continuous.comp_continuous hc hi,fun s => h.2.1 _ (hi s),
    fun s hs => by rw [extendedPath,min_eq_left hs.2,max_eq_right hs.1]⟩

/-- The physical generator factor has norm equal to the duration. -/
theorem speed_norm (ht : 0 ≤ t) : ‖speed t‖ = t := by
  simp [speed,Real.norm_eq_abs,abs_of_nonneg ht]

/-- Uniform linear growth of the scaled Schrödinger vector field
for short durations, even on the extension of the path. -/
theorem ControlledPath.speed_bound (h : ControlledPath K) (ht : 0 ≤ t)
    (h' : t ≤ 1/256) (s : ℝ) (X : Matrix (Fin D) (Fin D) ℂ) :
    ‖speed t • (extendedPath K s * X)‖ ≤ (1/64:ℝ)*‖X‖ := by
  rw [norm_smul,speed_norm ht]
  refine (mul_le_mul_of_nonneg_left (norm_mul_le _ _) ht).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul h' (h.extension.2.1 s)
    (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)) (norm_nonneg _)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
