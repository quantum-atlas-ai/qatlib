/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.AdiabaticBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integration of the physical moving-frame derivative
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


/-- The corrected observable has a derivative bounded by
four times the source integrand divided by the total
duration. -/
theorem instantaneous_bound (hk : ∀ s, (K s).IsHermitian)
    (h : SmoothGap hk i K₁ K₂ η) (ht : 0 < t)
    (hu : Propagates K U₁ t) (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ Y, HasDerivAt (transported hk i K₁ U₁ t) Y s ∧
      ‖Y‖ ≤ (4/t)*pathRate K₁ K₂ η s := by
  obtain ⟨hd,he,hg,hg'⟩ := h.2.2 s hs
  obtain ⟨Y,hy,hn⟩ := wave_derivative hk hg hg' hd he
  refine ⟨_,transported_derivative hk ht hg hg' hd (hu.2 s hs) hy,?_⟩
  have hv := hu.unitary hk hs
  have hw : (U₁ s)ᴴ ∈ unitaryGroup (Fin D) ℂ := by
    rw [mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose,conjTranspose_conjTranspose]
    exact mem_unitaryGroup_iff.mp hv
  rw [CStarRing.norm_mul_mem_unitary _ hv,CStarRing.norm_mem_unitary_mul _ hw,
    norm_smul,reciprocal_speed ht,pathRate]
  refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 1/t)).trans ?_
  have h₁ : 0 ≤ 1/t*(‖K₂ s‖/η s^2) := by positivity
  simp only [div_eq_mul_inv] at h₁ ⊢
  linarith only [h₁]

/-- Integrating the moving-frame derivative yields an
intertwining estimate between the corrected endpoints. -/
theorem corrected_transport (hk : ∀ s, (K s).IsHermitian)
    (h : SmoothGap hk i K₁ K₂ η) (ht : 0 < t)
    (hu : Propagates K U₁ t) :
    ‖correctedLine hk i K₁ t 1*U₁ 1-U₁ 1*correctedLine hk i K₁ t 0‖ ≤
      (4/t)*∫ s in (0:ℝ)..1, pathRate K₁ K₂ η s := by
  have hc : ContinuousOn (fun s => (4/t)*pathRate K₁ K₂ η s) (Icc (0:ℝ) 1) :=
    continuousOn_const.mul (path_rate_continuous h)
  have hh := integrated_bound hc
    (fun s hs => instantaneous_bound hk h ht hu hs)
  have hv := hu.unitary hk (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  rw [← CStarRing.norm_mem_unitary_mul _ hv,transported,transported,
    hu.1,conjTranspose_one,one_mul,mul_one,mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
    show U₁ 1*(U₁ 1)ᴴ = 1 from mem_unitaryGroup_iff.mp hv,one_mul,
    intervalIntegral.integral_const_mul] at hh
  exact hh

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
