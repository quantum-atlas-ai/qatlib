/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialRestore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Matching both derivatives of any admissible effective path at all parameters

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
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


namespace Radial

open Set Filter MeasureTheory
open scoped Topology
variable {P Q R S U V W X Y Z F₁ F₂ G₁ G₂ : Matrix (Fin D) (Fin D) ℂ}
variable {p q w M d c b z ρ τ : ℝ}
variable {f g f₁ f₂ f₃ K K₁ K₂ : ℝ → Matrix (Fin D) (Fin D) ℂ}


/-- Agreement on the closed interval implies equality of derivatives even at its endpoints. -/
theorem derivative_eq (h : EqOn f g (Icc (0:ℝ) 1)) (hs : s ∈ Icc (0:ℝ) 1)
    (hf : HasDerivAt f X s) (hg : HasDerivAt g Y s) : X = Y := by
  have hh := uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1) s hs
  have ht : HasDerivWithinAt f Y (Icc (0:ℝ) 1) s :=
    hg.hasDerivWithinAt.congr_of_mem (fun _ hz => h hz) hs
  exact (hf.hasDerivWithinAt.derivWithin hh).symm.trans (ht.derivWithin hh)

/-- A differentiable effective path satisfying the principal spectral definition only
on the interpolation interval already has the stated two derivatives there. -/
theorem derivatives (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hy : 0 < y) (hb : radius F G*y < 1/4)
    (he : EffectivePath F G y K)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt K (K₁ x) x ∧ HasDerivAt K₁ (K₂ x) x) :
    EqOn K₁ (slope F G y) (Icc 0 1) ∧ EqOn K₂ (secondPath F G y) (Icc 0 1) := by
  have hh (s) (hs : s ∈ Icc (0:ℝ) 1) := (neighbourhood hf hg hs hy hb).1
  have hn (s) (hs : s ∈ Icc (0:ℝ) 1) := (hh s hs).trans (by norm_num : (1:ℝ)/4 < 1)
  have ha : EqOn K (path F G y) (Icc 0 1) :=
    fun s hs => (restore (he s hs) hy (hh s hs)).symm
  have h₁ : EqOn K₁ (slope F G y) (Icc 0 1) :=
    fun s hs => derivative_eq ha hs (hd s hs).1 (slope_rule (hn s hs))
  exact ⟨h₁,fun s hs => derivative_eq h₁ hs (hd s hs).2 (secondPath_rule (hn s hs))⟩

/-- The target line and its gap do not enter the normalized derivative formulas. -/
theorem norms (hf : F.IsHermitian) (hg : G.IsHermitian) (hy : 0 < y)
    (hb : radius F G*y < 1/4) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖slope F G y s‖ = ‖rate (reverse F G y s) (axis F G)‖ ∧
    ‖secondPath F G y s‖ = y * ‖turn (reverse F G y s) (axis F G) (arc F G)‖ := by
  have hv : head F y s ∈ unitaryGroup _ ℂ := hamiltonianEvolution_unitary hf _
  obtain ⟨hw,hq⟩ := neighbourhood hf hg hs hy hb
  have hu : ‖head F y s*tail G y s-1‖ < 1 := hw.trans (by norm_num)
  have hr : ‖tail G y s*head F y s-1‖ < 1 := hq.trans (by norm_num)
  constructor
  · rw [slope,recover_norm hy,direct,velocity,rate_eq hv hu hr hy.le,
      mul_div_cancel_left₀ _ hy.ne']
    rfl
  rw [secondPath,recover_norm hy,direct,velocity,curvature,turn_eq hv hu hr,reverse]
  field_simp

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
