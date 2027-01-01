/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialBranch
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.PulseSecond
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two explicit derivatives of the physical pulse product at fixed duration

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


/-- The left factor of the pulse product. -/
def head (F : Matrix (Fin D) (Fin D) ℂ) (y s : ℝ) := HamiltonianEvolution F (y-y*s)

/-- The right factor of the pulse product. -/
def tail (G : Matrix (Fin D) (Fin D) ℂ) (y s : ℝ) := HamiltonianEvolution G (y*s)

/-- The product in the implementation order. -/
def direct (F G : Matrix (Fin D) (Fin D) ℂ) (y s : ℝ) := head F y s * tail G y s

/-- The product in the frame of the first pulse. -/
def reverse (F G : Matrix (Fin D) (Fin D) ℂ) (y s : ℝ) := tail G y s * head F y s

/-- First, duration-independent direction between the pulses. -/
def axis (F G : Matrix (Fin D) (Fin D) ℂ) := rotate (G-F)

/-- Second, duration-independent direction between the pulses. -/
def arc (F G : Matrix (Fin D) (Fin D) ℂ) :=
  axis F G * rotate G - rotate F * axis F G

/-- First path derivative of the product. -/
def velocity (F G : Matrix (Fin D) (Fin D) ℂ) (y s : ℝ) :=
  y • (head F y s * axis F G * tail G y s)

/-- Second path derivative of the product. -/
def curvature (F G : Matrix (Fin D) (Fin D) ℂ) (y s : ℝ) :=
  y^2 • (head F y s * arc F G * tail G y s)

/-- The first pulse shortens with s, including for negative y. -/
theorem head_rule (F : Matrix (Fin D) (Fin D) ℂ) (y s : ℝ) :
    HasDerivAt (head F y) ((-y) • (head F y s * rotate F)) s := by
  have hd : HasDerivAt (fun x => y-y*x) (-y) s := by
    simpa using ((hasDerivAt_id' s).const_mul y).const_sub y
  exact (linear_path F (y-y*s)).1.scomp s hd

/-- The second pulse increases with the opposite coefficient. -/
theorem tail_rule (G : Matrix (Fin D) (Fin D) ℂ) (y s : ℝ) :
    HasDerivAt (tail G y) (y • (rotate G * tail G y s)) s := by
  have hd : HasDerivAt (fun x => y*x) y s := by simpa using (hasDerivAt_id' s).const_mul y
  have he := (linear_path G (y*s)).1.scomp s hd
  rwa [(linear_path G (y*s)).2] at he

/-- The exact chronological product gives the stated first derivative. -/
theorem velocity_rule (F G : Matrix (Fin D) (Fin D) ℂ) (y s : ℝ) :
    HasDerivAt (direct F G y) (velocity F G y s) s := by
  convert! (head_rule F y s).mul (tail_rule G y s) using 1
  simp only [velocity,axis,rotate_sub,mul_sub,sub_mul,Matrix.smul_mul,Matrix.mul_smul,
    mul_assoc]
  module

/-- The two endpoint terms in the second derivative carry the fixed middle direction. -/
theorem curvature_rule (F G : Matrix (Fin D) (Fin D) ℂ) (y s : ℝ) :
    HasDerivAt (velocity F G y) (curvature F G y s) s := by
  convert! (((head_rule F y s).mul_const (axis F G)).mul (tail_rule G y s)).const_smul y using 1
  simp only [curvature,arc,Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub,
    mul_assoc]
  module

/-- The second derivative is continuous over the entire real line. -/
theorem curvature_continuous (F G : Matrix (Fin D) (Fin D) ℂ) (y s : ℝ) :
    ContinuousAt (curvature F G y) s := by
  have h₁ := (head_rule F y s).continuousAt
  have h₂ := (tail_rule G y s).continuousAt
  unfold curvature
  fun_prop

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
