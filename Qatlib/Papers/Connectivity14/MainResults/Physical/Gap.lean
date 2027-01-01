/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Walk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real eigenvalues of a Laplacian with positive vertex weights

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

/-- The eigenvalue equation Lf = x Df, with D the diagonal of weights.
Taking all weights equal to one gives the ordinary Laplacian. -/
def weighted (H : Matrix ι ι ℂ) (d : ι → ℝ) (x : ℝ) (f : ι → ℂ) :=
  ∀ i, (H *ᵥ f) i = (x:ℂ) * d i * f i

/-- Set of positive real eigenvalues of the weighted problem. -/
def levels (H : Matrix ι ι ℂ) (d : ι → ℝ) : Set ℝ :=
  {x | 0 < x ∧ ∃ f : ι → ℂ, f ≠ 0 ∧ weighted H d x f}

/-- For a connected graph this is its algebraic connectivity. -/
def Gap (H : Matrix ι ι ℂ) (x : ℝ) :=
  IsLeast (levels H (fun _ => 1)) x

/-- Symmetric normalization by the exact graph degrees. -/
def normalized (H : Matrix ι ι ℂ) (d : ι → ℝ) : Matrix ι ι ℂ :=
  let D := Matrix.diagonal (fun i => (Real.sqrt (d i):ℂ)⁻¹)
  D * H * D

variable {D : ι → ℝ} {f : ι → ℂ}

/-- Recoding the eigenfunction by the square roots of the degrees. -/
def scaleBy (D : ι → ℝ) (f : ι → ℂ) (i : ι) := (Real.sqrt (D i):ℂ) * f i

/-- Decoding the new coordinates. -/
def scaleBack (D : ι → ℝ) (f : ι → ℂ) (i : ι) := (Real.sqrt (D i):ℂ)⁻¹ * f i

omit [Fintype ι] [DecidableEq ι] in
/-- Positivity is sufficient to invert the diagonal change. -/
theorem back_by (hd : ∀ i, 0 < D i) (f : ι → ℂ) :
    scaleBack D (scaleBy D f) = f := by
  ext1 i
  have hp := hd i
  exact inv_mul_cancel_left₀ (by positivity : (Real.sqrt (D i):ℂ) ≠ 0) _

omit [Fintype ι] [DecidableEq ι] in
/-- The other order of the two coordinate changes. -/
theorem by_back (hd : ∀ i, 0 < D i) (f : ι → ℂ) :
    scaleBy D (scaleBack D f) = f := by
  ext1 i
  have hp := hd i
  exact mul_inv_cancel_left₀ (by positivity : (Real.sqrt (D i):ℂ) ≠ 0) _

/-- The generalized equation is precisely the eigenvalue equation of
D^(-1/2) L D^(-1/2), including nonconstant vertex degrees. -/
theorem normalization_iff (hd : ∀ i, 0 < D i) :
    weighted (normalized H D) (fun _ => 1) x (scaleBy D f) ↔ weighted H D x f := by
  have hh : Matrix.diagonal (fun i => (Real.sqrt (D i):ℂ)⁻¹) *ᵥ scaleBy D f = f := by
    ext1 i
    rw [mulVec_diagonal]
    exact congrFun (back_by hd f) i
  refine forall_congr' fun i => ?_
  have hp := hd i
  have hs : (Real.sqrt (D i):ℂ)^2 = D i := by exact_mod_cast Real.sq_sqrt hp.le
  simp only [normalized,← mulVec_mulVec,hh,mulVec_diagonal,Complex.ofReal_one,mul_one,scaleBy]
  rw [← div_eq_inv_mul, div_eq_iff (by positivity : (Real.sqrt (D i):ℂ) ≠ 0)]
  rw [← hs]
  ring_nf

/-- The two computations give exactly the same set of positive levels. -/
theorem normalized_levels (H : Matrix ι ι ℂ) (hd : ∀ i, 0 < D i) :
    levels (normalized H D) (fun _ => 1) = levels H D := by
  ext x
  constructor
  · rintro ⟨hx,f,hf,hw⟩
    refine ⟨hx,scaleBack D f,?_,(normalization_iff hd).mp ?_⟩
    · intro h
      apply hf
      rw [← by_back hd f,h]
      ext1 i
      simp [scaleBy]
    · rwa [by_back hd]
  · rintro ⟨hx,f,hf,hw⟩
    refine ⟨hx,scaleBy D f,?_,(normalization_iff hd).mpr hw⟩
    intro h
    apply hf
    rw [← back_by hd f,h]
    ext1 i
    simp [scaleBack]

end Qatlib.Papers.Connectivity14.MainResults.Physical
