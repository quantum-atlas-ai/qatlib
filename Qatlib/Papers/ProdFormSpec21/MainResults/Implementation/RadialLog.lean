/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialDerivative
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialContinuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# First and second derivatives of the matrix logarithm inside the unit ball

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


/-- Logarithm defined by integration along the chord. -/
def logarithm (W : Matrix (Fin D) (Fin D) ℂ) := ∫ t in (0:ℝ)..1, integrand W t

/-- The linear part of the matrix logarithm at W in the direction X. -/
def differential (W X : Matrix (Fin D) (Fin D) ℂ) := ∫ t in (0:ℝ)..1, first W X t

/-- Acceleration of the logarithm on a path with first derivative X and second derivative Y. -/
def acceleration (W X Y : Matrix (Fin D) (Fin D) ℂ) := ∫ t in (0:ℝ)..1, second W X Y t

/-- The inverse factors depend continuously on both parameters. -/
theorem continuous_pair (h : ContinuousAt f s) (hn : ‖f s-1‖ < 1)
    (ht : τ ∈ Icc (0:ℝ) 1) :
    ContinuousAt (fun z : ℝ × ℝ => left (f z.1) z.2) (s,τ) :=
  continuous_left (h.comp (f:=Prod.fst) continuousAt_fst) continuousAt_snd hn ht

/-- Differentiation of the logarithm on a one-parameter path. -/
theorem logarithm_rule (hf : ∀ᶠ x in 𝓝 s, HasDerivAt f (g x) x ∧ ContinuousAt g x)
    (hn : ‖f s-1‖ < 1) : HasDerivAt (fun x => logarithm (f x)) (differential (f s) (g s)) s := by
  apply parameter_rule (L₁:=fun x => integrand (f x)) (N₁:=fun x => first (f x) (g x))
  have hc : ContinuousAt (fun x => ‖f x-1‖) s :=
    (hf.self_of_nhds.1.continuousAt.sub continuousAt_const).norm
  filter_upwards [hf,hc.eventually (gt_mem_nhds hn)] with x hh hx
  intro t ht
  have hl := continuous_pair hh.1.continuousAt hx ht
  have hw : ContinuousAt (fun z : ℝ × ℝ => f z.1) (x,t) :=
    hh.1.continuousAt.comp (f:=Prod.fst) continuousAt_fst
  have hg : ContinuousAt (fun z : ℝ × ℝ => g z.1) (x,t) :=
    hh.2.comp (f:=Prod.fst) continuousAt_fst
  exact ⟨(hw.sub continuousAt_const).mul hl,(hl.mul hg).mul hl,first_rule hh.1 hx ht⟩

/-- The ordered product in the second derivative is justified by differentiation
under the integral on a neighbourhood of the point. -/
theorem differential_rule (hf : ∀ᶠ x in 𝓝 s,
    HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧ ContinuousAt f₂ x)
    (hn : ‖f s-1‖ < 1) :
    HasDerivAt (fun x => differential (f x) (f₁ x)) (acceleration (f s) (f₁ s) (f₂ s)) s := by
  apply parameter_rule (L₁:=fun x => first (f x) (f₁ x))
    (N₁:=fun x => second (f x) (f₁ x) (f₂ x))
  have hc : ContinuousAt (fun x => ‖f x-1‖) s :=
    (hf.self_of_nhds.1.continuousAt.sub continuousAt_const).norm
  filter_upwards [hf,hc.eventually (gt_mem_nhds hn)] with x hh hx
  intro t ht
  have hl := continuous_pair hh.1.continuousAt hx ht
  have hg : ContinuousAt (fun z : ℝ × ℝ => f₁ z.1) (x,t) :=
    hh.2.1.continuousAt.comp (f:=Prod.fst) continuousAt_fst
  have hy : ContinuousAt (fun z : ℝ × ℝ => f₂ z.1) (x,t) :=
    hh.2.2.comp (f:=Prod.fst) continuousAt_fst
  have hj : ContinuousAt (fun z : ℝ × ℝ => 2*z.2) (x,t) :=
    continuousAt_const.mul continuousAt_snd
  exact ⟨(hl.mul hg).mul hl,(hl.mul (hy.sub (hj.smul ((hg.mul hl).mul hg)))).mul hl,
    second_rule hh.1 hh.2.1 hx ht⟩

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
