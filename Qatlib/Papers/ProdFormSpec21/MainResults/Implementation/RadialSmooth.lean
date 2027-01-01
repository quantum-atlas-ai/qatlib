/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialRestore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Smooth generator representatives and derivatives on the full closed interpolation interval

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


/-- The acceleration integral varies continuously with the interpolation parameter. -/
theorem continuous_acceleration (hn : ‖direct F G y s-1‖ < 1) :
    ContinuousAt (fun x => acceleration (direct F G y x) (velocity F G y x)
      (curvature F G y x)) s := by
  have hc : ContinuousAt (fun x => ‖direct F G y x-1‖) s :=
    ((velocity_rule F G y s).continuousAt.sub continuousAt_const).norm
  apply parameter_continuous (L₁:=fun x =>
    second (direct F G y x) (velocity F G y x) (curvature F G y x))
  filter_upwards [hc.eventually (gt_mem_nhds hn)] with x hx
  intro t ht
  have hl := continuous_pair (velocity_rule F G y x).continuousAt hx ht
  have hg : ContinuousAt (fun z : ℝ × ℝ => velocity F G y z.1) (x,t) :=
    (curvature_rule F G y x).continuousAt.comp (x:=(x,t)) (f:=Prod.fst) (g:=velocity F G y) continuousAt_fst
  have hy : ContinuousAt (fun z : ℝ × ℝ => curvature F G y z.1) (x,t) :=
    (curvature_continuous F G y x).comp (x:=(x,t)) (f:=Prod.fst) (g:=curvature F G y) continuousAt_fst
  have hj : ContinuousAt (fun z : ℝ × ℝ => 2*z.2) (x,t) :=
    continuousAt_const.mul continuousAt_snd
  exact (hl.mul (hy.sub (hj.smul ((hg.mul hl).mul hg)))).mul hl

/-- Continuity of the second derivative path requires no gap hypothesis. -/
theorem second_continuous (hn : ‖direct F G y s-1‖ < 1) :
    ContinuousAt (secondPath F G y) s := by
  have hc := continuous_acceleration hn
  unfold secondPath recover rotate
  fun_prop

/-- Simultaneous physical paths with the principal branch selected at every real parameter
and both derivatives realized on the entire interpolation interval. -/
theorem smooth_solution (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hy : 0 < y) (hb : radius F G*y < 1/4) :
    ∃ K : ℝ → Matrix (Fin D) (Fin D) ℂ, (∀ s, (K s).IsHermitian) ∧
      EffectivePath F G y K ∧ ContinuousOn (secondPath F G y) (Icc (0:ℝ) 1) ∧
      ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt K (slope F G y s) s ∧
        HasDerivAt (slope F G y) (secondPath F G y s) s := by
  choose K he using fun s => effective_exists (pulse_unitary hf hg y (y*s)) hy
  have hh (s) (hs : s ∈ Icc (0:ℝ) 1) := (neighbourhood hf hg hs hy hb).1
  refine ⟨K,fun s => (he s).1,fun s _ => he s,
    fun s hs => (second_continuous ((hh s hs).trans (by norm_num))).continuousWithinAt,?_⟩
  intro s hs
  have hn := (hh s hs).trans (by norm_num : (1:ℝ)/4 < 1)
  refine ⟨(slope_rule hn).congr_of_eventuallyEq ?_,secondPath_rule hn⟩
  have hc : ContinuousAt (fun x => ‖direct F G y x-1‖) s :=
    ((velocity_rule F G y s).continuousAt.sub continuousAt_const).norm
  filter_upwards [hc.eventually (gt_mem_nhds (hh s hs))] with x hx
  exact (restore (he x) hy hx).symm

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
