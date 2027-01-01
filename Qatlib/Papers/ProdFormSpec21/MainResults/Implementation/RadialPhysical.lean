/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialProp
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Proposition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit bounds for the projector errors of the implemented sweeps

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
open PhaseCircuit

/-- Both the total digitization error and the split evolution error under the same
path, gap and relative-error hypotheses. The conclusions concern the computed unitaries. -/
theorem digitized (hf : F.IsHermitian) (hg : G.IsHermitian)
    (h : AdiabaticConditions hf hg f t m i gap) :
    totalTrotterError (idealSweep F G t m) (splitSweep F G t m) (level hf i) ≤
      184*‖F-G‖^2/(t*gap^3) ∧
    trotterErr (splitSweep F G t m) (level hf i) (level hg i) ≤ 112*‖F-G‖^2/(t*gap^3) := by
  obtain ⟨ht,hm,hl,hd,hs,ha,hu,h₁,K,B,hk,hp,hr,hx,hy,hv,hw,h₂⟩ := h
  have he := h₂.discretized hm
  rw [← hw] at he
  refine ⟨physical_sum hf hg hm ht hl hd hs (fun s h => (ha.2.2 s h).2.2.2)
    hk hp hr hu hv (h₁.discretized hm) he,?_⟩
  have hb := split_budget hf hg hm ht hl hd hs hp (K₁:=deriv K) (K₂:=deriv (deriv K))
    (fun s h => ⟨(hr.2.2 s h).1,(hr.2.2 s h).2.1⟩)
  have hc := sampled_continuous hk hr ht hv (B:=sampled K t m) (by rw [hx,hy];exact he)
  rw [hx,hy,hw] at hc
  exact hc.trans ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring))

/-- The commutator-dependent contribution in (35) is dominated by one quarter of
the first term throughout the strict small-step regime. -/
theorem second_small (ht : 0 < t) (hm : 0 < M) (hl : 0 < gap)
    (hs : Timing.rate F G*t < M/4) :
    ‖pfComm F G‖^2*t/(M^2*gap^3) ≤ ‖F-G‖^2/(t*gap^3)/4 := by
  have hd : ‖F‖*t ≤ M/4 := by
    unfold Timing.rate at hs
    linarith only [hs,mul_nonneg (norm_nonneg (F-G)) ht.le]
  have hc : 2*‖pfComm F G‖*t ≤ M*‖F-G‖ := by
    linarith only [mul_le_mul_of_nonneg_right (endpoint_comm F G) ht.le,
      mul_le_mul_of_nonneg_right hd (norm_nonneg (F-G))]
  field_simp
  linarith only [pow_le_pow_left₀ (by positivity) hc 2]

/-- An explicit constant for the additive bound in (35) retaining both summands. -/
theorem additive (hf : F.IsHermitian) (hg : G.IsHermitian)
    (h : AdiabaticConditions hf hg f t m i gap) :
    totalTrotterError (idealSweep F G t m) (splitSweep F G t m) (level hf i) ≤
      184*twoTermBound ‖F-G‖ ‖pfComm F G‖ m gap t := by
  refine (digitized hf hg h).1.trans ?_
  have ht := h.1
  have hl := h.2.2.1
  rw [twoTermBound,mul_add,← mul_div_assoc]
  exact le_add_of_nonneg_right (by positivity)

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
