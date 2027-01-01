/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.ClosedTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Attainable approximations to the strict lower envelope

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


namespace Timing

open Set Filter
open scoped Topology
variable {M d c b J H : ℝ}


/-- A fraction of the boundary time pays at most the reciprocal fraction
of the boundary value. -/
theorem scaled (h : F ≠ G) (hm : 0 < M) (hg : 0 < gap)
    (hx : 0 < x) (hu : x < 1) :
    x*edge F G M ∈ allowed F G M ∧
    proxy F G M gap (x*edge F G M) ≤ price F G gap/M/x := by
  have he : 0 < edge F G M := div_pos hm (mul_pos (by norm_num) (rate_pos h))
  have ht : x*edge F G M < edge F G M := mul_lt_of_lt_one_left he hu
  rw [interval h,← evaluate h hm]
  refine ⟨⟨mul_pos hx he,ht⟩,?_⟩
  have hs : 3*‖pfComm F G‖*(x*edge F G M)/(2*M) ≤ 3*‖pfComm F G‖*edge F G M/(2*M) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.le (by positivity)) (by positivity)
  unfold proxy errorBound depthBound
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl _) hs) 2) (by positivity))
    (by positivity)).trans_eq ?_
  ring

/-- Choose the midpoint of two admissibility thresholds as a fraction of the boundary. -/
def trial (F G : Matrix (Fin D) (Fin D) ℂ) (M gap ε : ℝ) :=
  ((price F G gap/M/ε+1)/2)*edge F G M

/-- The trial time achieves every strictly larger tolerance without a compactness argument. -/
theorem attain (h : F ≠ G) (hm : 0 < M) (hg : 0 < gap)
    (he : price F G gap/M < ε) :
    trial F G M gap ε ∈ allowed F G M ∧ proxy F G M gap (trial F G M gap ε) < ε := by
  have hp := div_pos (price_pos h hg) hm
  have hε := hp.trans he
  have hh : price F G gap/M/ε < 1 := (div_lt_one hε).mpr he
  have hx : 0 < (price F G gap/M/ε+1)/2 := by positivity
  obtain ⟨ht,hu⟩ := scaled h hm hg hx (by linarith)
  refine ⟨ht,hu.trans_lt ((div_lt_iff₀ hx).mpr ?_)⟩
  field_simp
  linarith only [(div_lt_iff₀ hm).mp he]

/-- Exact greatest lower bound of the Appendix F scalar expression over
the strict small-step interval. No admissible time attains this bound. -/
theorem envelope (h : F ≠ G) (hm : 0 < M) (hg : 0 < gap) :
    IsGLB (proxy F G M gap '' allowed F G M) (price F G gap/M) ∧
      price F G gap/M ∉ proxy F G M gap '' allowed F G M := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact (above h hm hg ht).le
  · intro z hz
    by_contra! he
    obtain ⟨ht,hu⟩ := attain h hm hg he
    exact hu.not_ge (hz (mem_image_of_mem _ ht))
  rintro ⟨t,ht,he⟩
  exact (above h hm hg ht).ne he.symm

end Timing

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
