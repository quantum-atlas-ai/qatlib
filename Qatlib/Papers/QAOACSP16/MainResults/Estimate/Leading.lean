/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Estimate.Branches
public import Qatlib.Papers.QAOACSP16.MainResults.Estimate.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform lower bound for the selected monomial

One singleton term suffices. Every other singleton is nonnegative,
and terms involving at least two flips are charged two sine factors.
No girth or scope-injectivity assumption is used.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Estimate

open Readout

variable {V P : Type} [Fintype P] {m D k : ℕ} {A : Drive V P m}
variable {u : Fin m} {γ : ℝ}

/-- Second moments are nonnegative, including degenerate ones. -/
theorem second_nonneg (A : Drive V P m) (u : Fin m) : 0 ≤ A.second u :=
  Finset.sum_nonneg fun p _ => mul_nonneg ((A.law u).nonneg p) (sq_nonneg _)

/-- The first moment of the marked factor is the variance when
reading the same centered coefficient used for preparation. -/
theorem self_moment (A : Drive V P m) (u : Fin m) :
    moment A u (A.amplitude u) = A.second u := by
  simp only [moment,Drive.second,sq]

variable [DecidableEq V]

/-- Real contribution of the principal term at the selected support. -/
def lead (A : Drive V P m) (u : Fin m) (k : ℕ) (γ : ℝ) (F : Finset V) :=
  (weight (angle k) (A.support u) F *
    main A u (A.amplitude u) γ (A.support u) F).re

/-- The contribution from flipping a single marked spin has the
desired positive sign. -/
theorem lead_single (k : ℕ) (γ : ℝ) {v : V} (hv : v ∈ A.support u) :
    lead A u k γ {v} =
      Real.cos (2*angle k)^((A.support u).card-1) * Real.sin (2*angle k) *
      (2*γ*A.second u) * attenuation A γ (A.rest u {v}) := by
  have h : u ∈ A.crossed {v} := by rw [Drive.single];simp [Drive.atSite,hv]
  rw [lead,main,ite_eq_left ⟨rfl,h⟩,response,self_moment,weight,Finset.card_singleton,pow_one]
  simp only [← Complex.ofReal_pow,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
  ring

variable (ha : A.bounded) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
include ha hγ hγ'

/-- Only D other incident clauses can suppress the one-spin term. -/
theorem one_positive (hd : A.degree (D+1)) (hs : D * γ^2 ≤ 1)
    (hT : (A.support u).card ≤ k) {v : V} (hv : v ∈ A.support u) :
    (1/2:ℝ)^k * Real.sin (2*angle k) * (γ*A.second u) ≤ lead A u k γ {v} := by
  rw [lead_single k γ hv]
  have hn := second_nonneg A u
  have hsin := (mixer_bounds k).2.1
  have hcard : ((A.rest u {v}).card : ℝ) ≤ D := by exact_mod_cast A.rest_single hd hv
  have hl : 1/2 ≤ attenuation A γ (A.rest u {v}) := by
    refine le_trans ?_ (attenuation_range ha hγ hγ' _).1
    linarith [mul_le_mul_of_nonneg_right hcard (sq_nonneg γ)]
  have hc := cosine_power (show (A.support u).card - 1 ≤ k by omega)
  calc
    _ = (1/2:ℝ)^k * Real.sin (2*angle k) * (2*γ*A.second u) * (1/2) := by ring
    _ ≤ _ := by
      have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hsin.le)
        (show 0 ≤ 2*γ*A.second u by positivity)
      exact mul_le_mul hp hl (by norm_num) ((by positivity : 0 ≤ (1/2:ℝ)^k *
        Real.sin (2*angle k) * (2*γ*A.second u)).trans hp)

/-- A nonsingleton costs at most two powers of the small mixer sine. -/
theorem many_cost (k : ℕ) (u : Fin m) {F : Finset V} (hf : 2 ≤ F.card) :
    -(Real.sin (2*angle k)^2 * (2*(γ*A.second u))) ≤ lead A u k γ F := by
  have hn := second_nonneg A u
  have hs := (mixer_bounds k).2.1
  unfold lead
  have hw : ‖weight (angle k) (A.support u) F‖ ≤ Real.sin (2*angle k)^2 := by
    rw [weight_abs,abs_of_pos hs]
    exact (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))).trans
      (pow_le_pow_of_le_one hs.le (Real.sin_le_one _) hf)
  have hm : ‖main A u (A.amplitude u) γ (A.support u) F‖ ≤ 2*(γ*A.second u) := by
    unfold main
    split
    · obtain ⟨_,h₁,h₂⟩ := attenuation_range ha hγ hγ' (A.rest u F)
      rw [response,self_moment,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (by positivity),Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg h₁,mul_assoc 2]
      exact mul_le_of_le_one_right (by positivity) h₂
    · rw [norm_zero]
      positivity
  exact (abs_le.mp ((Complex.abs_re_le_norm _).trans (by
    rw [norm_mul]
    exact mul_le_mul hw hm (norm_nonneg _) (sq_nonneg _)))).1

end Qatlib.Papers.QAOACSP16.MainResults.Estimate
