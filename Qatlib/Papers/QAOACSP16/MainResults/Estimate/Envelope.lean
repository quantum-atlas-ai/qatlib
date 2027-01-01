/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Estimate.Factors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Products of the neighboring responses

A product of averaged cosines can be retained exactly, including
when several clauses have the same support. The residual error
has one quadratic marked contribution and one quartic term per
unmarked neighbor.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Estimate

open Readout PredicateFour.Typicality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype P] {m : ℕ} {A : Drive V P m}
variable {u : Fin m} {b : P → ℝ} {γ : ℝ}

/-- The register-independent product of averaged cosines. -/
def attenuation (A : Drive V P m) (γ : ℝ) (I : Finset (Fin m)) : ℝ :=
  ∏ i ∈ I, A.cosine i γ

/-- Linear response after keeping the exact attenuation product. -/
def response (A : Drive V P m) (u : Fin m) (b : P → ℝ) (γ : ℝ) (I : Finset (Fin m)) : ℂ :=
  Complex.I * (↑(2*γ*moment A u b) : ℂ) * attenuation A γ I

/-- A single averaged cosine belongs to the unit interval and
loses no more than γ²/2. -/
theorem cosine_range (ha : A.bounded) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (i : Fin m) :
    1 - γ^2/2 ≤ A.cosine i γ ∧ A.cosine i γ ∈ Set.Icc (0:ℝ) 1 := by
  have hl : 1 - γ^2/2 ≤ A.cosine i γ := by
    calc
      _ = ∑ p, (A.law i).prob p * (1 - γ^2/2) := by
        rw [← Finset.sum_mul,(A.law i).sum_one,one_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ ((A.law i).nonneg p)
        have hx : |2*γ*A.amplitude i p| ≤ γ := by
          rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*γ)]
          linarith [mul_le_mul_of_nonneg_left (ha i p) hγ]
        have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
        rw [sq_abs] at hs
        exact le_trans (by linarith) Real.one_sub_sq_div_two_le_cos
  refine ⟨hl,by nlinarith,?_⟩
  exact (Finset.sum_le_sum fun p _ =>
    mul_le_of_le_one_right ((A.law i).nonneg p) (Real.cos_le_one _)).trans_eq (A.law i).sum_one

/-- The attenuation lies in [0,1], with an additive lower bound
that is useful in a one-site flip. -/
theorem attenuation_range (ha : A.bounded) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (I : Finset (Fin m)) :
    1 - I.card * (γ^2/2) ≤ attenuation A γ I ∧
      attenuation A γ I ∈ Set.Icc (0:ℝ) 1 := by
  induction I using Finset.induction_on with
  | empty => simp [attenuation]
  | @insert i s hi ih =>
    obtain ⟨hl,h₁,h₂⟩ := cosine_range ha hγ hγ' i
    obtain ⟨hr,h₃,h₄⟩ := ih
    rw [show attenuation A γ (insert i s) = A.cosine i γ * attenuation A γ s by
      rw [attenuation,Finset.prod_insert hi];rfl,Finset.card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one]
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₄)],
      mul_nonneg h₁ h₃,(mul_le_of_le_one_right h₁ h₄).trans h₂⟩

/-- All the actual neighbor phases also have product norm at most one. -/
theorem cloud_unit (A : Drive V P m) (γ : ℝ) (I : Finset (Fin m)) (x : V → Bool) :
    ‖A.cloud γ I x‖ ≤ 1 :=
  product_unit I _ fun _ => norm_mean _ fun _ => (Complex.norm_exp_I_mul_ofReal _).le

/-- Error from approximating the full cloud of independent terms. -/
theorem cloud_error (ha : A.bounded) (hc : A.centered) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (I : Finset (Fin m)) (x : V → Bool) :
    ‖A.cloud γ I x - (attenuation A γ I : ℂ)‖ ≤ I.card * γ^3 := by
  rw [Drive.cloud,attenuation,Complex.ofReal_prod]
  apply product_error I _ _ _ _ (fun i => unmarked_error ha hc hγ hγ' i x)
  · exact fun i => norm_mean _ fun p => (Complex.norm_exp_I_mul_ofReal _).le
  · intro i
    obtain ⟨_,h₁,h₂⟩ := cosine_range ha hγ hγ' i
    rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₁]

/-- Combined error with the additional factor γ from the linear
response multiplying the errors of the neighboring clauses. -/
theorem product_response (ha : A.bounded) (hc : A.centered)
    (hb : ∀ p, |b p| ≤ 1) (hz : (A.law u).expect b = 0)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (I : Finset (Fin m)) (x : V → Bool) :
    ‖A.marked u b γ x * A.cloud γ I x -
      response A u b γ I * charFun (A.support u) x‖ ≤ γ^2 + I.card * γ^4 := by
  let L := Complex.I * (↑(2*γ*moment A u b) : ℂ) * charFun (A.support u) x
  have hl : ‖L‖ ≤ γ := by
    simp only [L,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      Walsh.abs_char,mul_one]
    simpa only [abs_mul] using moment_bound ha hb hγ u
  let F := A.cloud γ I x
  let G := (attenuation A γ I : ℂ)
  rw [show A.marked u b γ x * F - response A u b γ I * charFun (A.support u) x =
      (A.marked u b γ x - L) * F + L * (F - G) by unfold L G response; ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (cloud_unit A γ I x)).trans
      (marked_error ha hb hz hγ hγ' x)
  · rw [norm_mul]
    exact (mul_le_mul hl (cloud_error ha hc hγ hγ' I x) (norm_nonneg _) hγ).trans_eq (by ring)

end Qatlib.Papers.QAOACSP16.MainResults.Estimate
