/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Principal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Summing the restored contributions for a fixed input

One singleton is kept. Other singletons are nonnegative, and each
larger subset uses at least two powers of the mixer sine.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Boundary

open Readout Estimate PredicateFour.Typicality PredicateFour.CSPModel Greedy

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] {m k D : ℕ}
  (A : Drive V P m) (γ : ℝ) (ω : Fin m → P)

/-- Uniform cost of all nonsingleton responses, including their
realized amplitude rather than an expectation of it. -/
theorem large_subset (hγ : 0 ≤ γ) (k : ℕ) (i : Fin m) {F : Finset V} (hf : 2 ≤ F.card) :
    -(Real.sin (2*angle k)^2 * (2*(γ*A.amplitude i (ω i)^2))) ≤ principal A γ ω k i F := by
  rw [principal]
  split
  next =>
    rw [tangent_self]
    have hw : ‖weight (angle k) (A.support i) F‖ ≤ Real.sin (2*angle k)^2 := by
      rw [weight_abs,abs_of_pos (mixer_bounds k).2.1]
      exact (mul_le_of_le_one_left (pow_nonneg (mixer_bounds k).2.1.le _)
        (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))).trans
        (pow_le_pow_of_le_one (mixer_bounds k).2.1.le (Real.sin_le_one _) hf)
    have h (x : V → Bool) : |(weight (angle k) (A.support i) F *
        plane A γ (A.crossed F) ω x * Complex.I).re| ≤ Real.sin (2*angle k)^2 := by
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_mul, norm_mul, plane_norm, Complex.norm_I, mul_one, mul_one]
      exact hw
    have b := mul_le_mul_of_nonneg_left (abs_le.mp (abs_average uniformCube h)).1
      (show 0 ≤ 2*γ*A.amplitude i (ω i)^2 by positivity)
    exact le_trans (by apply le_of_eq; ring) b
  exact neg_nonpos.mpr (by positivity)

/-- Lower bound on the linear response of any one physical input. -/
theorem retain (ha : A.bounded) (hi : Function.Injective A.support)
    (hd : A.degree D) (hs : D*γ^2 ≤ 1) (hγ : 0 ≤ γ) {i : Fin m}
    (hw : (A.support i).card ≤ k) :
    gain k * (γ*A.amplitude i (ω i)^2) ≤
      ∑ F ∈ (A.support i).powerset, principal A γ ω k i F := by
  obtain ⟨v,hv⟩ := A.active i
  let S := (A.support i).powerset
  let x := γ*A.amplitude i (ω i)^2
  let good := (1/2:ℝ)^k * Real.sin (2*angle k) * x
  let bad := Real.sin (2*angle k)^2 * (2*x)
  have hv' : ({v} : Finset V) ∈ S :=
    Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hv)
  have ht := (mixer_bounds k).2.1
  have hx : 0 ≤ x := by unfold x; positivity
  have hg : 0 ≤ good := by unfold good; positivity
  have hb : 0 ≤ bad := by unfold bad; positivity
  have hn : S.card ≤ 2^k := by exact_mod_cast branches A hw
  calc
    _ ≤ good - S.card * bad := budget hn hx
    _ = ∑ F ∈ S, ((if F = {v} then good else 0) - bad) := by
      rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',ite_eq_left hv',
        Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro F hF
      by_cases h : F = {v}
      · subst F
        rw [ite_eq_left rfl]
        exact (sub_le_self _ hb).trans (singleton_gain A γ ω ha hi hd hs hγ hw hv)
      rw [ite_eq_right h,zero_sub]
      by_cases hc : 2 ≤ F.card
      · exact large_subset A γ ω hγ k i hc
      have ht' := Finset.mem_powerset.mp hF
      rcases Nat.eq_zero_or_pos F.card with he|he
      · have he' := Finset.card_eq_zero.mp he
        have hz : i ∉ A.crossed ∅ := by simp [Drive.crossed]
        rw [he',principal,ite_eq_right hz]
        exact neg_nonpos.mpr hb
      obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp (show F.card = 1 by omega)
      exact (neg_nonpos.mpr hb).trans (hg.trans (singleton_gain A γ ω ha hi hd hs hγ hw
        (Finset.singleton_subset_iff.mp ht')))

end Qatlib.Papers.QAOACSP16.MainResults.Boundary
