/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Evolution
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential time for uniformly tracking the ground distribution

The proof compares actual root and weight probabilities at two nearby
parameters. It does not use a converse adiabatic theorem or infer a
necessary time for a task specified only at the final point.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

open Filter
open scoped Topology
variable {T ε θ r δ : ℝ}

/-- Uniform ℓ¹ tracking of the actual joint root and weight probabilities. -/
def TracksLaw (n : ℕ) (d T ε : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ x, Ground (bushHLam n d s) x ∧
    ∑ z, |‖run n d T s z‖^2 - (x z)^2| ≤ ε

/-- Euclidean tracking up to a possibly changing global phase. -/
def Tracks (n : ℕ) (d T ε : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ x, Ground (bushHLam n d s) x ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧ ‖run n d T s - c • ket x‖ ≤ ε

/-- Euclidean tracking implies joint probability tracking. -/
theorem tracks_law (ht : Tracks n d T ε) : TracksLaw n d T (2*ε) := by
  intro s hs
  obtain ⟨x,hx,c,hc,he⟩ := ht s hs
  have hn : ‖c • ket x‖ = 1 := by rw [norm_smul,hc,ket_unit hx.1,one_mul]
  have hh := (measurement (run_unit n d T s) hn).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))
  have hp (z : Site n) : ‖(c • ket x) z‖^2 = (x z)^2 := by
    change ‖c * ket x z‖^2 = _
    rw [norm_mul,hc,one_mul,ket_prob]
  exact ⟨x,hx,by simpa only [hp] using hh⟩

/-- A fixed change in the required measurement distribution implies
a physical time bound from the speed of the Schrödinger trajectory. -/
theorem required (hn : 1 ≤ n) (hd : 0 < d) (hu : strength n d ≤ n)
    (hT : 0 < T) (hs : s ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ) (ht : s+δ ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ x y, Ground (bushHLam n d s) x → Ground (bushHLam n d (s+δ)) y →
      θ ≤ ∑ z, |(x z)^2-(y z)^2|) (hc : TracksLaw n d T (θ/4)) :
    θ ≤ 8*n*T*δ := by
  obtain ⟨x,hx,h₁⟩ := hc s hs
  obtain ⟨y,hy,h₂⟩ := hc (s+δ) ht
  have hm := motion hn hd.le hu hT hs ht
  rw [add_sub_cancel_left,abs_of_pos hδ] at hm
  have hz := (measurement (run_unit n d T (s+δ)) (run_unit n d T s)).trans
    (mul_le_mul_of_nonneg_left hm (by norm_num))
  have he (a b u v : ℝ) : |a-b| ≤ |u-a|+|v-b|+|v-u| := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (u-a),neg_le_abs (u-a),
      le_abs_self (v-b),neg_le_abs (v-b),le_abs_self (v-u),neg_le_abs (v-u)]
  have hg := sum_le_sum (s := univ) (fun z _ =>
    he ((x z)^2) ((y z)^2) (‖run n d T s z‖^2) (‖run n d T (s+δ) z‖^2))
  rw [sum_add_distrib,sum_add_distrib] at hg
  linarith only [hg,h x y hx hy,h₁,h₂,hz]

private theorem absorb (hθ : 0 < θ) (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    ∃ B : ℝ, 1 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, 0 < T →
      θ ≤ 8*n*T*r^n → B^n ≤ T := by
  obtain ⟨B,hB,hv⟩ := exists_between (one_lt_inv₀ hr.1 |>.mpr hr.2)
  have hp : 0 < B := zero_lt_one.trans hB
  rw [inv_eq_one_div] at hv
  have hm : B*r < 1 := (lt_div_iff₀ hr.1).mp hv
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one 1
    (mul_nonneg hp.le hr.1.le) hm).const_mul 8
  simp only [pow_one,mul_zero] at hh
  refine ⟨B,hB,?_⟩
  filter_upwards [hh.eventually (gt_mem_nhds hθ)] with n hn
  change 8*((n:ℝ)*(B*r)^n) < θ at hn
  rw [mul_pow] at hn
  intro T hT ht
  apply le_of_mul_le_mul_left _ hθ
  linarith only [mul_le_mul_of_nonneg_right ht (pow_nonneg hp.le n),
    mul_le_mul_of_nonneg_right hn.le hT.le]

/-- Every positive multiplier bounded by a fixed D below one needs
exponential physical time for uniformly accurate probability tracking. -/
theorem law_time {D : ℝ} (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ B : ℝ, 1 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ d ∈ Set.Ioc (0:ℝ) D, ∀ T : ℝ, 0 < T → TracksLaw n d T ε → B^n ≤ T := by
  obtain ⟨θ,hθ,r,hr,h⟩ := rapid hD
  obtain ⟨B,hB,hb⟩ := absorb hθ hr
  refine ⟨θ/4,by positivity,B,hB,?_⟩
  filter_upwards [h,hb,eventually_ge_atTop 1] with n hu hm hn
  intro d hd T hT ht
  obtain ⟨hg,s,hs,hy,he⟩ := hu d hd
  exact hm _ hT (required hn hd.1 hg hT hs (pow_pos hr.1 n) hy he ht)

/-- Uniform tracking of the state in Section 2, allowing arbitrary
global phases, has the same exponential time obstruction. -/
theorem state_time {D : ℝ} (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ B : ℝ, 1 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ d ∈ Set.Ioc (0:ℝ) D, ∀ T : ℝ, 0 < T → Tracks n d T ε → B^n ≤ T := by
  obtain ⟨ε,hε,B,hB,h⟩ := law_time hD
  refine ⟨ε/2,half_pos hε,B,hB,?_⟩
  filter_upwards [h] with n hn
  intro d hd T hT ht
  exact hn d hd T hT (by simpa only [show 2*(ε/2) = ε by ring] using tracks_law ht)

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
