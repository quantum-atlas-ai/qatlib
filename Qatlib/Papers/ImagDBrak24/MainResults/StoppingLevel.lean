/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.GeometricFidelity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A stopping certificate and charge for the executed DB-QITE circuit

Corollary 18 of [GluzaEtAl2024ImagDBrak] uses a ceiling to convert a
geometric fidelity estimate to a circuit level. The ceiling contributes
a factor of at most three to the cost. All counts refer to the literal
unfolded word including adjoints. A depth estimate requires explicit
prices for each preparation, Hamiltonian pulse and reference phase.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults

open Matrix
open Qatlib.Papers.GroundDBrak24.MainResults.FoldedQueries
open Qatlib.Papers.RiemannQITE25.MainResults.Word

/-- The stopping level of Eq. (204), returning zero if the target has
already been met. Here `q` multiplies the infidelity at each step. -/
def dbqiteLevels (F₀ Fth q : ℝ) : ℕ :=
  if Fth ≤ F₀ then 0 else ⌈Real.log ((1 - Fth) / (1 - F₀)) / Real.log q⌉₊

variable {F₀ Fth q : ℝ}

/-- Minimality with respect to the geometric certificate. The actual state
may reach the requested fidelity earlier. -/
theorem dbqiteLevels_le_iff (h₀ : F₀ ≤ 1) (hth : Fth < 1) (hq : q ∈ Set.Ioo 0 1)
    (k : ℕ) : dbqiteLevels F₀ Fth q ≤ k ↔ q^k * (1 - F₀) ≤ 1 - Fth := by
  unfold dbqiteLevels
  split
  next h =>
    exact iff_of_true (Nat.zero_le _) ((mul_le_of_le_one_left (sub_nonneg.mpr h₀)
      (pow_le_one₀ hq.1.le hq.2.le)).trans (sub_le_sub_left h 1))
  next h =>
    have hp := sub_pos.mpr ((lt_of_not_ge h).trans hth)
    have ht := sub_pos.mpr hth
    rw [Nat.ceil_le, div_le_iff_of_neg (Real.log_neg hq.1 hq.2), ← Real.log_pow,
      Real.log_le_log_iff (pow_pos hq.1 _) (div_pos ht hp), le_div_iff₀ hp]

/-- Exact rounding loss in Eqs. (205)–(207). The logarithm bound replaces
the small-step approximation by an inequality valid for all `0 < q < 1`. -/
theorem dbqiteLevels_power (hup : F₀ < Fth) (hth : Fth < 1) (hq : q ∈ Set.Ioo 0 1) :
    let R := (1 - F₀)/(1 - Fth)
    (3 : ℝ)^dbqiteLevels F₀ Fth q ≤ 3 * R^(Real.log 3 / (1 - q)) ∧
      3 * R^(Real.log 3 / (1 - q)) ≤ 3 * R^(2 / (1 - q)) := by
  intro R
  have hp := sub_pos.mpr (hup.trans hth)
  have ht := sub_pos.mpr hth
  have hR : 1 ≤ R := (one_le_div ht).mpr (sub_le_sub_left hup.le _)
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hx := Real.log_nonneg hR
  have hd := sub_pos.mpr hq.2
  have hy := Real.log_neg hq.1 hq.2
  have hl : 1 - q ≤ -Real.log q := by linarith only [Real.log_le_sub_one_of_pos hq.1]
  have h3 : Real.log 3 ≤ 2 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]
  refine ⟨?_, mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hR (div_le_div_of_nonneg_right h3 hd.le)) (by norm_num)⟩
  have hratio : Real.log ((1 - Fth) / (1 - F₀)) / Real.log q =
      Real.log R / (-Real.log q) := by
    unfold R
    rw [Real.log_div ht.ne' hp.ne', Real.log_div hp.ne' ht.ne', div_neg, ← neg_div, neg_sub]
  have hk : (dbqiteLevels F₀ Fth q : ℝ) ≤ Real.log R / (1 - q) + 1 := by
    rw [dbqiteLevels, ite_eq_right (not_le.mpr hup), hratio]
    exact (Nat.ceil_lt_add_one (div_nonneg hx (neg_nonneg.mpr hy.le))).le.trans
      (add_le_add_left (div_le_div_of_nonneg_left hx hd hl) 1)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) (by positivity), Real.log_rpow hR']
  apply (mul_le_mul_of_nonneg_right hk (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3))).trans
  exact le_of_eq (by ring)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {lam : ι → ℝ} {z : ι} {Δ : ℝ}

section Execution

variable (hg : DBQITEGround lam z Δ) (x₀ : ι) (U₀ : unitaryGroup ι ℂ)
  (hinit : 0 < weight (U₀.val *ᵥ basisVec x₀) z)
include hg hinit

/-- The actual circuit reaches the target at the level certified by Eq. (204),
including a level-zero stop. Its three exact counts refer to this same word. -/
theorem dbqiteRun_stopping (hth : Fth < 1) :
    let s := dbqiteGapStep lam Δ
    let F₀ := weight (U₀.val *ᵥ basisVec x₀) z
    let k := dbqiteLevels F₀ Fth (1 - s * F₀ * Δ)
    let w := prepareWord gcStep (fun _ => s) k
    Fth ≤ fidelity (basisVec z) (dbqiteRun lam x₀ (fun _ => s) U₀ k) ∧
      count .warm w = 3^k ∧ count .hamiltonian w + 1 = 3^k ∧
      2 * count .diagonal w + 1 = 3^k := by
  intro s F₀ k w
  have h₀ : F₀ ≤ 1 := by
    simpa [F₀] using weight_le_one (dbqiteRun_isState lam x₀ (fun _ => s) U₀ 0) z
  obtain ⟨hq, _, hbound⟩ := dbqiteRun_fidelity hg x₀ U₀ hinit
  have hcert := (dbqiteLevels_le_iff h₀ hth hq k).mp le_rfl
  refine ⟨?_, gc_word_counts (fun _ => s) k⟩
  rw [fidelity_basisVec]
  have hk : 1 - weight (dbqiteRun lam x₀ (fun _ => s) U₀ k) z ≤ 1 - Fth :=
    (hbound k).1.trans hcert
  linarith only [hk]

/-- A target above the initial fidelity incurs the following total charge
at the certified level. The prices include inverse calls, with no assumption
about the cost of preparing the input state. -/
theorem dbqiteRun_charge (hup : weight (U₀.val *ᵥ basisVec x₀) z < Fth)
    (hth : Fth < 1) (a b c : ℕ) :
    let s := dbqiteGapStep lam Δ
    let F₀ := weight (U₀.val *ᵥ basisVec x₀) z
    let k := dbqiteLevels F₀ Fth (1 - s * F₀ * Δ)
    let w := prepareWord gcStep (fun _ => s) k
    let R := (1 - F₀)/(1 - Fth)
    Fth ≤ fidelity (basisVec z) (dbqiteRun lam x₀ (fun _ => s) U₀ k) ∧
      (charge a b c w : ℝ) ≤
        3/2 * (2*(a:ℝ) + 2*b + c) * R^(Real.log 3 / (s*F₀*Δ)) := by
  intro s F₀ k w R
  refine ⟨(dbqiteRun_stopping hg x₀ U₀ hinit hth).1, ?_⟩
  have hq : 1 - s * F₀ * Δ ∈ Set.Ioo 0 1 := hg.rate ⟨hinit, (hup.trans hth).le⟩
  have hp := (dbqiteLevels_power hup hth hq).1
  rw [sub_sub_cancel] at hp
  have he : 2 * (charge a b c w : ℝ) + (2 * b + c) =
      (3 : ℝ)^k * (2*a + 2*b + c) := by
    exact_mod_cast gc_word_charge (fun _ => s) k a b c
  have hm := mul_le_mul_of_nonneg_right hp (show (0:ℝ) ≤ 2*a + 2*b + c by positivity)
  change (3 : ℝ)^k * (2*a + 2*b + c) ≤ 3 * R^(Real.log 3 / (s*F₀*Δ)) *
    (2*a + 2*b + c) at hm
  linarith only [he, hm, Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) c]

end Execution

open Qatlib.Foundations.PureStateMath

/-- Corollary 18 with a uniform constant for `n` qubits. The price of each
query kind, including the initial unitary, must be at most `C n`. With
sequential depth upper bounds as prices the charge bounds that schedule.
Synthesis of the three primitive queries remains an external input. -/
theorem dbqiteRun_linear_depth {n : ℕ} {ham : Reg n → ℝ} {target : Reg n}
    (hg : DBQITEGround ham target Δ) (x₀ : Reg n) (U₀ : unitaryGroup (Reg n) ℂ)
    (hinit : 0 < weight (U₀.val *ᵥ basisVec x₀) target)
    (hup : weight (U₀.val *ᵥ basisVec x₀) target < Fth) (hth : Fth < 1)
    {a b c C : ℕ} (ha : a ≤ C*n) (hb : b ≤ C*n) (hc : c ≤ C*n) :
    let s := dbqiteGapStep ham Δ
    let F₀ := weight (U₀.val *ᵥ basisVec x₀) target
    let k := dbqiteLevels F₀ Fth (1 - s * F₀ * Δ)
    let w := prepareWord gcStep (fun _ => s) k
    let R := (1 - F₀)/(1 - Fth)
    Fth ≤ fidelity (basisVec target) (dbqiteRun ham x₀ (fun _ => s) U₀ k) ∧
      (charge a b c w : ℝ) ≤ 15/2 * C * n * R^(2 / (s*F₀*Δ)) := by
  intro s F₀ k w R
  obtain ⟨hsuccess, hcost⟩ := dbqiteRun_charge hg x₀ U₀ hinit hup hth a b c
  refine ⟨hsuccess, hcost.trans ?_⟩
  have hR : 1 ≤ R := (one_le_div (sub_pos.mpr hth)).mpr (sub_le_sub_left hup.le _)
  have hsd : 0 < s*F₀*Δ := mul_pos (mul_pos hg.step_pos hinit) hg.pos
  have hlog : Real.log 3 ≤ 2 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]
  have hscale : 3/2 * (2*(a:ℝ) + 2*b + c) ≤ 15/2 * C * n := by
    have ha' : (a:ℝ) ≤ C * (n:ℝ) := by exact_mod_cast ha
    have hb' : (b:ℝ) ≤ C * (n:ℝ) := by exact_mod_cast hb
    have hc' : (c:ℝ) ≤ C * (n:ℝ) := by exact_mod_cast hc
    linarith only [ha', hb', hc']
  exact mul_le_mul hscale
    (Real.rpow_le_rpow_of_exponent_le hR (div_le_div_of_nonneg_right hlog hsd.le))
    (Real.rpow_nonneg (zero_le_one.trans hR) _) (by positivity)

end Qatlib.Papers.ImagDBrak24.MainResults
