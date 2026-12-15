/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Walks.WalkSearch.MnrsAmplify.InvariantReflection
public import Qatlib.Concepts.Search.Walks.WalkSearch.MnrsAmplify.Theorem3
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Born success and the abstract MNRS search bound

A separate initial draw is followed, upon failure, by preparation of the initial state.
Each quantum attempt applies the corresponding recursive iterate and projects onto the
unmarked space on failure. The squared norm of the unnormalized failure branch gives the
joint failure probability of the quantum attempts. This realizes the product used in
[MagniezNayakRolandSantha2011], Lemma 2 and Theorem 3, on an invariant workspace.
The ledger charges recursive reflection and phase-flip calls. Chain-specific state
preparation, measurement, and marked-label readout are external to this ledger.
-/

@[expose] public section

namespace Qatlib.Concepts.WalkSearch.MnrsAmplify

open Qatlib.Concepts.WalkSearch.MnrsAmplify
open scoped Real BigOperators

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- The unnormalized all-failure branch of the successive quantum attempts. -/
noncomputable def failureBranch (M : Submodule ℂ W) (A : ℕ → W ≃ₗᵢ[ℂ] W)
    (x : W) : ℕ → W
  | 0 => x
  | i + 1 => unmarkedPart M (A (i + 1) (failureBranch M A x i))

/-- The all-failure branch is the conditional attempt state scaled by the norm of the branch.
The identity includes a branch of probability zero. -/
theorem failure_branch_eq_smul_attempt (M : Submodule ℂ W) (A : ℕ → W ≃ₗᵢ[ℂ] W)
    (x : W) (hx : ‖x‖ = 1) (n : ℕ) :
    failureBranch M A x n = ‖failureBranch M A x n‖ • attemptState M A x n := by
  induction n with
  | zero => simp [failureBranch, attemptState, hx]
  | succ n ih =>
    have hstep : failureBranch M A x (n + 1) =
        ‖failureBranch M A x n‖ • unmarkedPart M (A (n + 1) (attemptState M A x n)) := by
      conv_lhs => rw [failureBranch, ih]
      simp only [unmarkedPart, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, smul_sub]
    rw [hstep, attemptState, leftoverState, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      smul_smul]
    by_cases hzero : unmarkedPart M (A (n + 1) (attemptState M A x n)) = 0
    · simp [hzero]
    · congr 1
      exact (mul_inv_cancel_right₀ (norm_ne_zero_iff.mpr hzero) _).symm

/-- The squared norm of the unnormalized branch equals the product of the conditional
failure factors. The zero-probability case requires no normalization assumption. -/
theorem failure_branch_norm_sq (M : Submodule ℂ W) (A : ℕ → W ≃ₗᵢ[ℂ] W)
    (x : W) (hx : ‖x‖ = 1) (n : ℕ) :
    ‖failureBranch M A x n‖ ^ 2 =
      ∏ i ∈ Finset.Icc 1 n, (1 - markedMass M (A i (attemptState M A x (i - 1)))) := by
  induction n with
  | zero => simp [failureBranch, hx]
  | succ n ih =>
    let y := failureBranch M A x n
    let v := A (n + 1) (attemptState M A x n)
    have hscale := failure_branch_eq_smul_attempt M A x hx n
    have hstep : failureBranch M A x (n + 1) = ‖y‖ • unmarkedPart M v := by
      conv_lhs => rw [failureBranch, hscale]
      simp only [unmarkedPart, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, smul_sub, v, y]
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ← ih, Nat.add_sub_cancel, hstep]
    change ‖‖y‖ • unmarkedPart M v‖ ^ 2 = ‖y‖ ^ 2 * (1 - markedMass M v)
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_pow]
    by_cases hy : y = 0
    · simp [hy]
    · congr 1
      have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
      have heq := congrArg norm hscale
      change ‖y‖ = ‖‖y‖ • attemptState M A x n‖ at heq
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)] at heq
      have hunit : ‖attemptState M A x n‖ = 1 := by
        apply mul_left_cancel₀ hn
        simpa only [mul_one] using heq.symm
      have hv : ‖v‖ = 1 := ((A (n + 1)).norm_map _).trans hunit
      have hp := Submodule.norm_sq_eq_add_norm_sq_starProjection v M
      rw [Submodule.starProjection_orthogonal_val] at hp
      change ‖v‖ ^ 2 = markedMass M v + ‖unmarkedPart M v‖ ^ 2 at hp
      rw [hv, one_pow] at hp
      linarith only [hp]

/-- Success is the complement of the joint failure of the initial draw and the quantum
attempts made with a fresh preparation. -/
noncomputable def bornSuccess (M : Submodule ℂ W) (A : ℕ → W ≃ₗᵢ[ℂ] W)
    (x : W) (n : ℕ) : ℝ :=
  1 - (1 - markedMass M x) * ‖failureBranch M A x n‖ ^ 2

/-- The Born probability of the sequential measurements agrees with the conditional
product formulation used in the tolerant amplification bound. -/
theorem born_success_eq_tolerant (M : Submodule ℂ W) (A : ℕ → W ≃ₗᵢ[ℂ] W)
    (x : W) (hx : ‖x‖ = 1) (n : ℕ) :
    bornSuccess M A x n = tolerantSuccess M A x n := by
  rw [bornSuccess, failure_branch_norm_sq M A x hx, tolerantSuccess]

/-- The ideal Grover angle at level `n` is in the target window, with every earlier
angle outside the window. -/
def FirstWindow (p : ℝ) (n : ℕ) : Prop :=
  (3 : ℝ) ^ n * Real.arcsin (Real.sqrt p) ∈ Set.Icc (π / 4) (3 * π / 4) ∧
    ∀ j < n, (3 : ℝ) ^ j * Real.arcsin (Real.sqrt p) ∉ Set.Icc (π / 4) (3 * π / 4)

/-- Every positive mass lower bound at most one determines a cutoff. The first crossing
of the lower endpoint cannot overshoot the upper endpoint because the angle triples. -/
theorem exists_first_window {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ n, FirstWindow ε n := by
  let a := Real.arcsin (Real.sqrt ε)
  have ha : 0 < a := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hε)
  have hex : ∃ n : ℕ, π / 4 ≤ (3 : ℝ) ^ n * a := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (π / 4 / a) (by norm_num : (1 : ℝ) < 3)
    exact ⟨n, le_of_lt ((div_lt_iff₀ ha).mp hn)⟩
  classical
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, ?_⟩, ?_⟩
  · cases he : Nat.find hex with
    | zero =>
      have hupper : a ≤ π / 2 := by
        simpa only [Real.arcsin_one] using Real.arcsin_le_arcsin
          (show Real.sqrt ε ≤ 1 by simpa using Real.sqrt_le_sqrt hε₁)
      simp only [pow_zero, one_mul]
      linarith only [hupper, Real.pi_pos, show a = Real.arcsin (Real.sqrt ε) from rfl]
    | succ n =>
      have hlt := not_le.mp (Nat.find_min hex (show n < Nat.find hex by omega))
      change (3 : ℝ) ^ n * a < π / 4 at hlt
      change (3 : ℝ) ^ (n + 1) * a ≤ 3 * π / 4
      rw [pow_succ, mul_assoc, mul_left_comm]
      linarith only [hlt]
  · intro j hj hmem
    exact Nat.find_min hex hj hmem.1

/-- Using only a lower bound on the nonzero marked mass, tolerant amplification has Born
success at least `1 / 12 - 3 * γ`, with the sum of all attempted recursive costs bounded by
the geometric budget. -/
theorem tolerant_raa (M Rs : Submodule ℂ W) (x : W) (hx : ‖x‖ = 1)
    (R : ℕ → W ≃ₗᵢ[ℂ] W) {γ ε : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1 / 40)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hmass : markedMass M x ≠ 0 → ε ≤ markedMass M x)
    (n : ℕ) (hwin : FirstWindow ε n) (h : InvariantSchedule M Rs x R γ (max n 1))
    (costR : ℕ → ℝ) (costMark c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hcost : ∀ i, 1 ≤ i → i ≤ max n 1 → costR i ≤ c₁ * Real.log (1 / betaAt γ i))
    (hmark : costMark ≤ c₂) :
    (markedMass M x ≠ 0 →
      1 / 12 - 3 * γ ≤ bornSuccess M (raaUnitary (markedFlip M) R) x (max n 1)) ∧
      (∑ i ∈ Finset.Icc 1 (max n 1), raaCost costR costMark i) ≤
        2 * 3 ^ n * (c₁ * (Real.log (1 / γ) + 3) + c₂) := by
  rw [born_success_eq_tolerant M _ x hx]
  exact mnrs_tolerant_raa_lemma_two W M (markedFlip M)
    (fun _ hz => marked_flip_apply_of_mem M hz)
    (fun _ hz => marked_flip_apply_of_mem_orthogonal M hz)
    x hx γ hγ hγ₁ ε hε hε₁ hmass n R c₁ c₂ hc₁ hc₂ costR costMark Rs
    h.initial_mem h.project_mem h.layer_mem h.fixes_previous
    (fun i hi hn _ hz _ => reflection_error_le Rs _ _ (h.residual_le i hi hn) hz)
    hcost hmark hwin.1 hwin.2

/-- At error parameter `1 / 72`, the abstract search has zero Born success for zero
initial marked mass and success at least `1 / 24` otherwise. Its recursive cost has a
geometric bound and an inverse-square-root bound when update and checking prices are supplied. -/
theorem abstract_search (M Rs : Submodule ℂ W) (x : W) (hx : ‖x‖ = 1)
    (R : ℕ → W ≃ₗᵢ[ℂ] W) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hmass : markedMass M x ≠ 0 → ε ≤ markedMass M x)
    (n : ℕ) (hwin : FirstWindow ε n) (h : InvariantSchedule M Rs x R (1 / 72) (max n 1))
    (costR : ℕ → ℝ) (costMark c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hcost : ∀ i, 1 ≤ i → i ≤ max n 1 → costR i ≤ c₁ * Real.log (1 / betaAt (1 / 72) i))
    (hmark : costMark ≤ c₂) :
    let success := bornSuccess M (raaUnitary (markedFlip M) R) x (max n 1)
    let cost := ∑ i ∈ Finset.Icc 1 (max n 1), raaCost costR costMark i
    (markedMass M x = 0 → success = 0) ∧
      (markedMass M x ≠ 0 → 1 / 24 ≤ success) ∧
      cost ≤ 2 * 3 ^ n * (c₁ * (Real.log 72 + 3) + c₂) ∧
      ∀ U C δ : ℝ, 0 < δ → 0 ≤ C → c₁ ≤ 2 * U / Real.sqrt δ → c₂ ≤ C →
        cost ≤ 99 * (1 / Real.sqrt ε) * ((1 / Real.sqrt δ) * U + C) := by
  dsimp only
  obtain ⟨hs, hc⟩ := tolerant_raa M Rs x hx R (by norm_num : (0 : ℝ) < 1 / 72)
    (by norm_num) hε hε₁ hmass n hwin h costR costMark c₁ c₂ hc₁ hc₂ hcost hmark
  have hbudget : (∑ i ∈ Finset.Icc 1 (max n 1), raaCost costR costMark i) ≤
      2 * 3 ^ n * (c₁ * (Real.log 72 + 3) + c₂) := by
    simpa only [show (1 : ℝ) / (1 / 72) = 72 by norm_num] using hc
  refine ⟨?_, ?_, hbudget, ?_⟩
  · intro hz
    rw [born_success_eq_tolerant M _ x hx]
    exact mnrs_zero_mass_tolerant_success M (markedFlip M)
      (fun _ hw => marked_flip_apply_of_mem_orthogonal M hw) x hx hz R
      (max n 1) h.fixes_previous
  · intro hp
    have hb := hs hp
    norm_num at hb ⊢
    exact hb
  · intro U C δ hδ hC hU hcc
    exact hbudget.trans (mnrs_order_form_cost ε c₁ c₂ U C δ n hε hε₁
      hc₁ hc₂ hwin.1.2 hδ hC hU hcc)

end Qatlib.Concepts.WalkSearch.MnrsAmplify
