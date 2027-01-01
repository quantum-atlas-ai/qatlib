/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.CoefficientStep
public import Qatlib.Papers.SwitchAdiab12.MainResults.ProjectionEstimate
public import Qatlib.Papers.SwitchAdiab12.MainResults.CommutatorEstimate
public import Qatlib.Papers.SwitchAdiab12.MainResults.BlockEstimate

@[expose] public section

/-!
# Gevrey control of the actual expansion

We prove [ElgartHagedorn2012SwitchAdiab, Lemma III.1] with the stated
constants by strong induction on 2n+k. At a fixed time only the derivative
bounds of H at that time enter the proof. The endpoint hypothesis is
needed only to extend interval estimates to the whole line.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch

open Filter Set

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : Branch E)

open Majorant

private theorem step {α ρ : ℝ} (hα : 1 ≤ α) (hρ : 2 ≤ ρ) (hg : A.gap ≤ 1)
    (s : ℝ) (hh : ∀ l, 1 ≤ l → ‖iteratedDeriv l A.H s‖ ≤ input α ρ l)
    (n k : ℕ) (ih : ∀ i l, 2 * i + l < 2 * n + k →
      ‖iteratedDeriv l (A.B i) s‖ ≤ bound α ρ A.gap i l) :
    ‖iteratedDeriv k (A.B n) s‖ ≤ bound α ρ A.gap n k := by
  by_cases hn : 0 < n + k
  · let X := iteratedDeriv k (A.B n) s
    have hb : ‖X‖ ≤ ‖X - A.P s * X - X * A.P s‖ +
        A.gap⁻¹ * ‖A.H s * X - X * A.H s‖ := (A.isolated s).split_estimate X
    have hp := A.projection_defect s n k hn _ ih
    have hc := A.commutator_estimate α ρ s n k hh (fun l hl => ih n l (by omega))
    have ht := hb.trans (add_le_add hp hc)
    dsimp only [X] at ht
    cases n with
    | zero =>
      rw [A.zero_target, norm_zero, mul_zero, add_zero] at ht
      exact ht.trans (projection_step hα (by linarith) A.gap_pos hg k (by omega))
    | succ n =>
      rw [A.target_norm, ← add_assoc] at ht
      refine ht.trans (le_trans (add_le_add le_rfl ?_)
        (coefficient_step hα hρ A.gap_pos hg n k))
      exact mul_le_mul_of_nonneg_left (ih n (k + 1) (by omega)) (inv_nonneg.mpr A.gap_pos.le)
  · rw [show n = 0 by omega, show k = 0 by omega, iteratedDeriv_zero, B_zero, bound_zero]
    exact (A.isolated s).proj_norm.le

/-- Pointwise derivative bound with the stronger penalty 121⁻ⁿ. Given α ≥ 1,
radius ρ ≥ 2, gap at most one and positive-order Hamiltonian norms bounded by
(ρ/2)ᵏ k^(αk) at s, it applies to every coefficient n and derivative k there. -/
theorem coefficient_bound {α ρ : ℝ} (hα : 1 ≤ α) (hρ : 2 ≤ ρ) (hg : A.gap ≤ 1)
    (s : ℝ) (hh : ∀ l, 1 ≤ l → ‖iteratedDeriv l A.H s‖ ≤ input α ρ l) (n k : ℕ) :
    ‖iteratedDeriv k (A.B n) s‖ ≤ bound α ρ A.gap n k := by
  suffices h : ∀ d i l : ℕ, 2 * i + l = d →
      ‖iteratedDeriv l (A.B i) s‖ ≤ bound α ρ A.gap i l from h _ n k rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i l he
    exact A.step hα hρ hg s hh i l fun j t ht => ih _ (ht.trans_eq he) j t rfl

private theorem input_all {α C R : ℝ} (hC : 1 ≤ C) (hR : 0 ≤ R)
    (h : A.expansion.IsGevrey α C R) (s : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ‖iteratedDeriv k A.H s‖ ≤ input α (2 * C * R) k := by
  refine le_trans ?_ (input_le α hC hR k hk)
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact h.2.2.2 k hk s hs
  have he : deriv A.H =ᶠ[𝓝 s] fun _ => (0 : (E →L[ℂ] E)) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with t ht
    by_contra hn
    exact ht (h.2.2.1 hn)
  obtain _ | k := k
  · omega
  rw [iteratedDeriv_succ', he.iteratedDeriv_eq k]
  have hC₀ : 0 < C := by linarith
  rw [show iteratedDeriv k (fun _ : ℝ => (0 : (E →L[ℂ] E))) s = 0 by simp, norm_zero]
  positivity

/-- Under Definition I.3 with α, C and R at least one and gap at most one,
every actual coefficient derivative satisfies the geometric majorant on the whole line. -/
theorem gevrey_bound {α C R : ℝ} (hα : 1 ≤ α) (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hg : A.gap ≤ 1) (h : A.expansion.IsGevrey α C R) (n k : ℕ) (s : ℝ) :
    ‖iteratedDeriv k (A.B n) s‖ ≤ bound α (2 * C * R) A.gap n k :=
  A.coefficient_bound hα (by nlinarith) hg s (A.input_all hC (by linarith) h s) n k

/-- Lemma III.1 for the uniquely constructed adiabatic coefficients in the
operator norm. The denominator is (10n+0.3)² and the inverse gap exponent is
2n+k, with the paper's constants C and R unchanged. -/
theorem lemma_III_1 {α C R : ℝ} (hα : 1 ≤ α) (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hg : A.gap ≤ 1) (h : A.expansion.IsGevrey α C R) (n k : ℕ) (s : ℝ) :
    ‖iteratedDeriv k (A.B n) s‖ ≤ (1 / (10 * (n : ℝ) + 0.3) ^ 2) *
      (A.gap⁻¹) ^ (2 * n + k) *
      (2 * C * R * (↑(k + 3 * n : ℕ) : ℝ) ^ (2 * α)) ^ (k + 3 * n) :=
  (A.gevrey_bound hα hC hR hg h n k s).trans
    (printed α (by nlinarith) A.gap_pos n k)

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch
