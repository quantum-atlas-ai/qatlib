/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.ExecutedCooling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Geometric fidelity convergence of DB-QITE

Theorems 2 and 17 of [GluzaEtAl2024ImagDBrak] apply to the same unitary
word as the energy estimate. A gap lower bound suffices. The bound for
each level retains the initial infidelity factor in the left half of
Eq. (201), which is essential when choosing the stopping level.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults

open Matrix Filter
open scoped Topology Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Spectral data of Theorem 17. A positive lower bound on excitation
energies certifies uniqueness of the zero-energy ground eigenvector. -/
structure DBQITEGround (lam : ι → ℝ) (z : ι) (Δ : ℝ) : Prop where
  zero : lam z = 0
  pos : 0 < Δ
  gap : ∀ i, i ≠ z → Δ ≤ lam i
  radius : 1 ≤ ‖diagHam lam‖

/-- The constant step of Eqs. (15) and (165), using the operator norm. -/
def dbqiteGapStep (lam : ι → ℝ) (Δ : ℝ) : ℝ :=
  Δ / (12 * ‖diagHam lam‖^3)

variable {lam : ι → ℝ} {z : ι} {Δ : ℝ}

namespace DBQITEGround

variable (hg : DBQITEGround lam z Δ)
include hg

/-- The assumed unique ground state determines a nonnegative spectral interval. -/
theorem band (i : ι) : lam i ∈ Set.Icc 0 ‖diagHam lam‖ := by
  refine ⟨?_, (le_abs_self _).trans (abs_le_diagHam_norm lam i)⟩
  by_cases hi : i = z
  · rw [hi, hg.zero]
  exact hg.pos.le.trans (hg.gap i hi)

/-- The radius hypothesis rules out the one-dimensional zero Hamiltonian,
so even a lower bound on the gap cannot exceed the norm. -/
theorem gap_le_radius : Δ ≤ ‖diagHam lam‖ := by
  by_contra! h
  have hzero (i : ι) : lam i = 0 := by
    by_cases hi : i = z
    · rw [hi, hg.zero]
    exact (h.not_ge ((hg.gap i hi).trans (hg.band i).2)).elim
  have hn : diagHam lam = 0 := by simp [diagHam, hzero]
  have hr := hg.radius
  rw [hn, norm_zero] at hr
  exact (not_le_of_gt zero_lt_one) hr

/-- The gap step is positive. -/
theorem step_pos : 0 < dbqiteGapStep lam Δ := by
  have hr : 0 < ‖diagHam lam‖ := lt_of_lt_of_le zero_lt_one hg.radius
  exact div_pos hg.pos (by positivity)

/-- The gap step lies within the cooling and fidelity regimes simultaneously. -/
theorem step_bound : dbqiteGapStep lam Δ * ‖diagHam lam‖^2 ≤ 1/12 := by
  have hr : 0 < ‖diagHam lam‖ := lt_of_lt_of_le zero_lt_one hg.radius
  rw [dbqiteGapStep, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hg.gap_le_radius (sq_nonneg ‖diagHam lam‖)]

/-- At any positive initial fidelity the infidelity multiplier is strictly
between zero and one. -/
theorem rate {F : ℝ} (hF : F ∈ Set.Ioc 0 1) :
    1 - dbqiteGapStep lam Δ * F * Δ ∈ Set.Ioo 0 1 := by
  have hsd := mul_pos hg.step_pos hg.pos
  have hL : Δ ≤ ‖diagHam lam‖^2 :=
    hg.gap_le_radius.trans (by nlinarith only [hg.radius])
  have hl := (mul_le_mul_of_nonneg_left hL hg.step_pos.le).trans hg.step_bound
  constructor
  · linarith only [hl, mul_le_of_le_one_right hsd.le hF.2]
  · linarith only [mul_pos hsd hF.1]

end DBQITEGround

/-- A one-step gain proportional to current fidelity times infidelity
propagates the initial error geometrically. This argument applies to both
the exact frozen rotation and the compiled group commutator. -/
theorem fidelity_sequence (F : ℕ → ℝ) (s Δ F₀ : ℝ) (hs : 0 ≤ s) (hΔ : 0 ≤ Δ)
    (hinit : 0 < F₀) (hF : ∀ k, F k ∈ Set.Icc 0 1) (hzero : F 0 = F₀)
    (hq : 1 - s * F₀ * Δ ∈ Set.Ioo (0 : ℝ) 1)
    (hstep : ∀ k, F k * (1 + s * Δ * (1 - F k)) ≤ F (k + 1)) :
    let q := 1 - s * F₀ * Δ
    q ∈ Set.Ioo 0 1 ∧ Monotone F ∧ ∀ k,
      1 - F k ≤ q^k * (1 - F₀) ∧
      F (k + 1) ≥ F k * (1 + s * Δ * (1 - F k)) ∧
      F k * (1 + s * Δ * (1 - F k)) ≥ 1 - q^k := by
  intro q
  change q ∈ Set.Ioo (0 : ℝ) 1 at hq
  have hmid (k) : F k ≤ F k * (1 + s * Δ * (1 - F k)) :=
    le_mul_of_one_le_right (hF k).1 (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hs hΔ) (sub_nonneg.mpr (hF k).2)))
  have hmono : Monotone F := monotone_nat_of_le_succ fun k => (hmid k).trans (hstep k)
  have hbound (k : ℕ) : 1 - F k ≤ q^k * (1 - F₀) := by
    induction k with
    | zero => simp [hzero]
    | succ k ih =>
      have h₀ : F₀ ≤ F k := hzero.symm.le.trans (hmono (Nat.zero_le k))
      have hp := mul_le_mul_of_nonneg_right h₀
        (mul_nonneg (mul_nonneg hs hΔ) (sub_nonneg.mpr (hF k).2))
      calc
        1 - F (k+1) ≤ q * (1 - F k) := by
          unfold q at *
          linarith only [hp, hstep k]
        _ ≤ q * (q^k * (1 - F₀)) := mul_le_mul_of_nonneg_left ih hq.1.le
        _ = q^(k+1) * (1 - F₀) := by rw [pow_succ']; ring
  refine ⟨hq, hmono, fun k => ⟨hbound k, hstep k, ?_⟩⟩
  have h₀ : 0 < F₀ := hinit
  have hm := mul_nonneg (pow_nonneg hq.1.le k) h₀.le
  linarith only [hm, hbound k, hmid k]

variable (hg : DBQITEGround lam z Δ) (x₀ : ι) (U₀ : unitaryGroup ι ℂ)
include hg

/-- One-step improvement on the actual circuit at every level, including
level zero. The conclusion remains valid at zero overlap. -/
theorem dbqiteRun_gap_gain (k : ℕ) :
    let s := dbqiteGapStep lam Δ
    let F := fun n => weight (dbqiteRun lam x₀ (fun _ => s) U₀ n) z
    F k * (1 + s * Δ * (1 - F k)) ≤ F (k + 1) := by
  dsimp only
  rw [dbqiteRun_succ]
  exact dbqite_fidelity_gain (dbqiteRun_isState lam x₀ _ U₀ k) hg.step_pos.le hg.radius
    z hg.zero hg.band hg.gap (hg.step_bound.trans (by norm_num))

/-- Theorem 2, Theorem 17 and the corrected Eq. (201) for the same
six-factor preparation. The infidelity starts at `1 - F₀`. Each lower bound
in Eq. (16) holds even when the initial preparation is already exact. -/
theorem dbqiteRun_fidelity (hinit : 0 < weight (U₀.val *ᵥ basisVec x₀) z) :
    let s := dbqiteGapStep lam Δ
    let F := fun n => weight (dbqiteRun lam x₀ (fun _ => s) U₀ n) z
    let F₀ := weight (U₀.val *ᵥ basisVec x₀) z
    let q := 1 - s * F₀ * Δ
    q ∈ Set.Ioo 0 1 ∧ Monotone F ∧ ∀ k,
      1 - F k ≤ q^k * (1 - F₀) ∧
      F (k + 1) ≥ F k * (1 + s * Δ * (1 - F k)) ∧
      F k * (1 + s * Δ * (1 - F k)) ≥ 1 - q^k := by
  intro s F F₀ q
  have hF (k) : F k ∈ Set.Icc 0 1 :=
    ⟨weight_nonneg _ z, weight_le_one (dbqiteRun_isState lam x₀ _ U₀ k) z⟩
  have hzero : F 0 = F₀ := by simp [F, F₀]
  have hq : q ∈ Set.Ioo 0 1 := hg.rate ⟨hinit, hzero.symm.le.trans (hF 0).2⟩
  have hstep (k) : F k * (1 + s * Δ * (1 - F k)) ≤ F (k + 1) :=
    dbqiteRun_gap_gain hg x₀ U₀ k
  exact fidelity_sequence F s Δ F₀ hg.step_pos.le hg.pos.le hinit hF hzero hq hstep

/-- Starting with any positive overlap, the actual output fidelity tends to
one. The reference vector can differ from the ground eigenvector. -/
theorem dbqiteRun_fidelity_tendsto (hinit : 0 < weight (U₀.val *ᵥ basisVec x₀) z) :
    Tendsto (fun k => fidelity (basisVec z)
      (dbqiteRun lam x₀ (fun _ => dbqiteGapStep lam Δ) U₀ k)) atTop (𝓝 1) := by
  simp only [fidelity_basisVec]
  obtain ⟨hq, _, hbound⟩ := dbqiteRun_fidelity hg x₀ U₀ hinit
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2
  have hl := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
    (hp.mul_const (1 - weight (U₀.val *ᵥ basisVec x₀) z))
  rw [zero_mul, sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun k => sub_le_comm.mp (hbound k).1)
    (fun k => weight_le_one (dbqiteRun_isState lam x₀ _ U₀ k) z)

end Qatlib.Papers.ImagDBrak24.MainResults
