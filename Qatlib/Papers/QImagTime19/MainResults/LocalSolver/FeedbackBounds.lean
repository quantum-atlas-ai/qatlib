/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.Feedback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# How reconstruction on the actual state affects all QITE prefixes

This bound distinguishes measured-state clustering from the
ideal-state clustering in Eq. (24) of arXiv:1901.07653v3.
The measured-state result retains the step-size dependence in the
geometric sum. In particular the amplification exponent for `nm`
updates with `τ = β/n` is at most `2βm`, with no further factor of `n`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter

open LatticeSupport CorrelationStep
open LatticeEvolution (index radius)

private theorem recurrence {E : ℕ → ℝ} {L : ℕ} {a b : ℝ}
    (h₀ : E 0 = 0) (ha : 0 ≤ a)
    (h : ∀ s < L, E (s+1) ≤ a * E s + b) :
    ∀ s ≤ L, E s ≤ b * ∑ j ∈ Finset.range s, a^j := by
  intro s hs
  induction s with
  | zero => simp [h₀]
  | succ s ih =>
    refine (h s hs).trans ((add_le_add_left
      (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hs)) ha) b).trans_eq ?_)
    rw [Finset.sum_range_succ']
    simp only [pow_succ', pow_zero, ← Finset.mul_sum]
    ring

variable {N d m : ℕ} [NeZero m] {p : Fin N ↪ (Fin d → ℤ)}
    {S : Fin m → Finset (Fin N)} {H : Fin m → Matrix (Bits N) (Bits N) ℂ}
    {C τ v η : ℝ} {ψ : State (Bits N)}

/-- When the actual pre-update states cluster, their local readout
errors and the correlation tail are amplified by a geometric sum with
ratio `exp(2 |τ|)`. No assumption is made on unvisited states. -/
theorem feedback_trajectory (L : ℕ)
    (hs : ∀ i, Supported (S i) (H i)) (hH : ∀ i, ‖H i‖ ≤ 1)
    (hψ : ‖ψ‖ = 1) (ht : |τ| ≤ 1/2) (hv : 0 ≤ v)
    (read : Reconstruction (regions p S v)) :
    let T := regions p S v
    let Φ := feedback T (terms T H) τ ψ read
    let δ := 2 * Real.sqrt 2 * Real.exp (-v/(2*C)) + 2 * Real.sqrt (Real.exp 1 * η)
    (∀ s < L, Clustering p C (Φ s)) →
    (∀ s < L, traceDist (read s (marginal (T s) (Φ s))) (marginal (T s) (Φ s)) ≤ η) →
    ∀ s ≤ L, ‖trotterSeq H τ ψ s - Φ s‖ ≤
      δ * ∑ j ∈ Finset.range s, Real.exp (2*|τ|)^j := by
  intro T Φ δ hc hr
  refine recurrence (E := fun s => ‖trotterSeq H τ ψ s - Φ s‖)
    (by simp [trotterSeq, Φ, feedback]) (Real.exp_pos _).le ?_
  intro s hsl
  rw [trotterSeq, show Φ (s+1) = act (update (T s) (terms T H s) τ
    (read s (marginal (T s) (Φ s)))) (Φ s) from rfl]
  exact feedback_step (trotterSeq_norm_eq_one H τ hψ s)
    (feedback_norm _ _ _ hψ read s) (hc s hsl) (hs (index m s)) (hH _) ht hv (hr s hsl)

/-- The alternative guarantee uses only ideal-state clustering while the
table is still reconstructed from the actual feedback state. The larger
factor can grow with the number of updates. -/
theorem feedback_of_ideal (L : ℕ)
    (hs : ∀ i, Supported (S i) (H i)) (hH : ∀ i, ‖H i‖ ≤ 1)
    (hψ : ‖ψ‖ = 1) (ht : |τ| ≤ 1/2) (hv : 0 ≤ v)
    (hc : ∀ s < L, Clustering p C (trotterSeq H τ ψ s))
    (read : Reconstruction (regions p S v)) :
    let T := regions p S v
    let Φ := feedback T (terms T H) τ ψ read
    let δ := 2 * Real.sqrt 2 * Real.exp (-v/(2*C)) + 2 * Real.sqrt (Real.exp 1 * η)
    (∀ s < L, traceDist (read s (marginal (T s) (Φ s))) (marginal (T s) (Φ s)) ≤ η) →
    ∀ s ≤ L, ‖trotterSeq H τ ψ s - Φ s‖ ≤
      δ * ∑ j ∈ Finset.range s, (1 + 2 * Real.exp (2*|τ|))^j := by
  intro T Φ δ hr
  refine recurrence (E := fun s => ‖trotterSeq H τ ψ s - Φ s‖)
    (by simp [trotterSeq, Φ, feedback]) (by positivity) ?_
  intro s hsl
  rw [trotterSeq, show Φ (s+1) = act (update (T s) (terms T H s) τ
    (read s (marginal (T s) (Φ s)))) (Φ s) from rfl]
  exact feedback_step_of_ideal (trotterSeq_norm_eq_one H τ hψ s)
    (feedback_norm _ _ _ hψ read s) (hc s hsl) (hs (index m s)) (hH _) ht hv (hr s hsl)

private theorem amplification {n : ℕ} {β : ℝ} (hn : 0 < n) (hβ : 0 ≤ β) (m : ℕ) :
    (∑ j ∈ Finset.range (n*m), Real.exp (2*|β/(n:ℝ)|)^j) ≤
      ((n*m:ℕ):ℝ) * Real.exp (2*β*m) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hb (j : ℕ) (hj : j ∈ Finset.range (n*m)) :
      Real.exp (2*|β/(n:ℝ)|)^j ≤ Real.exp (2*β*m) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp, abs_of_nonneg (by positivity : 0 ≤ β/(n:ℝ))]
    calc
      _ ≤ ((n*m:ℕ):ℝ) * (2 * (β/n)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hj).le) (by positivity)
      _ = _ := by push_cast; field_simp
  exact (Finset.sum_le_sum hb).trans_eq (by simp)

/-- For `n` rounds and `m` terms, an explicit feedback error bound at the
same radius as the ideal-table experiment. The multiplier depends on the
total imaginary evolution time of all the factors. -/
theorem feedback_global_error {n : ℕ} {β ε : ℝ}
    (hs : ∀ i, Supported (S i) (H i)) (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hC : 0 < C) (hn : 0 < n) (hβ : 0 ≤ β) (ht : 2*β ≤ n) (hε : 0 < ε)
    (read : Reconstruction (regions p S (radius C n m ε))) :
    let T := regions p S (radius C n m ε)
    let Φ := feedback T (terms T H) (β/n) ψ read
    (∀ s < n*m, Clustering p C (Φ s)) →
    (∀ s < n*m, traceDist (read s (marginal (T s) (Φ s))) (marginal (T s) (Φ s)) ≤ η) →
    ‖trotterSeq H (β/n) ψ (n*m) - Φ (n*m)‖ ≤
      Real.exp (2*β*m) * (ε + ((n*m:ℕ):ℝ) * (2 * Real.sqrt (Real.exp 1 * η))) := by
  intro T Φ hc hr
  have ht' : |β/(n:ℝ)| ≤ 1/2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity : (0:ℝ) < n)]
    linarith
  have h := feedback_trajectory (p := p) (C := C) (η := η)
    (n*m) hs hH hψ ht' (show 0 ≤ radius C n m ε from le_max_left _ _) read hc hr (n*m) le_rfl
  refine h.trans ((mul_le_mul_of_nonneg_left (amplification hn hβ m) (by positivity)).trans ?_)
  have hb := LatticeEvolution.budget (m := m) hC hn hε
  linarith only [mul_le_mul_of_nonneg_left hb (Real.exp_pos (2*β*m)).le]

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
