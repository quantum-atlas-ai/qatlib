/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.ReadoutError
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.Trajectory
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# QITE gates chosen from approximate local data

This is a perturbation result for the domain inputs of Eqs. (26)–(35)
of arXiv:1901.07653v3. The input errors are measured against the local
marginals of the ideal Trotter trajectory. Every chosen matrix is
unitary regardless of the noise. No positivity, Hermiticity or trace
constraint is imposed on reconstructed input matrices.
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
open LatticeEvolution (index radius propagate)

variable {N d : ℕ} {p : Fin N ↪ (Fin d → ℤ)}
    {C τ v η : ℝ} {ψ : State (Bits N)}

/-- An estimate within `η` of the input marginal adds at most
`2 √(e η)` to the single-step approximation error. -/
theorem noisy_step {S : Finset (Fin N)} {H : Matrix (Bits N) (Bits N) ℂ}
    (hψ : ‖ψ‖ = 1) (hc : Clustering p C ψ)
    (hs : Supported S H) (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2) (hv : 0 ≤ v)
    {ρ : Matrix (neighborhood p S v → Bool) (neighborhood p S v → Bool) ℂ}
    (hρ : traceDist ρ (marginal (neighborhood p S v) ψ) ≤ η) :
    let T := neighborhood p S v
    let U := update T (localTerm T H) τ ρ
    LocalUnitary (splitSites T) U ∧ U ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
      ‖imaginaryStep H τ ψ - act U ψ‖ ≤
        2 * Real.sqrt 2 * Real.exp (-v / (2*C)) + 2 * Real.sqrt (Real.exp 1 * η) := by
  intro T U
  obtain ⟨hl, hu⟩ := update_local T (localTerm T H) τ ρ
  obtain ⟨V, hl', _, he⟩ := CorrelationStep.step hψ hc hs hH ht hv
  have hh := recover hs (subset_neighborhood p S hv)
  have h := excess (splitSites T) (H := localTerm T H) (by rwa [hh]) ht hψ
    (ρ := ρ) (η := η) (by rwa [domain_density]) hl'
  rw [hh] at h
  exact ⟨hl, hu, h.trans (add_le_add_left he _)⟩

variable {m : ℕ} [NeZero m] {S : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ}

/-- Uniform prefix guarantee from reconstructed local inputs, with the
ideal input explicitly identified at each row. -/
theorem noisy_trajectory (L : ℕ) (hs : ∀ i, Supported (S i) (H i)) (hH : ∀ i, ‖H i‖ ≤ 1)
    (hψ : ‖ψ‖ = 1) (ht : |τ| ≤ 1/2) (hv : 0 ≤ v)
    (hc : ∀ s < L, Clustering p C (trotterSeq H τ ψ s))
    (ρ : Table (regions p S v))
    (hρ : ∀ s < L, traceDist (ρ s) (marginal (regions p S v s) (trotterSeq H τ ψ s)) ≤ η) :
    let T := regions p S v
    let U := gates T (terms T H) τ ρ
    let δ := 2 * Real.sqrt 2 * Real.exp (-v / (2*C)) + 2 * Real.sqrt (Real.exp 1 * η)
    ∀ s ≤ L, ‖trotterSeq H τ ψ s - qiteSeq U ψ s‖ ≤ s*δ := by
  intro T U δ s hsl
  refine accumulated_error_le s δ _ (Ψ := qiteSeq U ψ) (Φ := trotterSeq H τ ψ) rfl ?_ le_rfl
  intro j hj
  have hu := noisy_step (trotterSeq_norm_eq_one H τ hψ j) (hc j (hj.trans_le hsl))
    (hs (index m j)) (hH _) ht hv (hρ j (hj.trans_le hsl))
  rw [qiteSeq]
  exact propagate hu.2.1 _ hu.2.2

/-- The exact global budget plus the total contribution from the
reconstructed input matrices. The site bound is unchanged because
the domains of `gates` do not depend on the numerical readouts. -/
theorem noisy_global_error {n : ℕ} {β ε : ℝ}
    (hs : ∀ i, Supported (S i) (H i)) (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hC : 0 < C) (hn : 0 < n) (hβ : 0 ≤ β) (ht : 2 * β ≤ n) (hε : 0 < ε)
    (hc : ∀ s < n*m, Clustering p C (trotterSeq H (β/n) ψ s))
    (ρ : Table (regions p S (radius C n m ε)))
    (hρ : ∀ s < n*m, traceDist (ρ s)
      (marginal (regions p S (radius C n m ε) s) (trotterSeq H (β/n) ψ s)) ≤ η) :
    let T := regions p S (radius C n m ε)
    let U := gates T (terms T H) (β/n) ρ
    ‖trotterSeq H (β/n) ψ (n*m) - qiteSeq U ψ (n*m)‖ ≤
      ε + ((n*m:ℕ):ℝ) * (2 * Real.sqrt (Real.exp 1 * η)) := by
  have ht' : |β / (n:ℝ)| ≤ 1/2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity : (0:ℝ) < n)]
    linarith
  have h := noisy_trajectory (n*m) hs hH hψ ht' (show 0 ≤ radius C n m ε from le_max_left _ _)
    hc ρ hρ (n*m) le_rfl
  rw [mul_add] at h
  exact h.trans (add_le_add_left (LatticeEvolution.budget hC hn hε) _)

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
