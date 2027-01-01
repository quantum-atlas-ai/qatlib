/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.PulseTolerance.Excess
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Finite accuracy in both the local objective and the solver
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.PulseTolerance

open Matrix LocalSupport LocalFilter FilterScale LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.LocalSolver (cross localTerm)
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep (Clustering)

variable {N d l : ℕ} {p : Fin N ↪ (Fin d → ℤ)} {ψ : State (Bits N)}
    {S : Finset (Fin N)} {H : Matrix (Bits N) (Bits N) ℂ} {C τ v : ℝ}

/-- One extra bit in each of two calls suffices. The solver only sees
the cross matrix and need only guarantee its tolerance for trace norm
at most four, with no lower bound on a singular value. -/
theorem certified (hψ : ‖ψ‖ = 1) (hc : Clustering p C ψ)
    (hs : Supported S H) (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2) (hv : 0 ≤ v)
    {ρ : Matrix (neighborhood p S v → Bool) (neighborhood p S v → Bool) ℂ}
    (hρ : traceDist ρ (marginal (neighborhood p S v) ψ) ≤ 1 / 2^(l+1))
    {U : Matrix.unitaryGroup (neighborhood p S v → Bool) ℂ}
    (hu : let X := cross (localTerm (neighborhood p S v) H) τ ρ
          X.traceNorm ≤ 4 → Near X U (1 / 2^(l+1))) :
    ‖imaginaryStep H τ ψ - act (lift (splitSites (neighborhood p S v)) U.val) ψ‖ ≤
      2 * Real.sqrt 2 * Real.exp (-v / (2*C)) + 2 * Real.sqrt (Real.exp 1 * (1 / 2^l)) := by
  let T := neighborhood p S v
  have he := LocalSolver.recover hs (subset_neighborhood p S hv)
  have hb : ‖lift (splitSites T) (localTerm T H)‖ ≤ 1 := by unfold T; rwa [he]
  have hρ' : traceDist ρ (LocalSolver.density (splitSites T) ψ) ≤ 1 / 2^(l+1) := by
    rwa [LocalSolver.domain_density]
  have hn : (1:ℝ) / 2^(l+1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ one_le_two
  have hu' := hu (cross_bound (splitSites T) hb ht hψ (hρ'.trans hn))
  rw [pow_succ,← div_div] at hρ' hu'
  obtain ⟨V, hl, _, herr⟩ := CorrelationStep.step hψ hc hs hH ht hv
  have hh := excess (splitSites T) hb ht hψ (by positivity) hρ' hu' hl
  unfold T at hh
  rw [he] at hh
  exact hh.trans (add_le_add_left herr _)

end Qatlib.Papers.QImagTime19.MainResults.PulseTolerance
