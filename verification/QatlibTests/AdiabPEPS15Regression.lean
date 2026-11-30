/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.AdiabPEPS15.MainResults.SourceModel
public import Qatlib.Papers.AdiabPEPS15.MainResults.ClusterExpansion
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section


/-!
# AdiabPEPS15 legacy-contract regression tests

Positive cases exercise the migrated model and the closed cluster-expansion
content on concrete instances.  The negative case retains every legacy
hypothesis of the statement-level Lemma 2 while demonstrating failure of
its conclusion: the legacy statement quantifies over an unconstrained
pseudo-inverse `Ginv` and an unconstrained expansion `phiJ`, so part (ii)
fails for a witness whose derivative does not vanish.  This is a contract
defect of the legacy statement, not of the source paper; the obligation
ledger records it together with the concrete defect, and a corrected
statement (tying `Ginv` to the Cauchy pseudo-inverse of Eq. (31)) remains an
open obligation.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open Qatlib.Papers.AdiabPEPS15.MainResults
open Qatlib.Papers.AdiabPEPS15.MainResults

namespace QatlibTests.AdiabPEPS15Regression

/-! ## Positive cases -/

/-- The Euclidean norm of a one-component vector is the complex modulus. -/
theorem euclidNorm_single (v : ℂ) : euclidNorm (fun _ : Fin 1 => v) = ‖v‖ := by
  simp [euclidNorm, Fin.sum_univ_one, Real.sqrt_sq]

/-- The Möbius/geometric identity on a singleton index set. -/
theorem mobius_geometric_sum_singleton (a : ℕ) (x : ℝ) :
    (∑ Λ ∈ ({a} : Finset ℕ).powerset,
        ((-1 : ℝ) ^ (({a} : Finset ℕ).card - Λ.card)) * x ^ Λ.card) = x - 1 := by
  simpa using mobius_geometric_sum ({a} : Finset ℕ) x

/-- Lemma 12 on a concrete cluster: the Möbius transform of the identity
projector over the site `{1}` (disjoint from the site `0` carrying `μ`)
vanishes. -/
theorem lemma12_singleton :
    fCheck (fun _ : Fin 2 => (0 : Matrix (Fin 1) (Fin 1) ℂ))
        (1 : Matrix (Fin 1) (Fin 1) ℂ) (0 : ℝ) ({1} : Finset (Fin 2)) = 0 := by
  simpa using source_lemma12 (fun _ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) 1 0 0 {1} ∅
    (Finset.singleton_nonempty 1) (by decide) (by simp)
    (by intro a _; simp) (by simp)

/-! ## The `d = 1` zero-Hamiltonian adiabatic path -/

/-- The trivial one-dimensional adiabatic path: zero Hamiltonian, constant
unit ground state, gap `1`.  Every structural field holds by computation. -/
def zeroPath : AdiabaticPath 1 where
  G := fun _ => 0
  φ := fun _ _ => 1
  Δ := 1
  gap_pos := by norm_num
  hermitian := by intro s; simp
  ground := by intro s; simp
  unit := by
    intro s
    rw [euclidNorm_single]
    simp
  gap := by
    intro s v hv
    have h1 : Qatlib.Papers.AdiabPEPS15.MainResults.inner v (fun _ => (1 : ℂ)) = 0 := hv
    have hv0 : v 0 = 0 := by
      simpa [Qatlib.Papers.AdiabPEPS15.MainResults.inner, Fin.sum_univ_one] using h1
    have hvz : v = 0 := by funext i; fin_cases i; exact hv0
    simp [hvz]
  phase := by
    intro s
    have h1 : Qatlib.Papers.AdiabPEPS15.MainResults.inner
        (iteratedDeriv 1 (fun (_ : ℝ) (_ : Fin 1) => (1 : ℂ)) s) (fun _ => (1 : ℂ)) = 0 := by
      rw [iteratedDeriv_one,
        show deriv (fun _ : ℝ => fun _ : Fin 1 => (1 : ℂ)) s = 0 by simp]
      simp [Qatlib.Papers.AdiabPEPS15.MainResults.inner, Fin.sum_univ_one]
    exact h1

/-! ## Negative case for Lemma 2: an unconstrained pseudo-inverse -/

/-- A pseudo-inverse witness on the trivial path whose first derivative at
zero is the identity, hence nonzero. -/
def badGinv : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun s => s • 1

/-- The first derivative of `badGinv` at `0` is the identity matrix. -/
theorem badGinv_deriv :
    iteratedDeriv 1 badGinv 0 = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [iteratedDeriv_one]
  have hd : HasDerivAt badGinv ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).smul_const _
  simpa using hd.deriv

/-- The full legacy Lemma 2 conclusion fails on the trivial path with the
unconstrained `badGinv`: all legacy hypotheses hold, yet part (ii) demands
`iteratedDeriv 1 badGinv 0 = 0`.  The legacy statement never ties `Ginv` to
the actual Cauchy pseudo-inverse of Eq. (31). -/
theorem lemma2_legacy_conclusion_fails :
    ¬ (∀ (d : ℕ) (P : AdiabaticPath d) (Ginv : ℝ → Matrix (Fin d) (Fin d) ℂ)
        (phiJ : ℕ → ℝ → Fin d → ℂ) (s₀ : ℝ) (M : ℕ),
        phiJ 0 = P.φ →
        (∀ k : ℕ, 1 ≤ k → k ≤ M → iteratedDeriv k P.G s₀ = 0) →
        ((∀ k : ℕ, k ≤ M → Parallel (iteratedDeriv k P.φ s₀) (P.φ s₀)) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ M → iteratedDeriv k Ginv s₀ = 0) ∧
          (∀ k l : ℕ, k ≤ M → l ≤ M - k →
            Parallel (iteratedDeriv l (phiJ k) s₀) (P.φ s₀)))) := by
  intro h
  have hj0 : (fun _ _ => (1 : ℂ)) = zeroPath.φ := rfl
  have hvanish : ∀ k : ℕ, 1 ≤ k → k ≤ 1 → iteratedDeriv k zeroPath.G 0 = 0 := by
    intro k hk1 _
    rw [show k = 1 by omega, iteratedDeriv_one]
    show deriv (fun _ : ℝ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) 0 = 0
    simp
  have hall := h 1 zeroPath badGinv (fun _ _ _ => (1 : ℂ)) 0 1 hj0 hvanish
  have hbad := hall.2.1 1 (by norm_num) (by norm_num)
  rw [badGinv_deriv] at hbad
  have h00 := congrFun (congrFun hbad 0) 0
  simp at h00

end QatlibTests.AdiabPEPS15Regression
