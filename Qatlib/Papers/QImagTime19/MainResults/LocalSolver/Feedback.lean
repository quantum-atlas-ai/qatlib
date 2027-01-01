/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.FilterStability
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.NoisyTrajectory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reading the actual QITE input at each step

The reconstruction map sees the marginal of the state reached by
the preceding gates. Its output can be arbitrary. Bounds on the
reconstruction error will be imposed on the visited inputs only.
The response of the normalized filter is separated from both the
local approximation and the readout contribution.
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

variable {N d : ℕ}

/-- A potentially biased local reconstruction at each step. A fixed
realization of any measurement noise can be built into these maps. -/
abbrev Reconstruction (T : ℕ → Finset (Fin N)) :=
  ∀ s, Matrix (T s → Bool) (T s → Bool) ℂ → Matrix (T s → Bool) (T s → Bool) ℂ

/-- Actual feedback evolution. Only the current region of the already
prepared state is fed to the reconstruction map. -/
def feedback (T : ℕ → Finset (Fin N)) (A : Table T) (τ : ℝ)
    (ψ : State (Bits N)) (read : Reconstruction T) : ℕ → State (Bits N)
  | 0 => ψ
  | s + 1 =>
    let φ := feedback T A τ ψ read s
    act (update (T s) (A s) τ (read s (marginal (T s) φ))) φ

/-- The observed inputs of the actual feedback run. -/
def observed (T : ℕ → Finset (Fin N)) (A : Table T) (τ : ℝ)
    (ψ : State (Bits N)) (read : Reconstruction T) : Table T :=
  fun s => read s (marginal (T s) (feedback T A τ ψ read s))

/-- The recursively generated controls give exactly the library QITE
state sequence for their realized table. -/
theorem feedback_eq (T : ℕ → Finset (Fin N)) (A : Table T) (τ : ℝ)
    (ψ : State (Bits N)) (read : Reconstruction T) :
    feedback T A τ ψ read = qiteSeq (gates T A τ (observed T A τ ψ read)) ψ := by
  funext s
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [qiteSeq, ← ih]
    rfl

/-- Physical normalization is preserved at all steps, regardless of
whether the reconstructed matrices are physical density operators. -/
theorem feedback_norm (T : ℕ → Finset (Fin N)) (A : Table T) (τ : ℝ)
    {ψ : State (Bits N)} (hψ : ‖ψ‖ = 1) (read : Reconstruction T) (s : ℕ) :
    ‖feedback T A τ ψ read s‖ = 1 := by
  induction s with
  | zero => exact hψ
  | succ s ih =>
    rw [feedback]
    exact (norm_act_unitary (update_local _ _ _ _).2 _).trans ih

variable {p : Fin N ↪ (Fin d → ℤ)} {C τ v η : ℝ}
    {ψ φ : State (Bits N)} {S : Finset (Fin N)} {H : Matrix (Bits N) (Bits N) ℂ}

/-- One-step feedback bound when decay of correlations holds on the
state actually measured. The other input is the ideal reference. -/
theorem feedback_step (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (hc : Clustering p C φ)
    (hs : Supported S H) (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2) (hv : 0 ≤ v)
    {ρ : Matrix (neighborhood p S v → Bool) (neighborhood p S v → Bool) ℂ}
    (hρ : traceDist ρ (marginal (neighborhood p S v) φ) ≤ η) :
    let T := neighborhood p S v
    let U := update T (localTerm T H) τ ρ
    ‖imaginaryStep H τ ψ - act U φ‖ ≤ Real.exp (2*|τ|) * ‖ψ-φ‖ +
      (2 * Real.sqrt 2 * Real.exp (-v / (2*C)) + 2 * Real.sqrt (Real.exp 1 * η)) := by
  intro T U
  exact (norm_sub_le_norm_sub_add_norm_sub _ (imaginaryStep H τ φ) _).trans
    (add_le_add (filter_stability hH τ hψ hφ) (noisy_step hφ hc hs hH ht hv hρ).2.2)

/-- When clustering is available only on the ideal reference state,
comparison with the ideal local optimizer gives a weaker propagation
factor. Readout error is still measured on the actual state. -/
theorem feedback_step_of_ideal (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (hc : Clustering p C ψ)
    (hs : Supported S H) (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2) (hv : 0 ≤ v)
    {ρ : Matrix (neighborhood p S v → Bool) (neighborhood p S v → Bool) ℂ}
    (hρ : traceDist ρ (marginal (neighborhood p S v) φ) ≤ η) :
    let T := neighborhood p S v
    let U := update T (localTerm T H) τ ρ
    ‖imaginaryStep H τ ψ - act U φ‖ ≤ (1 + 2 * Real.exp (2*|τ|)) * ‖ψ-φ‖ +
      (2 * Real.sqrt 2 * Real.exp (-v / (2*C)) + 2 * Real.sqrt (Real.exp 1 * η)) := by
  intro T U
  obtain ⟨V, hl, hu, he⟩ := CorrelationStep.step hψ hc hs hH ht hv
  have hh := recover hs (subset_neighborhood p S hv)
  have h := excess (splitSites T) (H := localTerm T H) (by rwa [hh]) ht hφ
    (ρ := ρ) (η := η) (by rwa [domain_density]) hl
  rw [hh] at h
  have hd := filter_stability hH τ hψ hφ
  have hd' := filter_stability hH τ hφ hψ
  rw [norm_sub_rev φ] at hd'
  have hf := (norm_sub_le_norm_sub_add_norm_sub _ (imaginaryStep H τ ψ) (act V φ)).trans
    (add_le_add hd' (LatticeEvolution.propagate hu φ he))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (imaginaryStep H τ φ) _).trans ?_
  exact (add_le_add hd (h.trans (add_le_add_left hf _))).trans_eq (by ring)

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
