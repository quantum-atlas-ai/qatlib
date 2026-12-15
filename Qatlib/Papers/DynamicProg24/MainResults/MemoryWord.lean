/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.StateDynamics.CopyEvolution.Discriminate.PartialSwapEvolution
public import Qatlib.Papers.DynamicProg24.MainResults.SourceModel
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Fresh-copy memory-usage words for quantum dynamic programming

For the swap instruction of [DynamicProg24], Eq. (S27), connect the physical
partial swap and discard operation to the paper's closed channel formula.
Each call in the finite word uses a fresh copy of the same instruction state.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.DynamicProg24.MainResults

open Qatlib.Papers.DynamicProg24.MainResults (dmeChannel unitaryChannel)

/-- A single swap memory call with two unit-trace registers gives the paper's channel in
Eq. (S27), including the sign of the commutator for a positive time parameter. -/
theorem swap_dme {d : ℕ} (ρ σ : Matrix (Fin d) (Fin d) ℂ) (s : ℝ)
    (hρ : Matrix.trace ρ = 1) (hσ : Matrix.trace σ = 1) :
    partialSwapOutput ρ s σ = dmeChannel s ρ σ := by
  rw [partial_swap_actual_output_formula, hρ, hσ, one_smul, one_smul, dmeChannel]
  have phase : Complex.I * (Real.sin s : ℂ) * (Real.cos s : ℂ) =
      Complex.I * ((Real.sin s * Real.cos s : ℝ) : ℂ) := by
    push_cast
    ring
  rw [phase]
  push_cast
  abel

/-- The word of repeated physical swap calls. Each step adjoins a new copy of `ρ`,
applies the partial swap and discards the used copy. -/
def swapWord {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) :
    ℕ → Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ
  | 0, σ => σ
  | n + 1, σ => partialSwapOutput ρ s (swapWord ρ s n σ)

/-- Repeating the physical word preserves unit trace and realizes the iterated channel
of [DynamicProg24], Eqs. (6)–(7) for the swap instruction. -/
theorem swapWord_dme {d : ℕ} (ρ σ : Matrix (Fin d) (Fin d) ℂ) (s : ℝ)
    (hρ : IsDensityOperator ρ) (hσ : Matrix.trace σ = 1) (n : ℕ) :
    Matrix.trace (swapWord ρ s n σ) = 1 ∧
      swapWord ρ s n σ = (dmeChannel s ρ)^[n] σ := by
  induction n with
  | zero => exact ⟨hσ, rfl⟩
  | succ n ih =>
    change Matrix.trace (partialSwapOutput ρ s (swapWord ρ s n σ)) = 1 ∧
      partialSwapOutput ρ s (swapWord ρ s n σ) = (dmeChannel s ρ)^[n + 1] σ
    constructor
    · exact (partial_swap_cptp_bridge ρ hρ s (swapWord ρ s n σ)).2.1.trans ih.1
    · rw [swap_dme ρ _ s hρ.2 ih.1, ih.2, Function.iterate_succ_apply']

/-- For a density input and a positive word length, the swap-instruction instance
of Eq. (7) consists of the initial conjugation, the fresh-copy memory word at
step length `1/n`, and the final conjugation. Its value agrees with the stated
iteration of the paper's closed reduced channel. -/
theorem swap_qdp_step {d : ℕ} (σ V₀ V₁ : Matrix (Fin d) (Fin d) ℂ)
    (hσ : IsDensityOperator σ) (hV₀ : V₀ ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (n : ℕ) (_hn : 0 < n) :
    unitaryChannel V₁ (swapWord σ (1 / (n : ℝ)) n (unitaryChannel V₀ σ)) =
      unitaryChannel V₁ ((dmeChannel (1 / (n : ℝ)) σ)^[n] (unitaryChannel V₀ σ)) := by
  have htrace : Matrix.trace (unitaryChannel V₀ σ) = 1 := by
    have hU : V₀.conjTranspose * V₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hV₀
    unfold unitaryChannel
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    exact hσ.2
  rw [(swapWord_dme σ _ _ hσ htrace n).2]

end Qatlib.Papers.DynamicProg24.MainResults
