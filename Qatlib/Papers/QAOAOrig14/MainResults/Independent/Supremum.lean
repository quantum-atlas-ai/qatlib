/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Independent.Program
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Independent-set optima as suprema

The integer cost makes a bounded phase interval sufficient. The
walk times are unrestricted, as required by Eq. (40). Appending
two zero gates proves the nesting used for Eq. (44), without
assuming that a maximizing time exists in Eq. (43).
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Independent

open Real
open Qatlib.Concepts.MonteCarloMean
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit (evolve)

/-- Reduce only the cost angle, keeping all walk times real. -/
def wrap (t : ℝ) := 2*π * Int.fract (t/(2*π))

/-- The chosen representative belongs to the original phase box. -/
theorem wrap_mem (t : ℝ) : wrap t ∈ Set.Icc 0 (2*π) := by
  have hp : 0 < 2*π := mul_pos (by norm_num) pi_pos
  refine ⟨mul_nonneg hp.le (Int.fract_nonneg _),?_⟩
  exact mul_le_of_le_one_right hp.le (Int.fract_lt_one _).le

variable {V : Type} [Fintype V] (G : SimpleGraph V) {n : ℕ}

/-- The cost phase is unchanged by reduction to the given angle interval. -/
theorem phase_wrap (t : ℝ) : evolve (wrap t) (driver G) = evolve t (driver G) := by
  let k := ⌊t/(2*π)⌋
  have ht : wrap t = t - k * (2*π) := by
    unfold wrap Int.fract
    rw [mul_sub,mul_div_cancel₀ _ (by linarith only [pi_pos]),mul_comm (2*π)]
  rw [evolve_driver,evolve_driver]
  congr 1
  funext x
  let d := (support G x).card
  have he : -Complex.I * (wrap t:ℂ) * (cost G x:ℂ) =
      -Complex.I * (t:ℂ) * (cost G x:ℂ) +
        ((k * (d:ℤ) : ℤ) : ℂ) * (2 * (π:ℂ) * Complex.I) := by
    rw [ht,cost]
    dsimp [d]
    push_cast
    ring
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

/-- All phases can be reduced simultaneously with the circuit unchanged. -/
theorem program_wrap (b : Fin (n+1) → ℝ) (γ : Fin n → ℝ) :
    program G n b (fun j => wrap (γ j)) = program G n b γ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [program,program,phase_wrap,ih (fun i => b i.castSucc) (fun i => γ i.castSucc)]

/-- Appending one zero cost angle and one zero walk leaves the circuit fixed. -/
theorem program_pad (b : Fin (n+1) → ℝ) (γ : Fin n → ℝ) :
    program G (n+1) (Fin.snoc b 0) (Fin.snoc γ 0) = program G n b γ := by
  rw [program]
  simp [Fin.snoc_last,Fin.snoc_castSucc,evolve,NormedSpace.exp_zero]

/-- Every allowed expectation with p = n+1, using exactly the angle
domains from Section VII. -/
def values (n : ℕ) : Set ℝ :=
  {v | ∃ b : Fin (n+1) → ℝ, ∃ γ : Fin n → ℝ,
    (∀ i, γ i ∈ Set.Icc 0 (2*π)) ∧ mean G b γ = v}

/-- Supremum version of Eq. (43). -/
def best (n : ℕ) := sSup (values G n)

/-- Real cost times give no further attainable values. -/
theorem mean_mem (b : Fin (n+1) → ℝ) (γ : Fin n → ℝ) : mean G b γ ∈ values G n := by
  refine ⟨b,fun i => wrap (γ i),fun _ => wrap_mem _,?_⟩
  simp only [mean,law,FinDistBounds.FinDist.expect,probability,state,program_wrap]

/-- The search domain contains an actual expectation at every depth. -/
theorem values_nonempty (n : ℕ) : (values G n).Nonempty :=
  ⟨_,mean_mem G (fun _ => 0) (fun _ : Fin n => 0)⟩

/-- Any common upper bound on legal set sizes bounds the supremum. -/
theorem best_le (n : ℕ) {u : ℝ} (h : ∀ x, cost G x ≤ u) : best G n ≤ u := by
  apply csSup_le (values_nonempty G n)
  rintro _ ⟨b,γ,_,rfl⟩
  exact mean_le G b γ h

/-- Attainable expectations are bounded by the number of vertices. -/
theorem values_bounded (n : ℕ) : BddAbove (values G n) := by
  refine ⟨Fintype.card V,?_⟩
  rintro _ ⟨b,γ,_,rfl⟩
  exact mean_le G b γ fun x => (cost_range G x).2

/-- Every circuit expectation is bounded by the depth supremum. -/
theorem mean_le_best (b : Fin (n+1) → ℝ) (γ : Fin n → ℝ) : mean G b γ ≤ best G n :=
  le_csSup (values_bounded G n) (mean_mem G b γ)

/-- The nesting behind Eq. (44) holds for the actual walk circuits. -/
theorem values_subset (n : ℕ) : values G n ⊆ values G (n+1) := by
  rintro _ ⟨b,γ,_,rfl⟩
  have he : mean G (Fin.snoc b 0) (Fin.snoc γ 0) = mean G b γ := by
    simp only [mean,law,FinDistBounds.FinDist.expect,probability,state,program_pad]
  rw [← he]
  exact mean_mem G _ _

/-- Equation (44), valid with supremum even in the absence of a maximum. -/
theorem best_monotone : Monotone (best G) := by
  refine monotone_nat_of_le_succ fun n => ?_
  exact csSup_le_csSup (values_bounded G (n+1)) (values_nonempty G n) (values_subset G n)

end Qatlib.Papers.QAOAOrig14.MainResults.Independent
