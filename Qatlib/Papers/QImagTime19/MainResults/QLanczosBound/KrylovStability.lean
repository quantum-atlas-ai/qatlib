/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.KrylovLimit

/-!
# Linear dependence and invariant Krylov spaces

Once an iterate is redundant, its successors stay inside the same
space. The exact imaginary-time exponential then preserves the space
as well. This handles the singular cases of the small-step comparison
on p. 5 of arXiv:1901.07653v3.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.KrylovStability

open Matrix
open scoped Matrix.Norms.L2Operator
open Pencil Trajectory EvenTable
open FilterScale (filterOp)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Matrix ι ι ℂ} {ψ : State ι} {m : ℕ}
open Filter Topology KrylovSpace KrylovLimit
variable {S : Submodule ℂ (State ι)}

/-- Invariance under a single matrix application. -/
def Stable (A : Matrix ι ι ℂ) (S : Submodule ℂ (State ι)) : Prop :=
  ∀ x ∈ S, hamCLM A x ∈ S

/-- A stable subspace contains every power generated from one of its vectors. -/
theorem power_mem (hS : Stable H S) (hx : ψ ∈ S) (j : ℕ) : power H ψ j ∈ S := by
  induction j with
  | zero => rwa [power_zero]
  | succ j ih => rw [power_succ]; exact hS _ ih

/-- A stable subspace also contains each exact exponential image.
Use closedness in finite dimension and the matrix exponential series. -/
theorem exp_mem (hS : Stable H S) (hx : ψ ∈ S) (t : ℝ) :
    hamCLM (filterOp H t) ψ ∈ S := by
  let A := (-t) • H
  have ha : Stable A S := by
    intro x h
    rw [show A = (↑(-t) : ℂ) • H from RCLike.real_smul_eq_coe_smul (K := ℂ) _ _,
      hamCLM,map_smul,_root_.smul_apply]
    exact S.smul_mem _ (hS x h)
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  have ht := ((continuous_action ψ).tendsto (NormedSpace.exp A)).comp hs
  refine S.closed_of_finiteDimensional.mem_of_tendsto ht (Eventually.of_forall fun s => ?_)
  change hamCLM (∑ n ∈ s, ((n.factorial:ℂ)⁻¹) • A^n) ψ ∈ S
  rw [hamCLM,map_sum,_root_.sum_apply]
  refine Submodule.sum_mem _ fun n _ => ?_
  rw [map_smul,_root_.smul_apply]
  exact S.smul_mem _ (power_mem ha hx n)

/-- The initial column is always in the finite Krylov space. -/
theorem initial (H : Matrix ι ι ℂ) (ψ : State ι) (m : ℕ) : ψ ∈ space H ψ m := by
  simpa only [power_zero] using mem_power H ψ (Nat.zero_le m)

/-- If the next column is already in the space the span cannot grow at that step. -/
theorem closed_step (h : power H ψ (m+1) ∈ space H ψ m) :
    space H ψ (m+1) = space H ψ m := by
  refine le_antisymm (le_of_powers ?_) (nested _ _ (Nat.le_succ m))
  intro i hi
  rcases hi.eq_or_lt with rfl | hlt
  · exact h
  · exact mem_power H ψ (Nat.le_of_lt_succ hlt)

/-- An extra power outside the previous space enlarges an independent prefix. -/
theorem extend_independent (hi : LinearIndependent ℂ (powers H ψ m))
    (hn : power H ψ (m+1) ∉ space H ψ m) : LinearIndependent ℂ (powers H ψ (m+1)) := by
  have he : powers H ψ (m+1) = Fin.snoc (powers H ψ m) (power H ψ (m+1)) := by
    funext i
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; rfl
    | cast i => rw [Fin.snoc_castSucc]; rfl
  rw [he]
  exact hi.finSnoc hn

/-- Unlike a general list of trial vectors, a power sequence that has
become dependent already spans an invariant space. -/
theorem stable_of_dependent (hψ : ψ ≠ 0) (h : ¬ LinearIndependent ℂ (powers H ψ m)) :
    Stable H (space H ψ m) := by
  induction m with
  | zero =>
    exfalso
    apply h
    change LinearIndependent ℂ (fun i : Fin 1 => power H ψ i.val)
    rw [linearIndependent_unique_iff]
    simpa only [show (default : Fin 1).val = 0 from rfl,power_zero] using hψ
  | succ m ih =>
    have hp : power H ψ (m+1) ∈ space H ψ m := by
      by_contra hn
      have hi : LinearIndependent ℂ (powers H ψ m) := by
        by_contra hdep
        exact hn (power_mem (ih hdep) (initial _ _ _) _)
      exact h (extend_independent hi hn)
    rw [closed_step hp]
    exact fun x hx => (closed_step hp).le (advance hx)

/-- If the classical orbit has stabilized, every imaginary-time column
already belongs to it for all step sizes, even away from zero. -/
theorem filter_space_le (hS : Stable H (space H ψ m)) (τ : ℝ) (n : ℕ) :
    space (filterOp H (2*τ)) ψ n ≤ space H ψ m := by
  apply le_of_powers
  intro j _
  rw [propagator_power,raw,← ham_apply]
  exact exp_mem hS (initial _ _ _) _

end Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.KrylovStability
