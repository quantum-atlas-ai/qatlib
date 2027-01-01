/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.PaddedPacking
public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Budget

@[expose] public section

/-!
# Simultaneous lower bounds on every sufficiently accurate implementation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.TableSplit

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.GateBound

variable {W I J : Type} {n m a b k g : ℕ} {t : ℝ}

open Qatlib.Concepts.SchattenDiamond.DiamondNorm

/-- Largest integer gate budget strictly below the uniform counting
bound. This choice makes one table hard for all smaller budgets. -/
def cutoff (n : ℕ) := (2^n-1)/(548+66*n)

theorem below (n : ℕ) : (548+66*n)*cutoff n < 2^n := by
  have h := Nat.mul_div_le (2^n-1) (548+66*n)
  have hp := Nat.two_pow_pos n
  unfold cutoff
  omega

theorem maximal (hg : (548+66*n)*g < 2^n) : g ≤ cutoff n := by
  rw [cutoff,Nat.le_div_iff_mul_le (by omega),mul_comm g]
  omega

/-- A fixed table at each address length forces the lower bound
for every finite clean workspace and all continuous local gates. -/
theorem hard (n : ℕ) :
    ∃ f : Table n, ∀ (A : Type) [Fintype A] [DecidableEq A]
      (g : ℕ) (u : Program (Sites n) A g),
      finiteDiamondNorm ((realize u).map - target f) ≤ ENNReal.ofReal (accuracy n) →
        2^n ≤ (548+66*n)*g := by
  have hn : ¬ ∀ f : Table n, Fits f (cutoff n) :=
    fun h => (not_lt_of_ge (table_lower h)) (below n)
  obtain ⟨f,hf⟩ := not_forall.mp hn
  refine ⟨f,?_⟩
  intro A _ _ g u he
  by_contra! h
  obtain ⟨v,hv⟩ := canonical u (maximal h)
  exact hf ⟨_,_,le_rfl,v,by rw [←hv]; exact he⟩

/-- Enforcing the polynomial-row restriction does not change the
order in m in this model. -/
theorem padded_hard (k : ℕ) :
    ∃ f : Table (2*k), ∀ (A : Type) [Fintype A] [DecidableEq A]
      (g : ℕ) (u : Program (Padded k) A g),
      finiteDiamondNorm ((realize u).map - paddedTarget f) ≤
        ENNReal.ofReal (accuracy (2*k)) → 2^(2*k) ≤ (548+66*(2*k))*g := by
  obtain ⟨f,hf⟩ := padded_budget (below (2*k))
  refine ⟨f,?_⟩
  intro A _ _ g u he
  by_contra! h
  exact hf A g u (maximal h) he

end Qatlib.Papers.LindbladSim16.MainResults.TableSplit
