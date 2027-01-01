/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Completeness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical probabilities equal squared Hermite projection errors
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}


namespace Population
variable {u v w z : Hilbert 1}
variable {f g : Wave 1}
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0


/-- Born probabilities for the Hermite measurement sum to
the entire squared norm, also for nonsmooth states. -/
theorem total (z : Hilbert 1) :
    HasSum (fun j => ‖inner ℂ (inclusion 1 (mode j)) z‖^2) (‖z‖^2) := by
  have h := RCLike.hasSum_re ℂ (numberBasis.hasSum_inner_mul_inner z z)
  rw [inner_self_eq_norm_sq] at h
  refine h.congr_fun fun j => ?_
  rw [numberBasis_apply,← inner_conj_symm z (inclusion 1 (mode j)),
    ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
  rfl

/-- Retain exactly the modes with index strictly less than n.
The result is in the Schwartz domain for arbitrary L² inputs. -/
def retained (n : ℕ) (z : Hilbert 1) : Wave 1 :=
  ∑ j ∈ Finset.range n, inner ℂ (inclusion 1 (mode j)) z • mode j

/-- The Hilbert vector associated to a finite Hermite projection. -/
theorem retained_expansion (n : ℕ) (z : Hilbert 1) :
    inclusion 1 (retained n z) =
      ∑ j ∈ Finset.range n, inner ℂ (inclusion 1 (mode j)) z • inclusion 1 (mode j) := by
  simp only [retained,map_sum,map_smul]

/-- Retained squared norm equals the corresponding finite
Born sum. -/
theorem retained_sq (n : ℕ) (z : Hilbert 1) :
    ‖retained n z‖^2 = ∑ j ∈ Finset.range n, ‖inner ℂ (inclusion 1 (mode j)) z‖^2 := by
  rw [norm_wave,retained_expansion,← inner_self_eq_norm_sq (𝕜 := ℂ),
    physical_modes.1.inner_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
  rfl

/-- The retained projection is orthogonal to its remainder. -/
theorem orthogonal_remainder (n : ℕ) (z : Hilbert 1) :
    inner ℂ (inclusion 1 (retained n z)) (z - inclusion 1 (retained n z)) = 0 := by
  rw [retained_expansion,sum_inner]
  apply Finset.sum_eq_zero
  intro j hj
  rw [inner_smul_left,inner_sub_right,physical_modes.1.inner_right_sum _ hj,sub_self,mul_zero]

/-- The exact squared state error is the probability of all
omitted outcomes, with no tolerance factor or finite-space
assumption. -/
theorem truncation (n : ℕ) (z : Hilbert 1) :
    ‖z - inclusion 1 (retained n z)‖^2 = tail mode n z := by
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (orthogonal_remainder n z)
  rw [add_sub_cancel] at hh
  simp only [← sq] at hh
  rw [← norm_wave,retained_sq] at hh
  have hs := (total z).summable.sum_add_tsum_nat_add n
  rw [(total z).tsum_eq,hh] at hs
  exact (add_left_cancel hs).symm

/-- Every finite Hermite projection is a contraction in state norm. -/
theorem retained_le (n : ℕ) (z : Hilbert 1) : ‖retained n z‖ ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),retained_sq]
  exact physical_modes.1.sum_inner_products_le z

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
