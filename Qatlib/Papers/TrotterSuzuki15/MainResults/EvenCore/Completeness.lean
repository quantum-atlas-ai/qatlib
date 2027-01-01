/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.SpectralGap
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Completeness of the Hermite expansion in the physical space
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


/-- Every Schwartz wave can be approximated in physical norm
by a finite initial segment of its Hermite expansion. -/
theorem smooth_approximation (f : Wave 1) (hε : 0 < ε) :
    ∃ n : ℕ, ‖f - firstModes n f‖ < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (‖up f‖^2/(2*ε^2))
  rw [div_lt_iff₀ (by positivity),← mul_assoc,mul_comm (n:ℝ)] at hn
  refine ⟨n,?_⟩
  by_contra! hh
  have he : ε^2 ≤ ‖remainderWave n f‖^2 := pow_le_pow_left₀ hε.le hh 2
  exact hn.not_ge ((mul_le_mul_of_nonneg_left he (by positivity)).trans (remainder_bound n f))

/-- The Hermite span is dense in one-mode L² for the physical
configuration measure. No spectral completeness premise is used. -/
theorem complete_modes :
    ⊤ ≤ (Submodule.span ℂ (range (fun n => inclusion 1 (mode n)))).topologicalClosure := by
  let K := Submodule.span ℂ (range (fun n => inclusion 1 (mode n)))
  intro z _
  refine (Coupled.Schrodinger.dense 1).induction_on (p := fun w => w ∈ K.topologicalClosure)
    z K.isClosed_topologicalClosure fun f => ?_
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := smooth_approximation f hε
  refine ⟨inclusion 1 (firstModes n f),?_,?_⟩
  · change inclusion 1 (firstModes n f) ∈ K
    rw [firstModes,map_sum]
    refine K.sum_mem fun j _ => ?_
    rw [map_smul]
    exact K.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)
  rw [dist_eq_norm,← map_sub]
  exact hn

/-- A concrete Hilbert basis for the same L² space used by
the physical evolution and the product formula. -/
def numberBasis : HilbertBasis ℕ ℂ (Hilbert 1) :=
  HilbertBasis.mk physical_modes.1 complete_modes

/-- Its vectors are the original normalized Hermite functions. -/
theorem numberBasis_apply (j : ℕ) : numberBasis j = inclusion 1 (mode j) := by
  rw [numberBasis,HilbertBasis.coe_mk]

/-- Unconditional norm convergence of the complete expansion,
also for physical states outside the Schwartz domain. -/
theorem expansion (z : Hilbert 1) :
    HasSum (fun j => inner ℂ (inclusion 1 (mode j)) z • inclusion 1 (mode j)) z := by
  simpa only [HilbertBasis.repr_apply_apply,numberBasis_apply] using numberBasis.hasSum_repr z

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
