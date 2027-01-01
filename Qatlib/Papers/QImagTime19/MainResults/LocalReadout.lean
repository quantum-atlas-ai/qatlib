/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ReadoutCone
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.Trajectory
import Qatlib.Papers.QImagTime19.MainResults.MarginalTarget

@[expose] public section

/-!
# Trace errors with explicit dependence on the circuit

The same gates approximate all regions. The error bound for one
region depends only on its backward light cone, local term
multiplicities, the correlation length and the radius. Its derivation
uses the trace norm itself, with no dependence on the dimension of
the retained subsystem.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalReadout

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.LatticeSupport
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep
open Qatlib.Papers.QImagTime19.MainResults.LatticeKernel
open Qatlib.Papers.QImagTime19.MainResults.ReadoutStep
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution
open Qatlib.Papers.QImagTime19.MainResults.ReadoutCone

variable {N d m : ℕ} [NeZero m] {p : Fin N ↪ (Fin d → ℤ)}
    {S : Fin m → Finset (Fin N)} {H : Fin m → Matrix (Bits N) (Bits N) ℂ}
    {ψ : State (Bits N)} {C τ v : ℝ}

/-- The local controller uses only the term and marginal on the
update sites. Here the marginal table is for the ideal trajectory. -/
def controller (p : Fin N ↪ (Fin d → ℤ)) (S : Fin m → Finset (Fin N)) (v : ℝ)
    (H : Fin m → Matrix (Bits N) (Bits N) ℂ) (τ : ℝ) (ψ : State (Bits N)) :=
  let T := gates p S v
  LocalSolver.gates T (LocalSolver.terms T H) τ (LocalSolver.readouts T (trotterSeq H τ ψ))

/-- A bound applicable simultaneously to all physical regions,
including the empty region. -/
theorem trace_bounds (hC : 0 < C) (hψ : ‖ψ‖ = 1)
    (hs : ∀ i, Supported (S i) (H i)) (hne : ∀ i, (S i).Nonempty)
    (hH : ∀ i, ‖H i‖ ≤ 1) (ht : |τ| ≤ 1 / 2) (hv : 0 ≤ v)
    {L b : ℕ} (hc : ∀ s < L, Clustering p C (trotterSeq H τ ψ s))
    (hb : ∀ i, visits (fun t => S (index m t)) L i ≤ b) :
    let U := controller p S v H τ ψ
    (∀ s < L, LocalUnitary (splitSites (gates p S v s)) (U s) ∧
      U s ∈ Matrix.unitaryGroup (Bits N) ℂ) ∧
    ∀ R, traceDist (marginal R (trotterSeq H τ ψ L)) (marginal R (qiteSeq U ψ L)) ≤
      factor C v * ((cone (gates p S v) L R).card * (b * mass C d)) := by
  intro U
  obtain ⟨hU,_⟩ := LocalSolver.trajectory L hs hH hψ ht hv hc
  refine ⟨fun s h => ⟨(hU s h).1,(hU s h).2.1⟩,?_⟩
  intro R
  by_cases hr : R.Nonempty
  · rw [marginal_eq, marginal_eq]
    apply OutsideTest.test_bound
    intro A _ hh hn
    rw [Matrix.mul_sub, Matrix.trace_sub, FilterIdentity.test, FilterIdentity.test]
    refine (telescope hC hψ hs hne hH ht hv hc hU hr ⟨A,rfl⟩ hh hn).trans ?_
    exact mul_le_mul_of_nonneg_left (total p hC _ hb _) (factor_pos _ _).le
  · have he := MarginalTarget.dimension_one (trotterSeq_norm_eq_one H τ hψ L)
      (LocalAccuracy.norm_prefix hψ (L := L) (U := U) (fun s h => (hU s h).2.1) L le_rfl)
      _ _ ((splitSites R).trans (Equiv.prodComm _ _))
      (by simp [Finset.not_nonempty_iff_eq_empty.mp hr])
    exact he.trans (mul_nonneg (factor_pos _ _).le (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (mass_pos _ hC).le)))

end Qatlib.Papers.QImagTime19.MainResults.LocalReadout
