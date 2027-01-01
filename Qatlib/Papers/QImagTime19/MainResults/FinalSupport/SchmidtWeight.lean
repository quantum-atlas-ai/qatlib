/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.BalancedSign
public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Mirror

@[expose] public section

/-!
# Correlation decay on all disjoint domains forces a large Schmidt weight

For the terminal state in arXiv:1901.07653v3, Equation (24), we
use two specific conventions. The separated domains may be disconnected,
and distinct sites have Manhattan distance at least one. Across any
cut, a balanced spectral reflection on one side can be reproduced
on the other by a Hermitian contraction. Their covariance then bounds
the largest eigenvalue of the reduced density matrix from below.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport.SchmidtWeight

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.FilterIdentity
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep

variable {N d : ℕ} {p : Fin N ↪ (Fin d → ℤ)} {C : ℝ} {ψ : State (Bits N)}

/-- The two sides of every lattice cut are separated by at least one.
This uses injectivity of the physical site coordinates. -/
theorem gap_one (p : Fin N ↪ (Fin d → ℤ)) (S : Finset (Fin N)) :
    Gap p S S 1 := by
  intro i hi j hj
  have h : 1 ≤ LatticeSupport.manhattan (p j) (p i) := by
    by_contra! h
    suffices j = i from hj (this.symm ▸ hi)
    apply p.injective
    funext a
    have h₀ : (p j a - p i a).natAbs ≤ LatticeSupport.manhattan (p j) (p i) :=
      Finset.single_le_sum (fun b _ => Nat.zero_le (p j b - p i b).natAbs) (Finset.mem_univ a)
    omega
  exact_mod_cast h

/-- The marginal is positive since it is a Gram matrix. -/
theorem positive (S : Finset (Fin N)) (ψ : State (Bits N)) :
    (LatticeSupport.marginal S ψ).PosSemidef := by
  rw [LatticeSupport.marginal_eq,reduced]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- A reflection that preserves the marginal has a matching observable
on the opposite side. The pair is a valid test in Equation (24). -/
theorem test_bound (hψ : ‖ψ‖ = 1) (hc : Clustering p C ψ) (S : Finset (Fin N))
    {A : Matrix (S → Bool) (S → Bool) ℂ} (ha : A.IsHermitian)
    (hu : A ∈ Matrix.unitaryGroup (S → Bool) ℂ)
    (hm : A * LatticeSupport.marginal S ψ * Aᴴ = LatticeSupport.marginal S ψ) :
    1 - ‖(A * LatticeSupport.marginal S ψ).trace‖ ^ 2 ≤ Real.exp (-1 / C) := by
  let e := (splitSites S).trans (Equiv.prodComm _ _)
  rw [LatticeSupport.marginal_eq] at hm ⊢
  obtain ⟨B,hb,hb',hact⟩ := Mirror.mirror e hψ ha hu hm
  let X := exterior e A
  have hX : X.IsHermitian := by
    rw [Matrix.IsHermitian]
    unfold X exterior
    rw [lift_adjoint,ha.eq]
  have hU : X ∈ Matrix.unitaryGroup (Bits N) ℂ := lift_unitary _ hu
  have h₂ : X * X = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hU
    rwa [Matrix.star_eq_conjTranspose,hX.eq] at h
  have hg : ‖connectedCorrelation ψ X (lift e B)‖ ≤ Real.exp (-1 / C) := by
    have ht : ‖connectedCorrelation ψ X (lift e B)‖ ≤
        ‖X‖ * ‖lift e B‖ * Real.exp (-1 / C) :=
      hc S S (Finset.Subset.refl _) 1 zero_le_one (gap_one p S)
        X ⟨A,rfl⟩ hX B hb
    rw [CStarRing.norm_of_mem_unitary hU,one_mul] at ht
    exact ht.trans (mul_le_of_le_one_left (Real.exp_pos _).le hb')
  change act (lift e B) ψ = act X ψ at hact
  rw [connectedCorrelation,act_mul,hact,← act_mul,h₂,act_one,
    inner_self_eq_norm_sq_to_K,hψ] at hg
  have ht : (A * reduced (amplitude e ψ)).trace = inner ℂ ψ (act X ψ) :=
    FilterIdentity.test e A ψ
  rw [ht]
  norm_num at hg
  have hz := norm_sub_norm_le (1:ℂ) (inner ℂ ψ (act X ψ) * inner ℂ ψ (act X ψ))
  rw [norm_one,norm_mul,← pow_two] at hz
  exact hz.trans hg

/-- One Schmidt weight has square at least 1 − exp(−1/C). In
particular this lower bound is independent of the chosen cut size. -/
theorem lower (hψ : ‖ψ‖ = 1) (hc : Clustering p C ψ) (S : Finset (Fin N)) :
    ∃ i, 1 - Real.exp (-1 / C) ≤ ((positive S ψ).isHermitian.eigenvalues i) ^ 2 := by
  obtain ⟨A,i,ha,hu,hm,ht⟩ := BalancedSign.reflection (positive S ψ)
  exact ⟨i,(sub_le_comm.mp (test_bound hψ hc S ha hu hm)).trans
    (pow_le_pow_left₀ (norm_nonneg _) ht 2)⟩

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport.SchmidtWeight
