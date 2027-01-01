/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LatticeSupport
public import Qatlib.Papers.QImagTime19.MainResults.RegisterAlignment
public import Qatlib.Papers.QImagTime19.MainResults.Theorem2.LocalApproximation

@[expose] public section

/-!
# Why a bound on the marginal dimension does not count sites

Equation (38) of [QImagTime19] retains up to a given number of sites.
A one-site marginal has dimension two. The original dimension cutoff
at one tests no information at all on normalized states. We prove the
difference on the actual two basis states of a one-site register.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.MarginalTarget

open Matrix LocalSupport RegisterAlignment LatticeSupport

/-- Distinct matrices have strictly positive trace distance in the source model. -/
theorem traceDist_pos {I : Type*} [Fintype I] [DecidableEq I]
    {ρ σ : Matrix I I ℂ} (h : ρ ≠ σ) : 0 < traceDist ρ σ := by
  rw [traceDist, same_norm]
  exact lt_of_le_of_ne (Matrix.traceNorm_nonneg _) fun he =>
    h (sub_eq_zero.mp ((Matrix.traceNorm_zero_iff _).mp he.symm))

/-- Retaining all wires preserves every matrix entry in the corresponding basis. -/
theorem marginal_full {N : ℕ} (ψ : State (Fin N → Bool)) (x y : Fin N → Bool) :
    marginal Finset.univ ψ (fun i => x i) (fun i => y i) = pureDensity ψ x y := by
  let S : Finset (Fin N) := Finset.univ
  let e := (splitSites S).trans (Equiv.prodComm _ _)
  let z : {i // i ∉ S} → Bool := fun _ => false
  have : Subsingleton ({i // i ∉ S} → Bool) :=
    ⟨fun f g => funext fun i => (i.property (Finset.mem_univ _)).elim⟩
  have he (a : Fin N → Bool) : e.symm ((fun i => a i), z) = a := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext rfl (Subsingleton.elim _ _)
  change (∑ i, pureDensity ψ (e.symm ((fun j => x j),i)) (e.symm ((fun j => y j),i))) = _
  rw [Fintype.sum_subsingleton _ z, he, he]

private theorem trivial_factor {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq α] (e : ι ≃ α × β) (hα : Fintype.card α ≤ 1)
    {ψ : State ι} (hψ : ‖ψ‖ = 1) :
    partialTraceRight (reindexMatrix e (pureDensity ψ)) = 1 := by
  have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hα
  change partialTraceRight ((pureDensity ψ).submatrix e.symm e.symm) = 1
  rw [← reduced_eq e ψ]
  ext i j
  rw [Subsingleton.elim j i, Matrix.one_apply_eq]
  have ht := trace_one e hψ
  rw [Matrix.trace, Fintype.sum_subsingleton _ i] at ht
  exact ht

/-- Every pair of normalized states satisfies the older dimension-one
test with zero error. No assumption about the input coordinates is needed. -/
theorem dimension_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {ψ φ : State ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    ReducedTraceDistanceLe.{0,0,0} ψ φ 1 0 := by
  intro α β _ _ _ _ e hα
  rw [trivial_factor e hα hψ, trivial_factor e hα hφ, traceDist, same_norm,
    sub_self, Matrix.traceNorm_zero]

/-- Both inputs pass the former dimension cutoff at one. Their reduced
states on the sole site differ, so the site-count form fails at zero tolerance. -/
theorem one_site_counterexample :
    ∃ ψ φ : State (Fin 1 → Bool), ‖ψ‖ = 1 ∧ ‖φ‖ = 1 ∧
      ReducedTraceDistanceLe.{0,0,0} ψ φ 1 0 ∧
      ¬ MarginalsWithin (fun S => S.Nonempty) ψ φ 1 0 := by
  let x : Fin 1 → Bool := fun _ => false
  let y : Fin 1 → Bool := fun _ => true
  let ψ : State (Fin 1 → Bool) := EuclideanSpace.single x 1
  let φ : State (Fin 1 → Bool) := EuclideanSpace.single y 1
  have hψ : ‖ψ‖ = 1 := by simp [ψ]
  have hφ : ‖φ‖ = 1 := by simp [φ]
  refine ⟨ψ,φ,hψ,hφ,dimension_one hψ hφ,?_⟩
  intro h
  apply (not_lt_of_ge (h Finset.univ Finset.univ_nonempty (by simp)))
  apply traceDist_pos
  intro he
  have hxy : x ≠ y := fun h => Bool.false_ne_true (congrFun h 0)
  have hd := congrArg (fun M => M (fun i => x i) (fun i => x i)) he
  rw [marginal_full, marginal_full] at hd
  simp [ψ, φ, pureDensity, amp, hxy] at hd

end Qatlib.Papers.QImagTime19.MainResults.MarginalTarget
