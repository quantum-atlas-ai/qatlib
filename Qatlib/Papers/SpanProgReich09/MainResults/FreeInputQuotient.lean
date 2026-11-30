/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

/-!
# Removing free span-program input vectors

[Reichardt2009SpanPrograms], Proposition 4.10 and Eqs. (4.33)–(4.34)
([arXiv:0904.2759v1, pp. 22–23](https://arxiv.org/pdf/0904.2759v1#page=22)).
Fix the set of available labeled inputs. The free input span is the range of
their linear combination map. Quotienting by this range is the coordinate-free
version of projecting the target and each labeled vector onto the orthogonal
complement. It preserves both complete feasible cost sets. Negative witnesses
are expressed as linear functionals, the adjoints of the paper's dual vectors.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.SpanProgReich09.MainResults

variable {F V ι : Type*} [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]
  [Fintype ι]

/-- The available labeled columns applied to a coefficient vector. -/
def labeledCombination (v : ι → V) (available : Finset ι) (w : ι → ℂ) : V :=
  ∑ i ∈ available, w i • v i

/-- Positive witness costs, with the free coefficients carrying no weight. -/
noncomputable def positiveCosts (free : F →ₗ[ℂ] V) (t : V) (v : ι → V)
    (available : Finset ι) (cost : ι → ℝ) : Set ℝ :=
  { r | ∃ (w : ι → ℂ) (u : F), free u + labeledCombination v available w = t ∧
      r = ∑ i, cost i * ‖w i‖ ^ 2 }

/-- Negative witness costs measured on all labeled columns. -/
noncomputable def negativeCosts (free : F →ₗ[ℂ] V) (t : V) (v : ι → V)
    (available : Finset ι) (cost : ι → ℝ) : Set ℝ :=
  { r | ∃ ℓ : V →ₗ[ℂ] ℂ, ℓ t = 1 ∧ (∀ u, ℓ (free u) = 0) ∧
      (∀ i ∈ available, ℓ (v i) = 0) ∧ r = ∑ i, cost i * ‖ℓ (v i)‖ ^ 2 }

omit [Fintype ι] in
private theorem map_labeled_combination {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (q : V →ₗ[ℂ] Q) (v : ι → V) (available : Finset ι) (w : ι → ℂ) :
    q (labeledCombination v available w) = labeledCombination (fun i => q (v i)) available w := by
  simp [labeledCombination, map_sum]

/-- Modding out the free-input range preserves all positive witness costs, as in Eq. (4.34). -/
theorem quotient_positive_costs (free : F →ₗ[ℂ] V) (t : V) (v : ι → V)
    (available : Finset ι) (cost : ι → ℝ) :
    positiveCosts (0 : F →ₗ[ℂ] V ⧸ free.range) (free.range.mkQ t)
        (fun i => free.range.mkQ (v i)) available cost = positiveCosts free t v available cost := by
  ext r
  change (∃ (w : ι → ℂ) (u : F), (0 : F →ₗ[ℂ] V ⧸ free.range) u +
    labeledCombination (fun i => free.range.mkQ (v i)) available w = free.range.mkQ t ∧
    r = ∑ i, cost i * ‖w i‖ ^ 2) ↔ _
  simp only [LinearMap.zero_apply, zero_add, ← map_labeled_combination]
  constructor
  · rintro ⟨w, _, h, hr⟩
    have hm : t - labeledCombination v available w ∈ free.range := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change free.range.mkQ (t - labeledCombination v available w) = 0
      rw [map_sub, h, sub_self]
    obtain ⟨u, hu⟩ := hm
    exact ⟨w, u, by rw [hu]; abel, hr⟩
  · rintro ⟨w, u, h, hr⟩
    have hz : free.range.mkQ (free u) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨u, rfl⟩
    refine ⟨w, 0, ?_, hr⟩
    simpa only [map_add, hz, zero_add] using congrArg free.range.mkQ h

/-- A negative witness vanishing on the free span factors through the quotient at the same cost. -/
theorem quotient_negative_costs (free : F →ₗ[ℂ] V) (t : V) (v : ι → V)
    (available : Finset ι) (cost : ι → ℝ) :
    negativeCosts (0 : F →ₗ[ℂ] V ⧸ free.range) (free.range.mkQ t)
        (fun i => free.range.mkQ (v i)) available cost = negativeCosts free t v available cost := by
  ext r
  constructor
  · rintro ⟨ℓ, ht, _, hv, hr⟩
    have hz (u : F) : free.range.mkQ (free u) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨u, rfl⟩
    exact ⟨ℓ.comp free.range.mkQ, ht, fun u => by simp [hz u], hv, hr⟩
  · rintro ⟨ℓ, ht, hf, hv, hr⟩
    have hker : free.range ≤ ℓ.ker := by
      rintro _ ⟨u, rfl⟩
      exact LinearMap.mem_ker.mpr (hf u)
    refine ⟨free.range.liftQ ℓ hker, ?_, by simp, ?_, ?_⟩
    · simpa only [Submodule.mkQ_apply, Submodule.liftQ_apply] using ht
    · simpa only [Submodule.mkQ_apply, Submodule.liftQ_apply] using hv
    · simpa only [Submodule.mkQ_apply, Submodule.liftQ_apply] using hr

/-- The strict quotient preserves acceptance and both infimal witness costs per input. -/
theorem strict_quotient_preserves_witness_costs (free : F →ₗ[ℂ] V) (t : V) (v : ι → V)
    (available : Finset ι) (cost : ι → ℝ) :
    let reducedPositive := positiveCosts (0 : F →ₗ[ℂ] V ⧸ free.range) (free.range.mkQ t)
      (fun i => free.range.mkQ (v i)) available cost
    let reducedNegative := negativeCosts (0 : F →ₗ[ℂ] V ⧸ free.range) (free.range.mkQ t)
      (fun i => free.range.mkQ (v i)) available cost
    (reducedPositive.Nonempty ↔ (positiveCosts free t v available cost).Nonempty) ∧
      sInf reducedPositive = sInf (positiveCosts free t v available cost) ∧
      sInf reducedNegative = sInf (negativeCosts free t v available cost) := by
  dsimp only
  rw [quotient_positive_costs, quotient_negative_costs]
  exact ⟨Iff.rfl, rfl, rfl⟩

end Qatlib.Papers.SpanProgReich09.MainResults
