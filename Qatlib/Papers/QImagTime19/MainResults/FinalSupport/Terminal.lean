/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.SmallReadout
public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.EncodedBlock
public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Dilution
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A common pure output for all small regions

Start with a target vector whose active qubits are nearly pure except
on E. The other qubits have known pure marginals. Either the whole
register fits in the block budget or there are enough physical sites
to spread a purification of the marginal on E. In both cases just one
joint block and single-site factors suffice, with no ancillary sites.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator

open Encoding

variable {N t : ℕ} {E A : Finset (Fin N)} {ψ : State (Bits N)} {u : Fin N → State Bool}

/-- Use the given input direction on untouched sites and a witnessing
direction on each nearly pure active site. -/
theorem directions (hψ : ‖ψ‖ = 1) (hu : ∀ i, ‖u i‖ = 1)
    (ho : ∀ i, i ∉ A → (inner ℂ (u i) (act (qubit ψ i) (u i))).re = 1)
    (hg : ∀ i ∈ A, i ∉ E → PureEnough (t:ℝ)⁻¹ ψ i) :
    ∃ a : Fin N → State Bool, (∀ i, ‖a i‖ = 1) ∧ (∀ i, i ∉ A → a i = u i) ∧
      ∀ i, i ∉ E → ‖ψ - act (wire i (ray (a i))) ψ‖ ≤ Real.sqrt ((t:ℝ)⁻¹) := by
  have hx (i : Fin N) : ∃ w : State Bool, ‖w‖ = 1 ∧ (i ∉ A → w = u i) ∧
      (i ∉ E → 1 - (t:ℝ)⁻¹ ≤ (inner ℂ w (act (qubit ψ i) w)).re) := by
    by_cases hi : i ∈ A
    · by_cases he : i ∈ E
      · exact ⟨u i,hu i,fun _ => rfl,fun h => (h he).elim⟩
      obtain ⟨w,hw,h⟩ := hg i hi he
      exact ⟨w,hw,fun h => (h hi).elim,fun _ => h⟩
    · refine ⟨u i,hu i,fun _ => rfl,fun _ => ?_⟩
      rw [ho i hi]
      exact sub_le_self _ (by positivity)
  choose a ha using hx
  refine ⟨a,fun i => (ha i).1,fun i => (ha i).2.1,?_⟩
  intro i hi
  apply Real.le_sqrt_of_sq_le
  rw [discarded i hψ (ha i).1]
  linarith only [(ha i).2.2 hi]

/-- The same vector approximates every region. Only the cardinality
of E, the repetition parameter and the region size enter the bounds. -/
theorem terminal (ht : 0 < t) (hψ : ‖ψ‖ = 1) (hu : ∀ i, ‖u i‖ = 1)
    (ho : ∀ i, i ∉ A → (inner ℂ (u i) (act (qubit ψ i) (u i))).re = 1)
    (hg : ∀ i ∈ A, i ∉ E → PureEnough (t:ℝ)⁻¹ ψ i) :
    ∃ (B : Finset (Fin N)) (b : (B → Bool) → ℂ) (a : Fin N → State Bool) (χ : State (Bits N)),
      B.card ≤ E.card + t * (E.card + 1) ∧ (∀ i, ‖a i‖ = 1) ∧ (∀ i, i ∉ A → a i = u i) ∧
      ‖χ‖ = 1 ∧ (∀ x, amp χ x = b (fun j : B => x j) * ∏ i ∈ Bᶜ, amp (a i) (x i)) ∧
      ∀ S, traceDist (marginal S ψ) (marginal S χ) ≤ S.card * (8 * Real.sqrt ((t:ℝ)⁻¹)) := by
  by_cases hn : N ≤ E.card + t * (E.card + 1)
  · let b (x : ↥(Finset.univ : Finset (Fin N)) → Bool) := amp ψ fun i => x ⟨i,Finset.mem_univ _⟩
    refine ⟨Finset.univ,b,u,ψ,by simpa using hn,hu,fun _ _ => rfl,hψ,?_,?_⟩
    · intro x
      simp [b]
    · intro S
      refine (MarginalControl.region_le S hψ hψ).trans ?_
      rw [sub_self,norm_zero,mul_zero]
      positivity
  have hs : Fintype.card (Option ↥E × Fin t) ≤ Fintype.card (Rest E) := by
    rw [Fintype.card_prod,Fintype.card_option,Fintype.card_coe,Fintype.card_fin,mul_comm]
    unfold Rest
    rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hs
  obtain ⟨a,ha,ha',he⟩ := directions hψ hu ho hg
  let χ := encode E a f (root E ψ)
  obtain ⟨hc,hm⟩ := exact_marginal E a f hψ ha ht
  obtain ⟨b,hb⟩ := factorization E a f (root E ψ)
  refine ⟨block E f,b,a,χ,block_size E f,ha,ha',hc,hb,?_⟩
  exact small_readout hψ hc (Real.sqrt_nonneg _) hm.symm
    (fun i hi => ⟨a i,ha i,he i hi,projection_error E a f ha hψ hi⟩)

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
