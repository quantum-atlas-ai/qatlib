/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Compression
public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Projection
public import Qatlib.Papers.QImagTime19.MainResults.MarginalControl
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Simultaneous local readout from a common exceptional marginal

If two normalized vectors have identical marginal on E and agree
approximately with the same pure direction on each other qubit, a
test on s physical sites has error at most eight times s times the
one-site projection error. The estimate does not depend on how many
sites are discarded or require connectivity of the readout.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator

open BackwardTest

variable {N : ℕ} {A B : Matrix (Bits N) (Bits N) ℂ} {ψ φ : State (Bits N)}
  {i : Fin N} {u : State Bool} {E S : Finset (Fin N)} {r : ℝ}

private theorem one_error (hu : ‖u‖ = 1) (hψ : ‖ψ‖ = 1)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    (he : let P := wire i (ray u)
      P * A * P = P * B * P)
    (hp : ‖ψ - act (wire i (ray u)) ψ‖ ≤ r) :
    ‖inner ℂ ψ (act A ψ) - inner ℂ ψ (act B ψ)‖ ≤ 4*r := by
  let P := wire i (ray u)
  have hP : Pᴴ = P := by
    unfold P
    rw [← wire_adjoint,(ray_hermitian u).eq]
  have hn : ‖act P ψ‖ ≤ 1 := by
    have hn := discarded i hψ hu
    rw [← ray_test,projected_norm i ψ hu,Complex.ofReal_re] at hn
    unfold P
    nlinarith only [hn,sq_nonneg (‖ψ - act (wire i (ray u)) ψ‖)]
  have hx : inner ℂ (act P ψ) (act A (act P ψ)) = inner ℂ (act P ψ) (act B (act P ψ)) := by
    rw [pull,pull,hP]
    exact congrArg (fun X => inner ℂ ψ (act X ψ)) he
  have h₁ := MarginalControl.subnormalized hψ.le hn ha
  have h₂ := MarginalControl.subnormalized hψ.le hn hb
  rw [hx] at h₁
  refine (norm_sub_le_norm_sub_add_norm_sub _ (inner ℂ (act P ψ) (act B (act P ψ))) _).trans ?_
  rw [norm_sub_rev _ (inner ℂ ψ (act B ψ))]
  change ‖ψ - act P ψ‖ ≤ r at hp
  linarith only [h₁,h₂,hp]

private theorem same (he : marginal E ψ = marginal E φ) (ha : Supported E A) :
    inner ℂ ψ (act A ψ) = inner ℂ φ (act A φ) := by
  obtain ⟨M,rfl⟩ := ha
  have h (x : State (Bits N)) : (M * marginal E x).trace =
      inner ℂ x (act (lift (splitSites E) M) x) := by
    rw [marginal_eq]
    exact FilterIdentity.test ((splitSites E).trans (Equiv.prodComm _ _)) _ _
  rw [← h,← h,he]

/-- Remove sites outside E from the test, one site at a time. -/
theorem test_error (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (hr : 0 ≤ r)
    (he : marginal E ψ = marginal E φ)
    (hg : ∀ j, j ∉ E → ∃ a : State Bool, ‖a‖ = 1 ∧
      ‖ψ - act (wire j (ray a)) ψ‖ ≤ r ∧ ‖φ - act (wire j (ray a)) φ‖ ≤ r)
    (ha : Supported S A) (hh : A.IsHermitian) (hn : ‖A‖ ≤ 1) :
    ‖inner ℂ ψ (act A ψ) - inner ℂ φ (act A φ)‖ ≤ S.card * (8*r) := by
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    by_cases hs : S ⊆ E
    · rw [same he (enlarge hs ha),sub_self,norm_zero]
      positivity
    obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp hs
    obtain ⟨a,ha',hx,hy⟩ := hg j hj'
    obtain ⟨B,hb,hb',hn',hc⟩ := compress hj ha' ha hh hn
    have h₁ := one_error ha' hψ hn hn' hc hx
    have h₂ := one_error ha' hφ hn hn' hc hy
    have h₃ := ih (S.erase j) (Finset.erase_ssubset hj) hb hb' hn'
    have hcard : (S.card:ℝ) = (S.erase j).card + (1:ℝ) := by
      exact_mod_cast (Finset.card_erase_add_one hj).symm
    refine (norm_sub_le_norm_sub_add_norm_sub _ (inner ℂ ψ (act B ψ)) _).trans ?_
    have h₄ := norm_sub_le_norm_sub_add_norm_sub (inner ℂ ψ (act B ψ))
      (inner ℂ φ (act B φ)) (inner ℂ φ (act A φ))
    rw [norm_sub_rev (inner ℂ φ (act B φ)) _] at h₄
    rw [hcard]
    linarith only [h₁,h₂,h₃,h₄]

/-- Trace norm on any physical region with a common exceptional marginal. -/
theorem small_readout (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (hr : 0 ≤ r)
    (he : marginal E ψ = marginal E φ)
    (hg : ∀ j, j ∉ E → ∃ a : State Bool, ‖a‖ = 1 ∧
      ‖ψ - act (wire j (ray a)) ψ‖ ≤ r ∧ ‖φ - act (wire j (ray a)) φ‖ ≤ r)
    (S : Finset (Fin N)) : traceDist (marginal S ψ) (marginal S φ) ≤ S.card * (8*r) := by
  rw [marginal_eq,marginal_eq]
  apply OutsideTest.test_bound
  intro A _ hh hn
  rw [Matrix.mul_sub,Matrix.trace_sub,FilterIdentity.test,FilterIdentity.test]
  exact test_error hψ hφ hr he hg ⟨A,rfl⟩ hh hn

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
