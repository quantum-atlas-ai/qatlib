/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.LocalOutput
public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Charge
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.ContinuousBudget
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Terminal local accuracy on an actual gate list

Compile a single pass over the original term supports. The last
support may include the exceptional block, paid for once. This
works for an arbitrarily long target product. It is an execution
bound for a known terminal construction, independent of any claim
about learning its data or following each intermediate state.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Resource Resource.Synthesis CorrelationStep LocalSolver.NormalizedProduct

variable {N d m k L n : ℕ} [NeZero m]
    {p : Fin N ↪ (Fin d → ℤ)} {S : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ} {ψ : State (Bits N)} {C τ β ε : ℝ}

/-- Single-pass execution budget. The second term scales with the
terminal block size and does not carry a multiplicity of m. -/
def outputBudget (N m k d s : ℕ) (C ε : ℝ) :=
  (m-1) * gateBudget (min N k) + gateBudget (min N (blockBudget d C s ε + k))

/-- A legal list of one-qubit and controlled-NOT gates. It acts on the
original register and one choice works for all readouts simultaneously. -/
theorem local_program (i : Fin N) (s : ℕ) (hC : 0 < C) (hε : 0 < ε)
    (hs : ∀ j, Supported (S j) (H j)) (hk : ∀ j, (S j).card ≤ k)
    (hψ : ‖ψ‖ = 1) (hp : ProductClustering.Product ψ)
    (hc : Clustering p C (trotterSeq H τ ψ L)) :
    ∃ w : List (ReflectionGate N), reflectionLegal w ∧ QueryCount (reflectionCompile w) = 0 ∧
      GateCount (reflectionCompile w) ≤ outputBudget N m k d s C ε ∧
      cnots w ≤ outputBudget N m k d s C ε ∧
      ∀ connected, MarginalsWithin connected (trotterSeq H τ ψ L) (Sequence.output w ψ) s ε := by
  obtain ⟨B,U,hb,hu,he⟩ := ordered_output s le_rfl hC hε hs hψ hp hc
  obtain ⟨gs,_,hl,hq,_,hg,hc',hw⟩ := compile_ordered i (Nat.pos_of_neZero m) hk hb hu
  refine ⟨Sequence.schedule gs m,hl,hq,hg,hc',?_⟩
  rw [hw]
  exact he

omit [NeZero m] in
/-- Insert a normalized intermediate vector in a local trace estimate. -/
theorem via_product {x y z : State (Bits N)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ht : ‖x - y‖ ≤ ε/4)
    {s : ℕ} {connected : Finset (Fin N) → Prop}
    (he : MarginalsWithin connected y z s (ε/2)) :
    MarginalsWithin connected x z s ε := by
  intro R hr hs
  have h₁ := (MarginalControl.region_le R hx hy).trans (mul_le_mul_of_nonneg_left ht
    (by norm_num : (0:ℝ) ≤ 2))
  have h₂ := he R hr hs
  rw [traceDist,RegisterAlignment.same_norm] at h₁ h₂ ⊢
  have h := Matrix.traceNorm_add_le (marginal R x - marginal R y) (marginal R y - marginal R z)
  rw [sub_add_sub_cancel] at h
  exact h.trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- The same local readout guarantee for the normalized continuous
imaginary-time state. The product is used to choose the terminal data,
while the gate list itself needs just m slots. -/
theorem continuous_program (i : Fin N) (s : ℕ) (hC : 0 < C) (hε : 0 < ε)
    (hs : ∀ j, Supported (S j) (H j)) (hk : ∀ j, (S j).card ≤ k)
    (hψ : ‖ψ‖ = 1) (hp : ProductClustering.Product ψ) (hβ : 0 ≤ β)
    (hn : productCycles H β (ε/4) ≤ n)
    (hc : Clustering p C (trotterSeq H (β/n) ψ (n*m))) :
    ∃ w : List (ReflectionGate N), reflectionLegal w ∧ QueryCount (reflectionCompile w) = 0 ∧
      GateCount (reflectionCompile w) ≤ outputBudget N m k d s C (ε/2) ∧
      ∀ connected, MarginalsWithin connected (imaginaryStep (∑ j, H j) β ψ)
        (Sequence.output w ψ) s ε := by
  obtain ⟨w,hl,hq,hb,_,he⟩ := local_program i s hC (half_pos hε) hs hk hψ hp hc
  obtain ⟨_,_,ht⟩ := product_budget H hψ hβ (by positivity) hn
  exact ⟨w,hl,hq,hb,fun conn => via_product (norm_imaginaryStep_eq_one hψ)
    (trotterSeq_norm_eq_one H _ hψ _) ht (he conn)⟩

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
