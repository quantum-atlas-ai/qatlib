/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.FitInput
public import Qatlib.Papers.QImagTime19.MainResults.Resource.CompiledFit

@[expose] public section

/-!
# Native QITE gates with input-derived fit data

The cost indexed by Eq. (36) of arXiv:1901.07653v3 includes the
arithmetic for acquiring all ideal records from the original product
input, the minimum-norm fit, native gate parameter selection and one
execution. Local filter and pulse matrix exponentials are separate
analytic operations. The new acquisition term retains the cut width
and number of visits explicitly.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Matrix Resource LocalSupport LocalFilter LatticeSupport FinalSupport
open LatticeEvolution (index radius)
open LocalSolver ComputedTrajectory DenseElimination
open Qatlib.Foundations.PureStateMath (HamiltonianEvolution)
open scoped Matrix.Norms.L2Operator

variable {N m n d k L q r w : ℕ} [NeZero m] {S : Fin m → Finset (Fin N)}
  (h : ∀ j, (S j).Nonempty) (a : Fin N → State Bool) (A : Filters S)
  (τ : ℝ) (rule : FitRule) (T : ℕ → Finset (Fin N))

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open CorrelationStep ComputedCircuit Sequence Synthesis

/-- Measured scalar work of the contraction and fit, plus native
parameter selection and gate execution for a specified pulse family. -/
def charged (i : Fin N) (L : ℕ) (U : ℕ → Matrix (Bits N) (Bits N) ℂ) : ℕ :=
  (∑ t ∈ Finset.range L, (fit h a A τ rule T t).work) +
    GateCount (reflectionCompile (Sequence.schedule (Givens.nativeSteps i T U) L)) +
    Givens.nativeTotalWork i T U L

/-- Replace the hypothetical moment inputs of the existing compilation
bound by the acquired values. The same cost estimate can still include
the old per-entry overhead as an allowance. -/
theorem charged_le (ha : ∀ j, ‖a j‖ = 1) (ht : ∀ t, S (index m t) ⊆ T t)
    (hw : Width S w) (hr : LayerColoring.Incidence S r)
    (hq : ∀ t < n*m, (T t).card ≤ q) (i : Fin N) (U : ℕ → Matrix (Bits N) (Bits N) ℂ) :
    let Φ := trotterSeq (embedded A) τ (tensor a)
    let word := Sequence.schedule (Givens.nativeSteps i T U) (n*m)
    charged h a A τ rule T i (n*m) U ≤ (n*m) * readoutWork N w (n*r) q +
      (cost T rule (terms T (embedded A)) τ Φ (n*m) word + Givens.nativeTotalWork i T U (n*m)) := by
  intro Φ word
  let old t := (fitOn (T t) rule (terms T (embedded A) t) τ (Φ t)).work
  have hb : (∑ t ∈ Finset.range (n*m), (fit h a A τ rule T t).work) ≤
      (n*m) * readoutWork N w (n*r) q + ∑ t ∈ Finset.range (n*m), old t := by
    calc
      _ ≤ ∑ t ∈ Finset.range (n*m), (readoutWork N w (n*r) q + old t) := by
        refine Finset.sum_le_sum fun t hh => ?_
        have hx := Finset.mem_range.mp hh
        rw [(fit_spec h a A τ rule T ha t (ht t)).2]
        exact Nat.add_le_add (acquire_work h a A τ hw hr hx.le _ (hq t hx)) le_rfl
      _ = _ := by simp [Finset.sum_add_distrib]
  unfold charged cost
  dsimp only [word, old] at *
  omega

/-- A single native circuit generated from the original local Hamiltonian
blocks and product input. Every inverse-temperature prefix moment is
computed by a counted contraction. Both the execution identity and the
global error estimate apply to the very gate list being charged. -/
theorem fitted_program {p : Fin N ↪ (Fin d → ℤ)} {C β ε : ℝ} (i : Fin N)
    (ha : ∀ j, ‖a j‖ = 1) (hh : ∀ j, (A j).IsHermitian) (hnorm : ∀ j, ‖A j‖ ≤ 1)
    (hw : Width S w) (hr : LayerColoring.Incidence S r) (hk : ∀ j, (S j).card ≤ k)
    (hC : 0 < C) (hn : 0 < n) (hβ : 0 ≤ β) (ht : 2*β ≤ n) (hε : 0 < ε)
    (hc : ∀ t < n*m, Clustering p C (trotterSeq (embedded A) (β/n) (tensor a) t))
    (hfit : 2 * m * β^2 * rule.rate (2^GlobalCost.sites N k d n m C (ε/2)) ≤ n * ε) :
    let T := regions p S (radius C n m (ε/2))
    let q := GlobalCost.sites N k d n m C (ε/2)
    let U := pulse h a A (β/n) rule T
    let gs := Givens.nativeSteps i T U
    let word := Sequence.schedule gs (n*m)
    (∀ j < n*m, Implements (U j) (gs j) ∧ Inside (EmptySupport.physical i (T j)) (gs j)) ∧
      reflectionLegal word ∧ QueryCount (reflectionCompile word) = 0 ∧
      GateCount (reflectionCompile word) ≤ (n*m) * Givens.gateBound q ∧
      charged h a A (β/n) rule T i (n*m) U ≤
        (n*m) * (readoutWork N w (n*r) q + 150 * 64^q) ∧
      (∀ φ, output word φ = qiteSeq U φ (n*m)) ∧
      ‖trotterSeq (embedded A) (β/n) (tensor a) (n*m) - output word (tensor a)‖ ≤ ε ∧
      (NormalizedProduct.productCycles (embedded A) β ε ≤ n →
        ‖imaginaryStep (∑ j, embedded A j) β (tensor a) - output word (tensor a)‖ ≤ 2*ε) := by
  let T := regions p S (radius C n m (ε/2))
  let q := GlobalCost.sites N k d n m C (ε/2)
  have hsup (t : ℕ) : S (index m t) ⊆ T t := subset_neighborhood _ _ (le_max_left _ _)
  have hx := tensor_unit ha
  have h₁ := embedded_support A
  have h₂ := embedded_hermitian hh
  have h₃ := embedded_norm hnorm
  have hq (t : ℕ) (ht' : t < n*m) : (T t).card ≤ q :=
    ((fitted rule h₁ hk h₂ h₃ hx hC hn hβ ht hε hc hfit).1 t ht').2
  obtain ⟨hsteps,hl,hz,hg,hcost,_,ho,he,hhit⟩ :=
    CompiledFit.global i rule h₁ hk h₂ h₃ hx hC hn hβ ht hε hc hfit
  dsimp only
  rw [pulse_eq h a A (β/n) rule T ha hsup]
  refine ⟨hsteps,hl,hz,hg,?_,ho,he,hhit⟩
  rw [Nat.mul_add]
  exact (charged_le h a A (β/n) rule T ha hsup hw hr hq i _).trans
    (Nat.add_le_add_left hcost _)

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
