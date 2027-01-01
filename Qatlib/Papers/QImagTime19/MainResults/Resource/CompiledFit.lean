/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.ComputedCircuit
public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Execution
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.ContinuousBudget

@[expose] public section

/-!
# Fitted QITE with a fully specified native gate list

Start with exact Pauli moments of the ideal product trajectory, local
Hamiltonians and the entries of the indicated matrix exponentials.
Charge the moment entries, all real arithmetic in the minimum-norm
fit and native parameter selection, and one execution of the returned
gate list. The selection cost includes Givens elimination exactly once.
Acquiring the moments, matrix exponentiation and bit complexity are
separate. An input table need not have any prescribed spectral gap.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.CompiledFit

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Matrix.Norms.L2Operator
open LocalSupport LocalFilter LatticeSupport CorrelationStep LocalSolver
open LatticeEvolution Synthesis Sequence ComputedTrajectory ComputedCircuit LocalCircuit

variable {N m n d k L q : ℕ}

/-- Each of the three charges is bounded on the same physical domains.
Parameter selection and execution use the actual generated program. -/
theorem bound (i : Fin N) {T : ℕ → Finset (Fin N)} (rule : FitRule) (A : Table T)
    (τ : ℝ) (Φ : ℕ → State (Bits N)) {U : ℕ → Matrix (Bits N) (Bits N) ℂ}
    (h : ∀ s < L, LocalUnitary (splitSites (T s)) (U s)) (hs : ∀ s < L, (T s).card ≤ q) :
    let w := Sequence.schedule (Givens.nativeSteps i T U) L
    cost T rule A τ Φ L w + Givens.nativeTotalWork i T U L ≤ L * (150 * 64^q) := by
  intro w
  have hg := (Givens.native_bound i h hs).2.2
  have hm : requests T L ≤ L * 64^q :=
    (request_bound hs).trans (Nat.mul_le_mul_left L (Nat.pow_le_pow_left (by decide) q))
  have ha := arithmetic rule A τ Φ hs
  unfold cost w
  linarith only [ha,hm,hg]

variable [NeZero m] {p : Fin N ↪ (Fin d → ℤ)} {S : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ} {ψ : State (Bits N)} {C β ε : ℝ}

/-- The fitted output on the actual gate list, including the
continuous target if the same cycle count meets the product budget. -/
theorem global (i : Fin N) (rule : FitRule)
    (hs : ∀ j, Supported (S j) (H j)) (hk : ∀ j, (S j).card ≤ k)
    (hh : ∀ j, (H j).IsHermitian) (hH : ∀ j, ‖H j‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hC : 0 < C) (hn : 0 < n) (hβ : 0 ≤ β) (ht : 2*β ≤ n) (hε : 0 < ε)
    (hc : ∀ s < n*m, Clustering p C (trotterSeq H (β/n) ψ s))
    (hfit : 2 * m * β^2 * rule.rate (2^GlobalCost.sites N k d n m C (ε/2)) ≤ n * ε) :
    let v := radius C n m (ε/2)
    let T := regions p S v
    let q := GlobalCost.sites N k d n m C (ε/2)
    let Φ := trotterSeq H (β/n) ψ
    let r := fun s => fitOn (T s) rule (terms T H s) (β/n) (Φ s)
    let U := fun s => lift (splitSites (T s)) (HamiltonianEvolution (r s).value.2 (β/n))
    let gs := Givens.nativeSteps i T U
    let w := Sequence.schedule gs (n*m)
    let total := cost T rule (terms T H) (β/n) Φ (n*m) w + Givens.nativeTotalWork i T U (n*m)
    (∀ j < n*m, Implements (U j) (gs j) ∧ Inside (EmptySupport.physical i (T j)) (gs j)) ∧
      reflectionLegal w ∧ QueryCount (reflectionCompile w) = 0 ∧
      GateCount (reflectionCompile w) ≤ (n*m) * Givens.gateBound q ∧
      total ≤ (n*m) * (150 * 64^q) ∧
      (total : ℝ) ≤ 150 * GlobalCost.curve (GlobalCost.exponent C (ε/2) k d) d (n*m) ∧
      (∀ φ, output w φ = qiteSeq U φ (n*m)) ∧ ‖Φ (n*m) - output w ψ‖ ≤ ε ∧
      (NormalizedProduct.productCycles H β ε ≤ n →
        ‖imaginaryStep (∑ j, H j) β ψ - output w ψ‖ ≤ 2*ε) := by
  intro v T q Φ r U gs w total
  have hr := fitted rule hs hk hh hH hψ hC hn hβ ht hε hc hfit
  have hl (s : ℕ) (h : s < n*m) : LocalUnitary (splitSites (T s)) (U s) := (hr.1 s h).1
  have hq (s : ℕ) (h : s < n*m) : (T s).card ≤ q := (hr.1 s h).2
  obtain ⟨hg,hp⟩ := Givens.compile_native_sequence i hl hq
  obtain ⟨hw,hz,_,_,hb,_,_,_,ho⟩ := hp (n*m) le_rfl
  have ht' : total ≤ (n*m) * (150 * 64^q) := bound i rule (terms T H) (β/n) Φ hl hq
  have he : ‖Φ (n*m) - output w ψ‖ ≤ ε := by
    rw [show output w ψ = _ from ho ψ]
    exact hr.2
  refine ⟨fun j hj => ⟨(hg j hj).1,(hg j hj).2.1⟩,hw,hz,hb,ht',?_,ho,he,?_⟩
  · refine (Nat.cast_le.mpr ht').trans ?_
    simpa only [Nat.cast_ofNat] using
      GlobalCost.envelope N k d 150 hC (half_pos hε) hn (Nat.pos_of_neZero m)
  · intro hcycles
    have hx := (NormalizedProduct.product_budget H hψ hβ hε hcycles).2.2
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (Φ (n*m)) _).trans (add_le_add hx he)

end Qatlib.Papers.QImagTime19.MainResults.Resource.CompiledFit
