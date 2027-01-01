/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.ComputedTrajectory
public import Qatlib.Papers.QImagTime19.MainResults.Resource.GlobalCost
public import Qatlib.Papers.QImagTime19.MainResults.Resource.LocalCircuit
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# One circuit for the fitted QITE trajectory and its costs

Count the input moment entries, the operations of the complete local
arithmetic solve and one execution of the compiled program separately
and together. The data are exact ideal-trajectory moments, local terms
and their local filters. No complexity for obtaining these inputs,
selecting the pulse decomposition or evaluating a matrix exponential
is included. The error estimate charges a separate fitting term.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.ComputedCircuit

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Matrix.Norms.L2Operator
open LocalSupport LocalFilter LatticeSupport CorrelationStep LocalSolver
open LatticeEvolution Synthesis Sequence ComputedTrajectory LocalCircuit

variable {N m n d k : ℕ}

/-- Each moment table, arithmetic fit and compiled gate execution is
charged once, using the actual sizes of the local domains. -/
def cost (T : ℕ → Finset (Fin N)) (rule : FitRule) (A : Table T)
    (τ : ℝ) (Φ : ℕ → State (Bits N)) (L : ℕ) (w : List (ReflectionGate N)) : ℕ :=
  requests T L + (∑ s ∈ Finset.range L, (fitOn (T s) rule (A s) τ (Φ s)).work) +
    GateCount (reflectionCompile w)

/-- Uniform local bound for the sum of the three counts. -/
theorem bound {T : ℕ → Finset (Fin N)} (rule : FitRule) (A : Table T)
    (τ : ℝ) (Φ : ℕ → State (Bits N)) {L q : ℕ} {w : List (ReflectionGate N)}
    (hs : ∀ s < L, (T s).card ≤ q) (hg : GateCount (reflectionCompile w) ≤ L * gateBudget q) :
    cost T rule A τ Φ L w ≤ L * (897 * 64^q) := by
  have h : 4^q + 128 * 64^q + gateBudget q ≤ 897 * 64^q := by
    have ht := DenseWork.total q
    rw [DenseWork.full] at ht
    omega
  refine le_trans ?_ (Nat.mul_le_mul_left L h)
  rw [Nat.mul_add, Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (request_bound hs) (arithmetic rule A τ Φ hs)) hg

variable [NeZero m] {p : Fin N ↪ (Fin d → ℤ)} {S : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ} {ψ : State (Bits N)} {C β ε : ℝ}

/-- The counted arithmetic produces a sequence of local pulses of the
prescribed width and accuracy before circuit decomposition. -/
theorem fitted (rule : FitRule)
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
    (∀ s < n*m, LocalUnitary (splitSites (T s)) (U s) ∧ (T s).card ≤ q) ∧
      ‖Φ (n*m) - qiteSeq U ψ (n*m)‖ ≤ ε := by
  intro v T q Φ r U
  have hr := ComputedTrajectory.trajectory rule hs hk hh hH hψ hβ hn ht
    (show 0 ≤ v from le_max_left _ _) hc
  have hq (s : ℕ) (h : s < n*m) : (T s).card ≤ q := (hr.1 s h).2.2.1
  refine ⟨fun s h => ⟨(hr.1 s h).1,hq s h⟩,?_⟩
  have hf : m * β^2 / n * rule.rate (2^q) ≤ ε/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)]
    change 2 * m * β^2 * rule.rate (2^q) ≤ n * ε at hfit
    linarith only [hfit]
  exact hr.2.trans ((add_le_add (LatticeEvolution.budget hC hn (half_pos hε)) hf).trans_eq
    (add_halves _))

/-- With separate half-budgets for localization and the fitted pulses,
the same legal circuit realizes the computed solution on all inputs
and attains the target accuracy on the given initial state. -/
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
    ∃ w : List (ReflectionGate N), reflectionLegal w ∧ QueryCount (reflectionCompile w) = 0 ∧
      GateCount (reflectionCompile w) ≤ (n*m) * gateBudget q ∧
      (cost T rule (terms T H) (β/n) Φ (n*m) w : ℝ) ≤
        897 * GlobalCost.curve (GlobalCost.exponent C (ε/2) k d) d (n*m) ∧
      (∀ φ, output w φ = qiteSeq U φ (n*m)) ∧ ‖Φ (n*m) - output w ψ‖ ≤ ε := by
  intro v T q Φ r U
  have hr := fitted rule hs hk hh hH hψ hC hn hβ ht hε hc hfit
  have hq (s : ℕ) (h : s < n*m) : (T s).card ≤ q := (hr.1 s h).2
  obtain ⟨gs,_,hg⟩ := compile_sequence (U := U) i (fun s h => (hr.1 s h).1) hq
  obtain ⟨hl,hz,_,hb,_,ho⟩ := hg (n*m) le_rfl
  refine ⟨Sequence.schedule gs (n*m),hl,hz,hb,?_,ho,?_⟩
  · refine (Nat.cast_le.mpr (bound rule (terms T H) (β/n) Φ hq hb)).trans ?_
    simpa only [Nat.cast_ofNat] using
      GlobalCost.envelope N k d 897 hC (half_pos hε) hn (Nat.pos_of_neZero m)
  · rw [ho]
    exact hr.2

end Qatlib.Papers.QImagTime19.MainResults.Resource.ComputedCircuit
