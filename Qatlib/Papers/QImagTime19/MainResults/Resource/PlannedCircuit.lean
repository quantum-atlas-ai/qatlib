/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.ComputedCircuit
public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Schedule

@[expose] public section

/-!
# Counted two-level compilation for the real fitted QITE circuit

The same local pulses obtained from counted minimum-norm fits are
lowered to two-level programs by explicit Givens elimination. Their
native implementations realize these computed programs. The local
filter and pulse exponentials are supplied as matrices. Parameter
selection within the native implementation is separate from the
two-level factorization and the cost of executing the native gates.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.PlannedCircuit

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth (twoLevelProgram twoLevelLegal)
open scoped Matrix.Norms.L2Operator
open LocalSupport LocalFilter LatticeSupport CorrelationStep LocalSolver
open LatticeEvolution Synthesis Sequence ComputedTrajectory ComputedCircuit

variable {N m n d k L q : ℕ}

/-- Combined entries, arithmetic and execution, including the generation
of the two-level instructions from the supplied pulse matrices. -/
theorem bound {T : ℕ → Finset (Fin N)} (rule : FitRule) (A : Table T)
    (τ : ℝ) (Φ : ℕ → State (Bits N)) {w : List (ReflectionGate N)}
    {U : ℕ → Matrix (Bits N) (Bits N) ℂ}
    (h : ∀ s < L, LocalUnitary (splitSites (T s)) (U s)) (hs : ∀ s < L, (T s).card ≤ q)
    (hg : GateCount (reflectionCompile w) ≤ L * gateBudget q) :
    cost T rule A τ Φ L w + Givens.totalWork T U L ≤ L * (912 * 64^q) := by
  have hw := (Givens.total_bound h hs).trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 8 ≤ 64) q)))
  refine (Nat.add_le_add (ComputedCircuit.bound rule A τ Φ hs hg) hw).trans_eq ?_
  ring

variable [NeZero m] {p : Fin N ↪ (Fin d → ℤ)} {S : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ} {ψ : State (Bits N)} {C β ε : ℝ}

/-- Accuracy, gate support and implementation cost for one common
sequence. Each native subprogram realizes the two-level word output
by the counted elimination on its actual local pulse matrix. -/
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
    ∃ gs : ℕ → List (ReflectionGate N),
      (∀ j < n*m, let z := Givens.plan (T j) (U j)
        (∀ g ∈ z.value, twoLevelLegal g) ∧
        Implements (lift (SiteOrder.layout (T j)) (twoLevelProgram z.value)) (gs j) ∧
        Inside (EmptySupport.physical i (T j)) (gs j)) ∧
      let w := Sequence.schedule gs (n*m)
      reflectionLegal w ∧ QueryCount (reflectionCompile w) = 0 ∧
      GateCount (reflectionCompile w) ≤ (n*m) * gateBudget q ∧
      (↑(cost T rule (terms T H) (β/n) Φ (n*m) w + Givens.totalWork T U (n*m)) : ℝ) ≤
        912 * GlobalCost.curve (GlobalCost.exponent C (ε/2) k d) d (n*m) ∧
      (∀ φ, output w φ = qiteSeq U φ (n*m)) ∧ ‖Φ (n*m) - output w ψ‖ ≤ ε := by
  intro v T q Φ r U
  have hr := fitted rule hs hk hh hH hψ hC hn hβ ht hε hc hfit
  have hl (s : ℕ) (h : s < n*m) : LocalUnitary (splitSites (T s)) (U s) := (hr.1 s h).1
  have hq (s : ℕ) (h : s < n*m) : (T s).card ≤ q := (hr.1 s h).2
  obtain ⟨gs,hg,hp⟩ := Givens.compile_sequence i hl hq
  obtain ⟨hw,hz,_,hb,_,_,ho⟩ := hp (n*m) le_rfl
  refine ⟨gs,?_,hw,hz,hb,?_,ho,?_⟩
  · intro j hj
    obtain ⟨_,hi,_,ha,hu,_⟩ := hg j hj
    exact ⟨hu,ha,hi⟩
  · refine (Nat.cast_le.mpr (bound rule (terms T H) (β/n) Φ hl hq hb)).trans ?_
    simpa only [Nat.cast_ofNat] using
      GlobalCost.envelope N k d 912 hC (half_pos hε) hn (Nat.pos_of_neZero m)
  · rw [ho]
    exact hr.2

end Qatlib.Papers.QImagTime19.MainResults.Resource.PlannedCircuit
