/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.MultiControl.NoWorkTwoLevelSynthesis

@[expose] public section

/-!
# Fixed-gate tables for control flags

Use the dirty-wire construction of `NoWorkTwoLevelSynthesis`
[BarencoEtAl1995]. Here the table itself must be a function of the
wires, for reuse by the numerical gate compiler of arXiv:1901.07653v3,
Eq. (36). It uses only fixed X, CNOT and fifteen-gate Toffoli
templates. No parameter depends on the input matrix.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.GateVocab

open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CircuitImpl.MultiControl

variable {N : ℕ} {m : ℕ} {c w : ℕ → Fin N} {s t : Fin N}

/-- The table using up to `m-2` borrowed bits. For three or more
controls, the existing borrowed-bit sequence restores all of them. -/
def chain (c w : ℕ → Fin N) (t : Fin N) : ℕ → List (ReflectionGate N)
  | 0 => knownFlipSteps [t]
  | 1 => [.inr (c 0,t)]
  | 2 => toffoliLocalSteps (c 0) (c 1) t
  | j+3 => noWorkBorrowedAndSteps c w t (j+1)

/-- Legality and basis action, specialized to `chain`. -/
theorem chain_spec (hc : Set.InjOn c (Set.Iio m)) (hw : Set.InjOn w (Set.Iio (m-2)))
    (hcw : ∀ i < m, ∀ j < m-2, c i ≠ w j)
    (hct : ∀ i < m, c i ≠ t) (hwt : ∀ j < m-2, w j ≠ t) :
    let gs := chain c w t m
    reflectionLegal gs ∧ gs.length ≤ 60*m+1 ∧
      ∀ x : Reg N, Run 1 (reflectionCompile gs) (Ket x) =
        Ket (Function.update x t (x t ^^ noWorkPrefixAnd (fun i => x (c i)) m)) := by
  match m with
  | 0 =>
    refine ⟨knownFlipSteps_legal _, by simp [chain, knownFlipSteps], ?_⟩
    intro x
    rw [chain, knownFlipSteps_action [t] (by simp)]
    congr 1
    funext i
    by_cases hi : i = t
    · subst i
      simp [noWorkPrefixAnd]
    · simp [hi]
  | 1 =>
    refine ⟨?_,by simp [chain],?_⟩
    · intro g hg
      obtain rfl := List.mem_singleton.mp hg
      exact hct 0 (by decide)
    · intro x
      simp only [chain, reflectionCompile, List.map_cons, List.map_nil, run_gate, run_nil,
        reflectionGateMatrix]
      simpa [noWorkPrefixAnd,List.range_succ] using!
        applyGate_cnotGate_ket N (c 0) t (hct 0 (by decide)) x
  | 2 =>
    have h01 : c 0 ≠ c 1 := fun he => Nat.zero_ne_one (hc (by simp) (by simp) he)
    have h0 := hct 0 (by decide)
    have h1 := hct 1 (by decide)
    refine ⟨toffoliLocalSteps_legal _ _ _ h01 h0 h1,?_,?_⟩
    · rw [chain, toffoliLocalSteps_length]
      decide
    · intro x
      simpa [chain, noWorkPrefixAnd,List.range_succ] using!
        (local_toffoli_fifteen_exact N _ _ _ h01 h0 h1).2.2 x
  | j+3 =>
    have hp : noWorkDirtyPrefixLayout c w (j+1) :=
      ⟨hc.mono (Set.Iio_subset_Iio (by omega)), hw,
        fun i hi k hk => hcw i (by omega) k hk⟩
    have hl : ∀ k < j+1, c (j+1+1) ≠ w k := hcw _ (by omega)
    refine ⟨noWorkBorrowedAndSteps_legal c w t (j+1) (by omega) hp hl hct hwt, ?_,
      noWorkBorrowedAndSteps_ket c w t (j+1) (by omega) hp hl hct hwt⟩
    rw [chain, noWorkBorrowedAndSteps_length _ _ _ _ (by omega)]
    omega

/-- The prefix conjunction depends only on the specified bits. -/
theorem prefix_eq {f g : ℕ → Bool} (h : ∀ i < m, f i = g i) :
    noWorkPrefixAnd f m = noWorkPrefixAnd g m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [noWorkPrefixAnd_succ, noWorkPrefixAnd_succ, h k (by omega),
      ih (fun i hi => h i (by omega))]

/-- A write outside the controls leaves the prefix unchanged. -/
theorem prefix_update (h : ∀ i < m, c i ≠ t) (x : Reg N) (b : Bool) :
    noWorkPrefixAnd (fun i => Function.update x t b (c i)) m =
      noWorkPrefixAnd (fun i => x (c i)) m :=
  prefix_eq fun i hi => Function.update_of_ne (h i hi) _ _

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
