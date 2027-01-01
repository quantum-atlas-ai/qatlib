/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.FiniteRILayouts

@[expose] public section

/-!
# Finite repeated maps at an arbitrary prescribed positive count

The construction supplies ordinary oracle instructions, the exact
integer charges and bath preparation words. The induced trace norm bound
compares both physical layouts directly to the finite RI map.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.FiniteRI

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Papers.RepeatedLind23.MainResults.Signal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability

variable {D m L : ℕ} {K : Fin m → ℕ}
open Qatlib.Papers.RepeatedLind23.MainResults.Direct
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Papers.RepeatedLind23.MainResults.Ordinary

variable {n : ℕ} {ε : ℝ}

/-- A physical realization of the finite target with charged pulse and bath
words and no generator comparison in its specification. -/
def ImplementsMap (a : Terms D L) (v : ∀ i, Terms D (K i)) (p ω : Fin m → ℝ)
    (n : ℕ) (t ε : ℝ) (b : ∀ i, SequenceAt D L (K i)) (u : Fin m → List ℕ) : Prop :=
  let d := degrees a v ω n t ε
  let δ := tolerance m n ε
  (∀ i, Legal (b i)) ∧
    (∀ i, localGate m a (v i) (ω i) (t/n) (b i) ∈ Matrix.unitaryGroup _ ℂ) ∧
    (∀ i, costs (b i) = if coefficientMass (weight m a (v i) (ω i) (t/n)) = 0 then
      (0,0,0) else (12*d i,6*d i,28*d i + 1)) ∧
    (∀ i, 2 * |p i - Preparation.probability (u i)| ≤ δ) ∧
    (∀ i j, j ∈ u i → 1 ≤ j ∧ j ≤ Preparation.precision δ) ∧
    charge n (fun i => (u i).length + 1) ≤ m*n*(Preparation.precision δ + 1) ∧
    Layout (exactMap a v p ω n t) a v ω n t (ε/2) b u ∧
    ∃ w : ∀ i, Word D L (K i), ∀ i, Replaces m a (v i) (ω i) (t/n) (d i) (w i) (b i)

/-- Simulate the finite map at its prescribed count, including counts that
would not suffice for a limiting Lindblad approximation. -/
theorem prescribed (hm : 0 < m) (hn : 0 < n) (a : Terms D L) (ha : a.op.IsHermitian)
    (v : ∀ i, Terms D (K i)) (p ω : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (t : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ (b : ∀ i, SequenceAt D L (K i)) (u : Fin m → List ℕ),
      ImplementsMap a v p ω n t ε b u := by
  let τ := t/n
  let δ := tolerance m n ε
  have hd : 0 < δ := tolerance_pos hm hn he
  choose w hw hx hq hg hW hew using fun i =>
    Direct.pulse (start L (K i)) (weight m a (v i) (ω i) τ) (branch a (v i))
      (branch_unitary a (v i)) _
      (Thermal.joint_hermitian (Thermal.share_hermitian ha m) _ _ _)
      (hamiltonian m a (v i) (ω i) τ) τ (half_pos hd) (cutoff_sufficient hm hn he he' _)
  choose b hb using fun i => replacement (hw i)
  choose u hl hB hp' _ using fun i => Preparation.synthesize (hp i).1 (hp i).2 hd
  refine ⟨b,u,fun i => (hb i).2.1,fun i => replacement_unitary (hb i),?_,
    hp',hB,charge_le _ _ hl,lift_layout ?_ hb,⟨w,hb⟩⟩
  · intro i
    rw [(hb i).2.2.2.2.1,hq,hg,selects,fixed]
    unfold degrees
    unfold τ
    split
    · rfl
    · exact Prod.ext (by dsimp only; omega) (Prod.ext rfl (by dsimp only; omega))
  · simp only [Preparation.prepared_eq]
    let M := Thermal.baths a.op (fun i => (v i).op) ω t n
    have hU (i : Fin m) :
        ‖columns m a (v i) (ω i) τ (w i) -
          initial (I := Fin D × Fin 2) (start L (K i)) * Execution.pulse (M i) τ‖ ≤ δ/2 := by
      have hh := hew i
      rw [HamiltonianEvolution,neg_mul] at hh
      exact hh
    have hM (i : Fin m) : (M i).IsHermitian :=
      Thermal.joint_hermitian (Thermal.share_hermitian ha m) _ _ _
    have ht := implementation (J := fun i => Label L (K i)) hM
      (fun i => IsIsometry.mul (unitary_iso (hW i)) (initial_isometry (start L (K i))))
      _ hp (fun i => Preparation.probability_range (u i)) n
      (δ := 2 * δ) (η := δ/2) (fun i => by linarith [hp' i]) hU
    refine ht.trans (le_of_eq ?_)
    unfold δ tolerance
    field_simp
    norm_num

end Qatlib.Papers.RepeatedLind23.MainResults.FiniteRI
