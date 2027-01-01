/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalError

@[expose] public section

/-!
# Physical simulation from finite unitary lists

The two words charged at each location are the signal-processing word
and the dyadic bath preparation. The same pair is used to measure the
induced trace error after the full number of passes.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability

variable {D m L : ℕ} {K : Fin m → ℕ}

/-- Short instance path for the three auxiliary bits above the label. -/
scoped instance labelEq (l k : ℕ) : DecidableEq (Label l k) :=
  inferInstanceAs (DecidableEq (Fin l ⊕ Unit ⊕ (Fin k × Bool × Bool)))

/-- A word for a bath with an arbitrary number of terms. -/
abbrev Word (D L K : ℕ) := List (AdjointStep (Host (Label L K × (Fin D × Fin 2))))

/-- The matrix obtained by substituting the actual SELECT for every query. -/
def program {k : ℕ} (m : ℕ) (a : Terms D L) (v : Terms D k)
    (ω τ : ℝ) (w : Word D L k) :=
  evaluate (query (weight m a v ω τ) (branch a v)) w

/-- Column matrix used by the unconditional output channel. -/
def columns {k : ℕ} (m : ℕ) (a : Terms D L) (v : Terms D k)
    (ω τ : ℝ) (w : Word D L k) : Columns (Label L k) D :=
  program m a v ω τ w * initial (I := Fin D × Fin 2) (start L k)

theorem implement {G : GKSL D} (hm : 0 < m) (a : Terms D L) (ha : a.op = G.ham)
    (v : ∀ i, Terms D (K i)) (p ω : Fin m → ℝ)
    (h : Thermal.Matches G (fun i => (v i).op) p) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    let n := count hm G (fun i => (v i).op) ω t ε
    let τ := t / n
    let δ := tolerance m n ε
    let α := fun i => coefficientMass (weight m a (v i) (ω i) τ)
    0 < n ∧ ∃ (w : ∀ i, Word D L (K i)) (u : Fin m → List ℕ),
      (∀ i, WellFormedAdjointCircuit (w i)) ∧
      (∀ i, program m a (v i) (ω i) τ (w i) ∈ Matrix.unitaryGroup _ ℂ) ∧
      (∀ i, adjointQueryCount (w i) = queries (α i) τ (δ/2)) ∧
      (∀ i, adjointGateCount (w i) = gates (α i) τ (δ/2)) ∧
      (∀ i, 2 * |p i - Preparation.probability (u i)| ≤ δ) ∧
      (∀ i j, j ∈ u i → 1 ≤ j ∧ j ≤ Preparation.precision δ) ∧
      charge n (fun i => (u i).length + 1) ≤ m*n*(Preparation.precision δ + 1) ∧
      inducedOneNorm (fun X => lindbladSemigroup G t X -
        output (J := fun i => Label L (K i))
          (fun i => columns m a (v i) (ω i) τ (w i)) (fun i => Preparation.prepared (u i)) n X)
        ≤ ε := by
  intro n τ δ α
  obtain ⟨hn,hc,_,_⟩ := Thermal.schedule hm h hp ω ht (half_pos he)
  have hn' : 0 < n := hn
  have hd : 0 < δ := tolerance_pos hm hn he
  have hH : a.op.IsHermitian := ha.symm ▸ G.hamHermitian
  choose w hw hq hg hW hew using fun i =>
    synthesize (start L (K i)) (weight m a (v i) (ω i) τ) (branch a (v i))
      (branch_unitary a (v i)) _
      (Thermal.joint_hermitian (Thermal.share_hermitian hH m) _ _ _)
      (hamiltonian m a (v i) (ω i) τ) τ (half_pos hd)
  choose u hl hb hp' _ using fun i => Preparation.synthesize (hp i).1 (hp i).2 hd
  refine ⟨hn,w,u,hw,hW,hq,hg,hp',hb,charge_le _ _ hl,?_⟩
  simp only [Preparation.prepared_eq]
  let M := Thermal.baths G.ham (fun i => (v i).op) ω t n
  have hU (i : Fin m) :
      ‖columns m a (v i) (ω i) τ (w i) -
        initial (I := Fin D × Fin 2) (start L (K i)) * pulse (M i) τ‖ ≤ δ/2 := by
    have hh := hew i
    rw [ha, HamiltonianEvolution, neg_mul] at hh
    exact hh
  have ht' := accumulate (J := fun i => Label L (K i)) G
    (baths_hermitian G (fun i => (v i).op) ω t n)
    (fun i => IsIsometry.mul (unitary_iso (hW i)) (initial_isometry (start L (K i))))
    _ hp (fun i => Preparation.probability_range (u i)) ht.le n
    (δ := 2 * δ) (η := δ/2) (fun i => by linarith [hp' i]) hU
  refine ht'.trans ((add_le_add_left hc _).trans ?_)
  unfold δ tolerance
  exact le_of_eq (by field_simp; ring)

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
