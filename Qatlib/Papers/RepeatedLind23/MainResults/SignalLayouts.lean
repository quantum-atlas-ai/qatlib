/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalDeferred
public import Qatlib.Papers.RepeatedLind23.MainResults.SignalTheorem

@[expose] public section

/-!
# Signal simulation with either bath layout

At the precision of Theorem 3 the same word family witnesses the full
register implementation in Fig. 1 and the local refresh in Fig. 2.
The fresh-register dimension includes the actual label, three control
bits and the bath qubit. The preparation copy is traced out in preparing
the initial mixed bath, before the unitary part of the simulation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability

variable {D m L : ℕ} {K : Fin m → ℕ}

/-- Equality for a complete signal register over a concrete label family. -/
scoped instance localRegisterEq (l k : ℕ) : DecidableEq (Register (Label l k)) :=
  inferInstanceAs (DecidableEq (Bool × Bool × Bool × Label l k × Fin 2))

/-- The basis dimension of a single active register, independent of the pass count. -/
theorem active_size (L k : ℕ) : Fintype.card (Register (Label L k)) = 16 * (L + 4*k + 1) := by
  simp only [Register,Host,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,label_count]
  ring

/-- The exact dimension of all jointly retained registers, allowing unequal label sets. -/
theorem bank_size (L : ℕ) (K : Fin m → ℕ) (n : ℕ) :
    Fintype.card (VariableBath.Bank
      (VariableBath.locations (fun i => Register (Label L (K i))) n)) =
        (∏ i, 16 * (L + 4 * K i + 1)) ^ n := by
  rw [VariableBath.register_count (A := fun i => Register (Label L (K i))) n]
  simp only [active_size]

/-- Both layouts use the same local programs, bath inputs and number of passes.
The last two bounds refer to the unconditioned outputs in their respective layouts. -/
def Layouts (G : GKSL D) (a : Terms D L) (v : ∀ i, Terms D (K i)) (ω : Fin m → ℝ)
    (n : ℕ) (t ε : ℝ) (w : ∀ i, Word D L (K i)) (u : Fin m → List ℕ) : Prop :=
  let U := fun i => program m a (v i) (ω i) (t/n) (w i)
  let B := fun i => Preparation.prepared (u i)
  let W := deferred (L := fun i => Label L (K i)) U n
  let Y := inputs (L := fun i => Label L (K i)) (fun i => start L (K i)) B n
  let f := output (J := fun i => Label L (K i))
    (fun i => columns m a (v i) (ω i) (t/n) (w i)) B n
  let g := fun X : Operator D => (W * (X ⊗ₖ Y) * Wᴴ).traceRight
  W ∈ Matrix.unitaryGroup _ ℂ ∧ Y.PosSemidef ∧ Y.trace = 1 ∧ g = f ∧
    inducedOneNorm (fun X => lindbladSemigroup G t X - f X) ≤ ε ∧
    inducedOneNorm (fun X => lindbladSemigroup G t X - g X) ≤ ε

/-- Any certified local signal programs retain their full induced trace error
guarantee if all auxiliary registers are held until the end. -/
theorem layouts_of_output (G : GKSL D) (a : Terms D L) (v : ∀ i, Terms D (K i))
    (ω : Fin m → ℝ) (n : ℕ) (t ε : ℝ) (w : ∀ i, Word D L (K i)) (u : Fin m → List ℕ)
    (hw : ∀ i, program m a (v i) (ω i) (t/n) (w i) ∈ Matrix.unitaryGroup _ ℂ)
    (he : inducedOneNorm (fun X => lindbladSemigroup G t X -
      output (J := fun i => Label L (K i)) (fun i => columns m a (v i) (ω i) (t/n) (w i))
        (fun i => Preparation.prepared (u i)) n X) ≤ ε) :
    Layouts G a v ω n t ε w u := by
  obtain ⟨hW,hY,htr,hf⟩ := defer_all (L := fun i => Label L (K i))
    (fun i => program m a (v i) (ω i) (t/n) (w i)) hw (fun i => start L (K i))
    (fun i => Preparation.prepared (u i)) (fun i => Preparation.prepared_density (u i)) n
  refine ⟨hW,hY,htr,funext hf,he,?_⟩
  simp_rw [hf]
  exact he

/-- From arbitrary Hermitian system lists and diagonal baths, the two layouts
satisfy the same precision and the same controlled query and matrix-gate bound. -/
theorem both_layouts (hm : 0 < m) (a : Terms D L) (ha : a.op.IsHermitian)
    (v : ∀ i, Terms D (K i)) (p ω : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    ∃ G : GKSL D, G.ham = a.op ∧ Thermal.Matches G (fun i => (v i).op) p ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        let n := count hm G (fun i => (v i).op) ω t ε
        let δ := tolerance m n ε
        0 < n ∧ ∃ (w : ∀ i, Word D L (K i)) (u : Fin m → List ℕ),
          (∀ i, WellFormedAdjointCircuit (w i)) ∧
          (∀ i, program m a (v i) (ω i) (t/n) (w i) ∈ Matrix.unitaryGroup _ ℂ) ∧
          (charge n (fun i => adjointQueryCount (w i) + adjointGateCount (w i)) : ℝ) ≤
            53000 * printed hm a v ω n t ε ∧
          (∀ i j, j ∈ u i → 1 ≤ j ∧ j ≤ Preparation.precision δ) ∧
          charge n (fun i => (u i).length + 1) ≤ m*n*(Preparation.precision δ + 1) ∧
          Layouts G a v ω n t ε w u := by
  obtain ⟨G,hG,h,r,hr,hc⟩ := from_lists hm a ha v p ω hp ht
  refine ⟨G,hG,h,r,hr,?_⟩
  intro ε he hs n δ
  obtain ⟨hn,w,u,hw,hW,hq,hb,hl,ha'⟩ := hc ε he hs
  exact ⟨hn,w,u,hw,hW,hq,hb,hl,layouts_of_output G a v ω n t ε w u hW ha'⟩

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
