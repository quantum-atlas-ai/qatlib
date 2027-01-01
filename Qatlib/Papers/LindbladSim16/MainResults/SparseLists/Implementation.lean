/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseLists.Resolution
public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Network

@[expose] public section

/-!
# Simulators after constructing the full table of one-sparse gates

The listed calls include loading the branch amplitudes. They count
coherent multiplexors for a precomputed list. A query to an input
row or column supplies a different operation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseLists

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {D d m q : ℕ} {A : Operator D} {γ M : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {T ε : ℝ}

set_option synthInstance.maxSize 4096

/-- The circuit resource and accuracy contract after the sparse data
have been converted to a joint table of selectors and preparations. -/
def Runs (X : Spec D m) (L : Lists D m q) (ht : 0 ≤ T) (ε : ℝ) : Prop :=
  let k := segments L.scale T
  let a := allowance k ε
  let n := iterations a
  let h := Truncation.slots a
  let R := L.rows (interval T k n)
  let z := bypass m q
  Executes (Space m q n h) (network R z n h) (simulate L ht ε) k (3*k) ∧
  3*k*(layers R z n h).length = 3*k*h ∧
  Nonempty (Space m q n h ↪ Fin (2^(bits m q n h))) ∧
  finiteDiamondNorm ((simulate L ht ε).map - X.flow T ht) ≤ ENNReal.ofReal ε

/-- Fixed-width result for all nonnegative times and all positive
tolerances. No lower bounds on input norms are required. -/
theorem fixed_width {X : Spec D m} (hx : Promised d X) (hd : 0 < d)
    (ht : 0 ≤ T) (he : 0 < ε) :
    ∃ L : Lists D m (2*d^2), L.spec = X ∧ L.scale ≤ d^4 * X.size ∧
      (Encodes X.ham (‖X.ham‖/2) L.energy ∧
        ∀ i, Encodes (X.jump i) (‖X.jump i‖/2) (L.jumps i)) ∧
      Runs X L ht ε := by
  obtain ⟨L,hl,hb,hh,hj⟩ := from_operator_norms hx hd
  refine ⟨L,hl,hb,⟨hh,hj⟩,?_⟩
  rw [←hl]
  exact physical L ht he

/-- The Section 5 common resolution also gives a physical simulator.
The coefficient cost, the table width and the simulation error refer
to the same operator list. -/
theorem common_width {X : Spec D m} (hx : Promised d X) (hd : 0 < d)
    (hf : Floors X) (ht : 0 < T) (he : 0 < ε) :
    let g := resolution d T X.size ε
    let q := count d g X.size
    (q:ℝ) ≤ max (3*d^2*X.size) (3*T*d^5*X.size^2/ε) ∧
      ∃ L : Lists D m q, L.spec = X ∧ T*L.scale ≤ 9*T*d^4*X.size ∧
        (Encodes X.ham g L.energy ∧ ∀ i, Encodes (X.jump i) g (L.jumps i)) ∧
        Runs X L ht.le ε := by
  obtain ⟨hq,L,hl,hb,hh,hj⟩ := resolution_spec hx hd hf ht he
  refine ⟨hq,L,hl,hb,⟨hh,hj⟩,?_⟩
  exact Eq.mp (congrArg (fun Y => Runs Y L ht.le ε) hl) (physical L ht.le he)

end Qatlib.Papers.LindbladSim16.MainResults.SparseLists
