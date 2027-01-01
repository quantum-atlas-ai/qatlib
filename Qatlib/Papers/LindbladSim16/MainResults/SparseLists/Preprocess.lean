/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseLists.Table

@[expose] public section

/-!
# A full readout strategy for the stated sparse inputs

All raw queries occur before the data-dependent compilation. The
existence of the compilation function charges no elementary gate
budget and imposes no efficiency assumption on classical processing.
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

/-- Exact coverage of the Hamiltonian and all jump tables. -/
def Describes (R : Option (Fin m) → Entries D d) (S : Spec D m) : Prop :=
  Reports (R none) S.ham ∧ ∀ j, Reports (R (some j)) (S.jump j)

theorem available {S : Spec D m} (hs : Promised d S) :
    ∃ R : Option (Fin m) → Entries D d, Describes R S := by
  obtain ⟨H,hh⟩ := layout hs.1
  choose J hj using fun i => layout (hs.2 i)
  exact ⟨fun j => j.elim H J,hh,hj⟩

theorem Describes.unique {R : Option (Fin m) → Entries D d} {S S' : Spec D m}
    (h : Describes R S) (h' : Describes R S') : S = S' := by
  have hh := h.1.unique h'.1
  have hj := funext fun i => (h.2 i).unique (h'.2 i)
  cases S
  cases S'
  simp only at hh hj
  cases hh
  cases hj
  rfl

/-- Scalar and structural requirements independent of simulation time. -/
def Valid (d : ℕ) (S : Spec D m) (L : Lists D m (2*d^2)) : Prop :=
  L.spec = S ∧ L.scale ≤ d^4 * S.size ∧
    Encodes S.ham (‖S.ham‖/2) L.energy ∧
    ∀ i, Encodes (S.jump i) (‖S.jump i‖/2) (L.jumps i)

/-- Every successful transcript determines a common compiled program
for all instances consistent with that transcript. -/
theorem preprocess (D m : ℕ) (hd : 0 < d) :
    ∃ compile : Transcript D m d → Option (Lists D m (2*d^2)),
      ∀ (R : Option (Fin m) → Entries D d) (S : Spec D m),
        Describes R S → Promised d S →
        ∃ L, compile (record R) = some L ∧ Valid d S L ∧
          ∀ {T ε : ℝ} (ht : 0 ≤ T), 0 < ε → Runs S L ht ε := by
  classical
  let Possible (Y : Transcript D m d) (L : Lists D m (2*d^2)) :=
    ∃ X : Spec D m, Describes (retrieve Y) X ∧ Valid d X L
  let compile (Y : Transcript D m d) :=
    if h : ∃ L, Possible Y L then some h.choose else none
  refine ⟨compile,?_⟩
  intro R S hr hs
  have hp : ∃ L, Possible (record R) L := by
    obtain ⟨L,hl⟩ := from_operator_norms hs hd
    exact ⟨L,S,by rw [retrieve_record]; exact hr,hl⟩
  obtain ⟨X,hx,hl⟩ := hp.choose_spec
  rw [retrieve_record] at hx
  have hv : Valid d S hp.choose := (hx.unique hr) ▸ hl
  refine ⟨hp.choose,by simp [compile,hp],hv,?_⟩
  intro T ε ht he
  rw [←hv.1]
  exact Qatlib.Papers.LindbladSim16.MainResults.Truncation.physical _ ht he

end Qatlib.Papers.LindbladSim16.MainResults.SparseLists
