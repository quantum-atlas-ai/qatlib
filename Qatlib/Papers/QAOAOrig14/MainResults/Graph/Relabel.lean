/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Locality
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Exchange

@[expose] public section

/-!
# Computing a clipped edge score on its own register

Relabel an arbitrary set of active wires by a consecutive interval.
The path integral over every omitted qubit is one. The smaller
expression is itself a matrix expectation with exactly k qubits.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V : Type} [DecidableEq V] {p : ℕ} {u v : V}

namespace Graph

open Qatlib.Papers.QAOADepthCut22.MainResults
open Definitions
variable {k : ℕ} {S : Finset V} (a : Fin k ≃ S)


/-- Embed a consecutive local register into the ambient one. -/
def site (i : Fin k) : V := (a i).val

omit [DecidableEq V] in
/-- The numbering assigns a different wire to each local coordinate. -/
theorem site_injective : Function.Injective (site a) :=
  fun _ _ he => a.injective (Subtype.ext he)

/-- Image of the local edge set in the ambient graph. -/
def place (E : Finset (Sym2 (Fin k))) := E.image (Sym2.map (site a))

omit [DecidableEq V] in
/-- Pulling a single edge back to a smaller register preserves its cut. -/
theorem score_rename (e : Sym2 (Fin k)) (x : V → Bool) :
    score (Sym2.map (site a) e) x = score e (x ∘ site a) := by
  induction e using Sym2.inductionOn with
  | _ i j => rfl

/-- Pull the whole objective back with no multiplicity factor. -/
theorem cut_rename (E : Finset (Sym2 (Fin k))) (x : V → Bool) :
    cut (place a E) x = cut E (x ∘ site a) := by
  change (∑ e ∈ E.image (Sym2.map (site a)), score e x) = ∑ e ∈ E, score e (x ∘ site a)
  rw [Finset.sum_image (Sym2.map.injective (site_injective a)).injOn]
  exact Finset.sum_congr rfl fun e _ => score_rename a e x

variable (β γ : Fin p → ℝ)

/-- The physical readout of one edge for any indexed cost graph. -/
def value [Fintype V] (E : Finset (Sym2 V)) (e : Sym2 V) : ℂ :=
  expectation β γ (cut E) (fun x => (score e x : ℂ))

private theorem restrict_path (E : Finset (Sym2 (Fin k))) (e : Sym2 (Fin k))
    (z : V → Bits p) (b : Hyper.Paths p k) :
    pathPhase γ (cut (place a E)) (Hyper.put a z b) *
      (score (Sym2.map (site a) e) (slice (Hyper.put a z b) (Message.middle p)) : ℂ) =
      pathPhase γ (cut E) b * (score e (slice b (Message.middle p)) : ℂ) := by
  have he (i : Message.Pos p) : slice (Hyper.put a z b) i ∘ site a = slice b i := by
    funext j
    simp only [Function.comp_apply,site,slice,Hyper.put_at]
  simp only [pathPhase,pathAngle,cut_rename,score_rename,he]

/-- An actual k-qubit computation gives the same marked readout as
a larger graph with identity spectator factors. -/
theorem value_place [Fintype V] (E : Finset (Sym2 (Fin k))) (e : Sym2 (Fin k)) :
    value β γ (place a E) (Sym2.map (site a) e) = value β γ E e := by
  rw [value,value,path_sum,path_sum]
  let F := fun z : V → Bits p => pathPhase γ (cut (place a E)) z *
    (score (Sym2.map (site a) e) (slice z (Message.middle p)) : ℂ)
  change Hyper.integral β F = _
  rw [← Hyper.resample a β F]
  simp only [F,restrict_path]
  exact Hyper.integral_const _ _

end Graph

end Qatlib.Papers.QAOAOrig14.MainResults
