/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.Packed
public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.Networks

@[expose] public section

/-!
# Computing factors from the physical input data

For the local moments of arXiv:1901.07653v3, Eqs. (3), (5) and
(36), the inputs are single-qubit vectors, small filter matrices and
one product observable. The two complex entries of each filter are
read only at bit strings on its own support.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Finset Matrix LocalSupport LocalFilter
open scoped ComplexConjugate

variable {N L : ℕ} {S : Fin L → Finset (Fin N)}

open Resource.DenseElimination

/-- A local matrix for each occurrence of a filter. -/
abbrev Filters (S : Fin L → Finset (Fin N)) :=
  ∀ j, Matrix (S j → Bool) (S j → Bool) ℂ

/-- The computational column of a product input. -/
def productInput (u : Fin N → Bool → ℂ) : Bits N → ℂ :=
  fun x => ∏ i, u i (x i)

/-- Matrix of a tensor-product observable in the original wire order. -/
def observable (O : Fin N → Matrix Bool Bool ℂ) : Matrix (Bits N) (Bits N) ℂ :=
  Matrix.of fun x y => ∏ i, O i (x i) (y i)

/-- Multiply the input amplitudes, conjugating the bra, and include
the final local matrix element. This costs one conjugation and two
complex multiplications, thirteen real operations. -/
def siteWeight (u : Fin N → Bool → ℂ) (O : Fin N → Matrix Bool Bool ℂ)
    (i : Fin N) (x : Labels S i) : Run ℂ :=
  ⟨conj (u i x.1.1) * u i x.2.1 *
    O i (atTime x.1 (Fin.last L)) (atTime x.2 (Fin.last L)), 13⟩

/-- One filter entry between successive compressed records. -/
def entry (F : Filters S) (j : Fin L) (x : Assignment (Code S)) : ℂ :=
  F j (fun i => atTime (x i) j.succ) (fun i => atTime (x i) j.castSucc)

/-- Multiply one conjugated entry by the ket entry, at a cost of
one conjugation and one complex multiplication. -/
def gateWeight (F : Filters S) (j : Fin L) (x : Assignment (Labels S)) : Run ℂ :=
  ⟨conj (entry F j (fun i => (x i).1)) * entry F j (fun i => (x i).2), 7⟩

/-- Locality holds on arbitrary assignments, including those that
do not occur in an actual nonzero path. -/
theorem gate_local (F : Filters S) (j : Fin L) (x y : Assignment (Labels S))
    (h : ∀ i ∈ S j, x i = y i) : (gateWeight F j x).value = (gateWeight F j y).value := by
  simp only [gateWeight, entry]
  have he (i : S j) : x i = y i := h i i.property
  simp only [he]

variable (h : ∀ j, (S j).Nonempty) (u : Fin N → Bool → ℂ)
    (O : Fin N → Matrix Bool Bool ℂ) (F : Filters S)

/-- The executable arithmetic recurrence. No full state or moment
table is present in its inputs. -/
def evaluate : Run ℂ :=
  network h (siteWeight u O) (gateWeight F) (zeroLabels S)

/-- Counted real arithmetic for a doubled path sum. -/
def evaluationWork (N w r : ℕ) : ℕ := work N (4^(r+1)) w (13 + r * (7+6))

/-- Exact specification and operation count for the network computed
on the compressed alphabet. -/
theorem evaluate_spec {w r : ℕ} (hw : Width S w) (hr : Load S r) :
    (evaluate h u O F).value = ∑ x : Assignment (Labels S),
      (∏ i, (siteWeight u O i (x i)).value) * ∏ j, (gateWeight F j x).value ∧
    (evaluate h u O F).work ≤ evaluationWork N w r :=
  network_spec h _ _ (zeroLabels S) (Nat.one_le_pow _ _ (by decide)) (labels_le hr) hw hr
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (gate_local F)

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
