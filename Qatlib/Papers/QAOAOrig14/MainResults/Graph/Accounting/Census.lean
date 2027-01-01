/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Accounting.Weighted

@[expose] public section

/-!
# Forming the multiplicities from the edge labels

The one-pass count and the subsequent angle-dependent arithmetic have
different size dependence. This accounting charges one histogram update
per classified edge and keeps the classification work separate.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace Graph.Accounting

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

open Definitions

variable {p n q : ℕ}

open scoped Classical

/-- A histogram indexed by the fixed universe of local edge types, together
with its nonempty bins and the number of processed entries. -/
def histogram {K : Type} [DecidableEq K] : (m : ℕ) → (Fin m → K) → (Finset K × (K → ℕ)) × ℕ
  | 0,_ => ((∅,fun _ => 0),0)
  | m+1,f =>
    let r := histogram m (fun i => f i.succ)
    ((insert (f 0) r.1.1, fun a => (if f 0 = a then 1 else 0) + r.1.2 a),r.2+1)

/-- The support and each count agree with direct enumeration. -/
theorem histogram_spec {K : Type} [DecidableEq K] (m : ℕ) (f : Fin m → K) :
    histogram m f =
      ((Finset.univ.image f,fun a => ∑ i, if f i = a then 1 else 0),m) := by
  induction m with
  | zero => simp [histogram]
  | succ m ih =>
    have h : Finset.univ.image f =
        insert (f 0) (Finset.univ.image fun i : Fin m => f i.succ) := by
      ext a
      simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,
        Fin.exists_fin_succ,eq_comm]
    rw [histogram,ih,h]
    simp only [Fin.sum_univ_succ]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [Fintype G.edgeSet] {D : ℕ} (hd : ∀ i, G.degree i ≤ D+1)

/-- Read one marked type per input edge and accumulate its multiplicity. -/
def count (p : ℕ) :=
  histogram (Fintype.card (↥G.edgeFinset))
    (label hd p ∘ (Fintype.equivFin (↥G.edgeFinset)).symm)

/-- The single pass produces precisely the table used in Equation (25). -/
theorem count_spec (p : ℕ) :
    count hd p = ((occurring hd p,occurrences hd p),G.edgeFinset.card) := by
  let e := (Fintype.equivFin (↥G.edgeFinset)).symm
  have he : Finset.univ.image (label hd p ∘ e) = occurring hd p := by
    ext g
    simp only [occurring,Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
    exact (e.surjective.exists (p := fun i => label hd p i = g)).symm
  have hf : (fun g => ∑ i, if (label hd p ∘ e) i = g then 1 else 0) =
      occurrences hd p := by
    funext g
    change (∑ i, (if label hd p (e i) = g then 1 else 0 : ℕ)) = _
    rw [Equiv.sum_comp e (fun i => if label hd p i = g then 1 else 0)]
    simp [occurrences,Finset.sum_boole]
  rw [count,histogram_spec]
  exact Prod.ext (Prod.ext he hf) (Fintype.card_coe _)

/-- The preprocessed table and a new angle query recover the actual mean.
Only the histogram update count grows with the number of classified edges. -/
theorem counted_query (β γ : Fin p → ℝ) :
    let w := count hd p
    let out := weighted β γ w.1.1 w.1.2
    w.2 = G.edgeFinset.card ∧ out.1.re = (instanceOf G).mean β γ ∧
      out.2 ≤ tableCost (2 * widthSum D p) p := by
  rw [count_spec]
  exact ⟨rfl,evaluate β γ hd⟩

end Graph.Accounting

end Qatlib.Papers.QAOAOrig14.MainResults
