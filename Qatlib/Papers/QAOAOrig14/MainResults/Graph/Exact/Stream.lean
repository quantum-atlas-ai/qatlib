/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Classify

@[expose] public section

/-!
# The original histogram from any enumeration and orientation of the graph edges
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open Accounting
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [G.LocallyFinite] [Fintype G.edgeSet] {D m : ℕ}

variable (hd : ∀ i, G.degree i ≤ D+1)
variable (e : Fin m ≃ ↥G.edgeFinset) (u v : Fin m → V)
variable (he : ∀ i, s(u i,v i) = (e i).val)

include he in
omit [DecidableEq V] [Fintype V] [G.LocallyFinite] in
/-- Every input pair names an actual edge in the supplied enumeration. -/
theorem adjacent (i : Fin m) : G.Adj (u i) (v i) := by
  have h := (e i).property
  rw [← he i] at h
  simpa using h

/-- Read each classified edge once, updating the histogram and
the visit count from the same returned pair. -/
def scanEdges {K : Type} [DecidableEq K] :
    (n : ℕ) → (Fin n → K × ℕ) → (((Finset K × (K → ℕ)) × ℕ) × ℕ)
  | 0,_ => (((∅,fun _ => 0),0),0)
  | n+1,f =>
    let z := f 0
    let a := scanEdges n (fun i => f i.succ)
    (((insert z.1 a.1.1.1,fun b => (if z.1 = b then 1 else 0) + a.1.1.2 b),
       a.1.2+1),z.2+a.2)

/-- One edge stream recovers both the existing histogram and the
sum of the visit counts. -/
theorem scan_spec {K : Type} [DecidableEq K] (n : ℕ) (f : Fin n → K × ℕ) :
    scanEdges n f = (histogram n (fun i => (f i).1),∑ i, (f i).2) := by
  induction n with
  | zero => simp [scanEdges,histogram]
  | succ n ih => rw [scanEdges,histogram,ih,Fin.sum_univ_succ]

/-- One oriented list of all graph edges is the input, together
with the original adjacency lists. Each edge is classified by the
visited data and used for a single histogram update. -/
def stream (p : ℕ) :=
  let pairs := fun i => classify hd p (adjacent e u v he i)
  scanEdges m pairs

/-- A different orientation or enumeration changes neither the
histogram nor the update count. -/
theorem stream_data (p : ℕ) :
    (stream hd e u v he p).1 = count hd p := by
  have ht (i : Fin m) :
      (classify hd p (adjacent e u v he i)).1 = label hd p (e i) := by
    rw [classify_exact]
    exact congrArg (label hd p) (Subtype.ext (he i))
  have hs : Finset.univ.image (fun i => label hd p (e i)) = occurring hd p := by
    ext k
    simp only [occurring,Finset.mem_image,Finset.mem_univ,true_and]
    exact (e.surjective.exists (p := fun i => label hd p i = k)).symm
  have hf : (fun k => ∑ i, if label hd p (e i) = k then 1 else 0) = occurrences hd p := by
    funext k
    rw [Equiv.sum_comp e (fun i => if label hd p i = k then 1 else 0)]
    simp [occurrences,Finset.sum_boole]
  have hm : m = G.edgeFinset.card := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_congr e
  simp only [stream,scan_spec,ht,histogram_spec,count_spec,hs,hf]
  exact Prod.ext rfl hm

omit [Fintype V] in
/-- The total number of recursive visits is linear in the edge
count at fixed depth and degree. -/
theorem stream_visits (p : ℕ) :
    (stream hd e u v he p).2 ≤ m * (2 * widthSum D p) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    classify_count hd (p := p) (adjacent e u v he i)
  simpa only [stream,scan_spec,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using hs

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
