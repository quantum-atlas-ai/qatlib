/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.SupportSearch.Candidates
public import Qatlib.Papers.QImagTime19.MainResults.FilterWindow.Prefix

@[expose] public section

/-!
# Connected physical supports in an incidence-bounded Hamiltonian
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.SupportSearch

open Finset LocalSupport
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.SupportResponse (Attached)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.CutContraction (touches)

variable {N m k q r l : ℕ} {F : Fin m → Finset (Fin N)}
  {S T : Finset (Fin N)} {B : Finset (Fin m)}

/-- The adjacency list obtained by consulting the per-site incidence lists. -/
def touching (F : Fin m → Finset (Fin N)) (S : Finset (Fin N)) := S.biUnion (touches F)

def links (F : Fin m → Finset (Fin N)) (i : Fin m) := touching F (F i)

theorem edge {j : Fin m} (h : ¬ Disjoint S (F j)) : j ∈ touching F S := by
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
  exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hy⟩⟩

theorem degree (hr : Incidence F r) (hs : S.card ≤ q) :
    (touching F S).card ≤ q*r := by
  calc
    _ ≤ ∑ x ∈ S, (touches F x).card := card_biUnion_le
    _ ≤ ∑ _ ∈ S, r := sum_le_sum fun x _ => hr x
    _ = S.card*r := by simp
    _ ≤ q*r := Nat.mul_le_mul_right _ hs

/-- At most this many binary decisions per branch. -/
def depth (q k r l : ℕ) := q*r + (q+l)*(k*r)

/-- Supports to enumerate for an l-bit estimate on a q-site readout. -/
def clusters (F : Fin m → Finset (Fin N)) (S : Finset (Fin N)) (q k r l : ℕ) :=
  candidates (touching F S) (links F) (depth q k r l) (q+l)

theorem cluster_size (h : B ∈ clusters F S q k r l) : B.card ≤ q+l := size h

theorem cluster_count (F : Fin m → Finset (Fin N)) (S : Finset (Fin N)) (q k r l : ℕ) :
    (clusters F S q k r l).card ≤ 2^depth q k r l := number _ _ _ _

theorem cluster_cover (hr : Incidence F r) (hs : S.card ≤ q) (hf : ∀ i, (F i).card ≤ k)
    (ha : Attached (touching F S) (links F) B) (hb : B.card ≤ q+l) :
    B ∈ clusters F S q k r l :=
  covers (Nat.add_le_add_right (degree hr hs) _) (fun j => degree hr (hf j)) ha hb

end Qatlib.Papers.QImagTime19.MainResults.SupportSearch
