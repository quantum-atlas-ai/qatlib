/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterWindow.Incidence

@[expose] public section

/-!
# Geometry of the retained neighborhood for an arbitrary order of updates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterWindow

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion (Away)
open Qatlib.Papers.QImagTime19.MainResults.FilterSupport (Op mean overlap)
open Qatlib.Papers.QImagTime19.MainResults.FilterWord (supports updates path keep)
open Qatlib.Papers.QImagTime19.MainResults.CutContraction (Load schedule touches)
open Qatlib.Papers.QImagTime19.MainResults.LayerGeometry (Diameter)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)

variable {N d m n k r w L v : ℕ} {S T : Finset (Fin N)}
  {p : Fin N ↪ (Fin d → ℤ)} {s : Fin L → Finset (Fin N)}
  {A : Op N} {ψ : State (Bits N)} {τ β : ℝ}

/-- All sites within v times the interaction diameter of the test. -/
def block (p : Fin N ↪ (Fin d → ℤ)) (S : Finset (Fin N)) (v w : ℕ) :=
  neighborhood p S ((v*w:ℕ):ℝ)

/-- Discard precisely those updates whose support is not fully contained. -/
def dropped (s : Fin L → Finset (Fin N)) (T : Finset (Fin N)) :=
  (updates L).filter fun i => ¬supports ∅ s i ⊆ T

theorem kept (i : Fin L) :
    some i ∈ updates L \ dropped s T ↔ s i ⊆ T := by
  rw [mem_sdiff,dropped,mem_filter,supports]
  simp [FilterWord.mem_update]

theorem block_mono {l : ℕ} (h : v ≤ l) : block p S v w ⊆ block p S l w := by
  intro x hx
  obtain ⟨i,hi,he⟩ := mem_neighborhood.mp hx
  exact mem_neighborhood.mpr ⟨i,hi,he.trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ h))⟩

theorem growth {U : Finset (Fin N)} (hu : U ⊆ block p S v w)
    (hd : Diameter p T w) (ht : ¬Disjoint U T) : T ⊆ block p S (v+1) w := by
  obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp ht
  obtain ⟨j,hj,hij⟩ := mem_neighborhood.mp (hu hi)
  intro x hx
  refine mem_neighborhood.mpr ⟨j,hj,Nat.cast_le.mpr ?_⟩
  have hh := Nat.cast_le.mp hij
  exact (LayerGeometry.triangle _ (p i) _).trans
    ((Nat.add_le_add (hd x hx i hi') hh).trans_eq (by rw [Nat.succ_mul,add_comm]))

private theorem protected_block (hd : ∀ i, Diameter p (s i) w) {v c l : ℕ}
    {P : Finset (Option (Fin L))} (hc : c+v ≤ l)
    (hp : ∀ i ∈ P, supports S s i ⊆ block p S c w) :
    Away (overlap (supports S s) (updates L)) (dropped s (block p S l w)) v P := by
  induction v generalizing P c with
  | zero => trivial
  | succ v ih =>
    intro i hi
    obtain ⟨j,hj,he⟩ := FilterDeletion.mem_neighbors.mp hi
    obtain ⟨ht,hn⟩ := mem_filter.mp he
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    have hh : s i ⊆ block p S (c+1) w := growth (hp j hj) (hd i) hn
    refine ⟨?_,ih (c:=c+1) (by omega) ?_⟩
    · exact (mem_sdiff.mp ((kept i).mpr (hh.trans (block_mono (by omega : c+1 ≤ l))))).2
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact hh
    · exact (hp _ h).trans (block_mono (Nat.le_succ _))

/-- No chain of at most v overlapping filters can reach a dropped
filter. This statement also covers disconnected observables. -/
theorem protected_region (hd : ∀ i, Diameter p (s i) w) (S : Finset (Fin N)) (v : ℕ) :
    Away (overlap (supports S s) (updates L)) (dropped s (block p S v w)) v {none} := by
  refine protected_block hd (c:=0) (by omega) ?_
  intro i hi
  rw [mem_singleton] at hi
  subst i
  exact subset_neighborhood p S (Nat.cast_nonneg _)

theorem volume (p : Fin N ↪ (Fin d → ℤ)) (S : Finset (Fin N)) (v w : ℕ) :
    (block p S v w).card ≤ S.card * (2*(v*w)+1)^d := by
  simpa only [block,Nat.floor_natCast] using neighborhood_card p S ((v*w:ℕ):ℝ)

end Qatlib.Papers.QImagTime19.MainResults.FilterWindow
