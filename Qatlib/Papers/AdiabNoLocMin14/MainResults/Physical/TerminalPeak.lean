/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.GapSchedule
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.PeakPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# What the literal peak condition requires at the terminal endpoint

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


omit [Fintype V] [DecidableEq V] in
/-- Any two weak peaks have equal values when the entire peak set is connected. -/
theorem equal_peaks (hs : IsSinglePeaked G ψ) (hx : IsLocalMax G ψ x)
    (hy : IsLocalMax G ψ y) : ψ x = ψ y :=
  peak_partition ψ (fun _ _ hi hj he => le_antisymm (hj _ he.symm) (hi _ he)) hs hx hy

omit [Fintype V] in
/-- A basis vector is single-peaked in the weak sense of (4) exactly when
its support vertex is adjacent to all other vertices. -/
theorem terminal_peak (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    IsSinglePeaked G (Pi.single x (1:ℝ)) ↔ ∀ i, i ≠ x → G.Adj x i := by
  have hp : IsLocalMax G (Pi.single x (1:ℝ)) x := by
    intro y hy
    simp [hy.ne.symm]
  constructor
  · intro hs i hi
    by_contra hn
    have ht : IsLocalMax G (Pi.single x (1:ℝ)) i := by
      intro j hj
      have hjx : j ≠ x := fun e => hn (e ▸ hj.symm)
      simp [hjx,hi]
    have he := equal_peaks hs hp ht
    simp [hi] at he
  · intro h i j
    have he (y : V) (hy : IsLocalMax G (Pi.single x (1:ℝ)) y) : y = x := by
      by_contra hn
      have hh := hy _ (h y hn).symm
      norm_num [hn] at hh
    have hij : i = j := Subtype.ext ((he _ i.property).trans (he _ j.property).symm)
    subst j
    exact ⟨.nil⟩

omit [Fintype V] in
/-- The designated endpoint therefore has all possible neighbors. -/
theorem universal_neighbors (h : IsSinglePeaked G (Pi.single x (1:ℝ))) :
    ∀ y, y ≠ x → G.Adj x y := (terminal_peak G x).mp h

/-- The degree at the minimum is exactly N − 1 under this endpoint hypothesis. -/
theorem universal_degree (h : IsSinglePeaked G (Pi.single x (1:ℝ))) :
    (G.degree x:ℝ) = (Fintype.card V:ℝ)-1 := by
  let _ : Nonempty V := ⟨x⟩
  have he : G.neighborFinset x = Finset.univ.erase x := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset,Finset.mem_erase,Finset.mem_univ,and_true]
    exact ⟨fun ha => ha.ne.symm,universal_neighbors h _⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree,he,
    Finset.card_erase_of_mem (Finset.mem_univ x),Finset.card_univ,
    Nat.cast_sub Fintype.card_pos,Nat.cast_one]

/-- The ground energy cannot be smaller than the least potential. -/
theorem floor_energy (he : IsEigenstate G W ψ E) (hp : ∀ i, 0 < ψ i)
    (hx : ∀ i, W x ≤ W i) : W x ≤ E := by
  let _ : Nonempty V := ⟨x⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ ψ Finset.univ_nonempty
  have hs : ∑ j ∈ G.neighborFinset i, ψ j ≤ (G.degree i:ℝ)*ψ i := by
    have h := Finset.sum_le_sum (s := G.neighborFinset i) fun j _ => hi j (Finset.mem_univ _)
    simpa only [Finset.sum_const,nsmul_eq_mul,SimpleGraph.card_neighborFinset_eq_degree] using h
  rw [← site_eq he] at hs
  exact (hx i).trans (by apply le_of_mul_le_mul_right _ (hp i); linarith only [hs])

/-- The minimum site's equation controls all the other amplitudes when it sees the whole graph. -/
theorem universal_height (he : IsEigenstate G W ψ E) (hp : ∀ i, 0 < ψ i)
    (hx : ∀ i, W x ≤ W i) (h : IsSinglePeaked G (Pi.single x (1:ℝ))) (hy : y ≠ x) :
    ψ y ≤ G.degree x*ψ x := by
  have hs : ψ y ≤ ∑ i ∈ G.neighborFinset x, ψ i :=
    Finset.single_le_sum (fun i _ => (hp i).le)
      (by rw [SimpleGraph.mem_neighborFinset]; exact universal_neighbors h y hy)
  rw [← site_eq he] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (by linarith [floor_energy he hp hx]) (hp x).le)

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
