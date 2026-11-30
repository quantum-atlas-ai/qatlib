/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq

/-!
# Regions from a finite walk through decomposition bags

The regions partition visit indices into blocks, retaining repeated visits.
A block includes its initial bag and grows by at most one vertex per transition.
Width zero uses a one-visit stride. A walk visiting edge-containing bags induces
an edge cover with an exact ceiling count, including the final endpoint.
The existence of an Euler traversal of a given decomposition tree is separate.
-/

@[expose] public section

namespace Qatlib.Foundations.GraphDecomp

variable {V I : Type*} [DecidableEq V]

/-- The union of the initial bag and the next `n` bags. -/
def bagWindow (bags : ℕ → Finset V) (start : ℕ) : ℕ → Finset V
  | 0 => bags start
  | n + 1 => bagWindow bags start n ∪ bags (start + n + 1)

/-- All visited bags in a window are contained in its union. -/
theorem bag_subset_bagWindow (bags : ℕ → Finset V) (start : ℕ) {i n : ℕ} (hi : i ≤ n) :
    bags (start + i) ⊆ bagWindow bags start n := by
  induction n with
  | zero =>
    have h : i = 0 := by omega
    subst i
    simp [bagWindow]
  | succ n ih =>
    intro v hv
    apply Finset.mem_union.mpr
    rcases eq_or_lt_of_le hi with h | h
    · exact Or.inr (by simpa [h, Nat.add_assoc] using hv)
    · exact Or.inl (ih (Nat.le_of_lt_succ h) hv)

/-- If each transition contributes at most one new vertex, a window containing
`n` transitions grows by at most `n` vertices. -/
theorem bagWindow_card_le (bags : ℕ → Finset V) (start n width : ℕ)
    (hfirst : (bags start).card ≤ width + 1)
    (hstep : ∀ i < n, (bags (start + i + 1) \ bags (start + i)).card ≤ 1) :
    (bagWindow bags start n).card ≤ width + n + 1 := by
  induction n with
  | zero => simpa [bagWindow] using hfirst
  | succ n ih =>
    let W := bagWindow bags start n
    let B := bags (start + n + 1)
    have hW : W.card ≤ width + n + 1 := ih fun i hi => hstep i (Nat.lt_succ_of_lt hi)
    have hprev : bags (start + n) ⊆ W := bag_subset_bagWindow bags start le_rfl
    have hdiff : (B \ W).card ≤ 1 :=
      (Finset.card_le_card (Finset.sdiff_subset_sdiff_right B hprev)).trans
        (hstep n (Nat.lt_succ_self n))
    have hEq : W ∪ B = W ∪ (B \ W) := by
      apply Finset.ext
      intro v
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    change (W ∪ B).card ≤ width + (n + 1) + 1
    rw [hEq]
    have hUnion := Finset.card_union_le W (B \ W)
    omega

/-- The number of blocks covering visits numbered zero through `last`. -/
def bagRegionCount (width last : ℕ) : ℕ :=
  last / max 1 width + 1

/-- The region count is the ceiling of the visit count divided by the stride. -/
theorem bagRegionCount_eq_ceilDiv (width last : ℕ) :
    bagRegionCount width last = (last + 1) ⌈/⌉ max 1 width := by
  unfold bagRegionCount
  rw [Nat.ceilDiv_eq_add_pred_div,
    show last + 1 + max 1 width - 1 = last + max 1 width by omega,
    Nat.add_div_of_dvd_left (dvd_refl _), Nat.div_self (by omega)]

/-- A region of up to `max 1 width` visits, truncated at the last endpoint. -/
def bagRegion (bags : ℕ → Finset V) (width last : ℕ)
    (region : Fin (bagRegionCount width last)) : Finset V :=
  let stride := max 1 width
  let start := region.val * stride
  bagWindow bags start (min (stride - 1) (last - start))

/-- Every visit belongs to the region determined by its quotient and remainder. -/
theorem exists_bagRegion_containing (bags : ℕ → Finset V) (width last : ℕ)
    {j : ℕ} (hj : j ≤ last) :
    ∃ region : Fin (bagRegionCount width last), bags j ⊆ bagRegion bags width last region := by
  let d := max 1 width
  let r := j / d
  have hd : 0 < d := by dsimp [d]; omega
  have hr : r < bagRegionCount width last := Nat.lt_succ_of_le (Nat.div_le_div_right hj)
  have hmod : r * d + j % d = j := by
    simpa [r, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div j d
  have hoff : j % d ≤ min (d - 1) (last - r * d) := by
    have hsmall := Nat.mod_lt j hd
    omega
  refine ⟨⟨r, hr⟩, ?_⟩
  change bags j ⊆ bagWindow bags (r * d) (min (d - 1) (last - r * d))
  simpa only [hmod] using bag_subset_bagWindow bags (r * d) hoff

/-- Every block uses at most `2 * width + 1` vertices under local bag bounds. -/
theorem bagRegion_card_le (bags : ℕ → Finset V) (width last : ℕ)
    (hsize : ∀ i ≤ last, (bags i).card ≤ width + 1)
    (hstep : ∀ i < last, (bags (i + 1) \ bags i).card ≤ 1)
    (region : Fin (bagRegionCount width last)) :
    (bagRegion bags width last region).card ≤ 2 * width + 1 := by
  let d := max 1 width
  let a := region.val * d
  let n := min (d - 1) (last - a)
  have hr : region.val ≤ last / d := Nat.le_of_lt_succ region.isLt
  have ha : a ≤ last :=
    (Nat.mul_le_mul_right d hr).trans (Nat.div_mul_le_self last d)
  have hlocal : ∀ i < n, (bags (a + i + 1) \ bags (a + i)).card ≤ 1 := by
    intro i hi
    exact hstep (a + i) (by dsimp [n] at hi; omega)
  have hw := bagWindow_card_le bags a n width (hsize a ha) hlocal
  change (bagWindow bags a n).card ≤ 2 * width + 1
  have hn : n ≤ width := by dsimp [n, d]; omega
  exact hw.trans (by omega)

/-- Partition the visits of an actual walk into bag regions. -/
def walkBagRegion {T : SimpleGraph I} {a b : I} (bags : I → Finset V) (w : T.Walk a b)
    (width : ℕ) (r : Fin (bagRegionCount width w.length)) : Finset V :=
  bagRegion (fun j => bags (w.getVert j)) width w.length r

/-- A smooth bag walk gives a region-size bound from the one-vertex replacement rule. -/
theorem walkBagRegion_card_le {T : SimpleGraph I} {a b : I} (bags : I → Finset V)
    (w : T.Walk a b) (width : ℕ)
    (hsize : ∀ i, (bags i).card ≤ width + 1)
    (hstep : ∀ ⦃i j⦄, T.Adj i j → (bags j \ bags i).card ≤ 1)
    (r : Fin (bagRegionCount width w.length)) :
    (walkBagRegion bags w width r).card ≤ 2 * width + 1 :=
  bagRegion_card_le _ width w.length (fun i _ => hsize (w.getVert i))
    (fun _ hi => hstep (w.adj_getVert_succ hi)) r

/-- A walk visiting all edge-containing bags covers every edge by one region. -/
theorem exists_walkBagRegion_cover_edge {T : SimpleGraph I} {a b : I}
    (bags : I → Finset V) (w : T.Walk a b) (width : ℕ) {G : SimpleGraph V}
    (hcovered : ∀ ⦃u v⦄, G.Adj u v → ∃ i, u ∈ bags i ∧ v ∈ bags i)
    (hvisit : ∀ i, ∃ j ≤ w.length, w.getVert j = i) {u v : V} (hedge : G.Adj u v) :
    ∃ r : Fin (bagRegionCount width w.length),
      u ∈ walkBagRegion bags w width r ∧ v ∈ walkBagRegion bags w width r := by
  obtain ⟨i, hu, hv⟩ := hcovered hedge
  obtain ⟨j, hj, hidx⟩ := hvisit i
  obtain ⟨r, hr⟩ := exists_bagRegion_containing (fun k => bags (w.getVert k)) width w.length hj
  rw [hidx] at hr
  exact ⟨r, hr hu, hr hv⟩

end Qatlib.Foundations.GraphDecomp
