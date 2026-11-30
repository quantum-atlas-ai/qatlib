/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Johnson graph layer compression

The vertices are actual `k`-subsets of `n` points. The marked vertex consists of the first `k`
points in a disjoint-union presentation of the ground set. Swaps enumerate each neighbor once,
and the number of points outside the marked vertex is the graph distance. For `2 * k ≤ n`, the
normalized indicators of all layers form an isometric invariant embedding. The real symmetric
search operator on those layers gives an exact compression to any selected pair of eigenmodes.
See [Wong2016], Sections 2–3 ([source](https://arxiv.org/abs/1601.04212v2)).
-/

@[expose] public noncomputable section

namespace Qatlib.Foundations.WalkReduction.JohnsonBridge

open scoped BigOperators symmDiff

/-- The marked points and their complement partition the ground set. -/
abbrev JohnsonGround (n k : ℕ) := Fin k ⊕ Fin (n - k)

/-- When a `k`-subset fits in the ground set, the disjoint-union presentation has exactly `n` points. -/
theorem ground_card (n k : ℕ) (hk : k ≤ n) : Fintype.card (JohnsonGround n k) = n := by
  simp [JohnsonGround, Nat.add_sub_of_le hk]

/-- The first part of the ground set, used as the marked subset. -/
def johnsonMarked (n k : ℕ) : Finset (JohnsonGround n k) := Finset.univ.image Sum.inl

/-- The second part of the ground set. -/
def johnsonUnmarked (n k : ℕ) : Finset (JohnsonGround n k) := Finset.univ.image Sum.inr

/-- The marked subset has the prescribed size. -/
theorem johnson_marked_card (n k : ℕ) : (johnsonMarked n k).card = k := by
  simp [johnsonMarked, Finset.card_image_of_injective _ Sum.inl_injective]

private theorem johnson_unmarked_card (n k : ℕ) : (johnsonUnmarked n k).card = n - k := by
  simp [johnsonUnmarked, Finset.card_image_of_injective _ Sum.inr_injective]

private theorem johnson_unmarked_iff (n k : ℕ) (a : JohnsonGround n k) :
    a ∈ johnsonUnmarked n k ↔ a ∉ johnsonMarked n k := by
  cases a <;> simp [johnsonMarked, johnsonUnmarked]

private theorem johnson_unmarked_not_marked (n k : ℕ) (a : JohnsonGround n k) :
    a ∈ johnsonUnmarked n k → a ∉ johnsonMarked n k := (johnson_unmarked_iff n k a).mp

private theorem johnson_marked_disjoint_unmarked (n k : ℕ) :
    Disjoint (johnsonMarked n k) (johnsonUnmarked n k) := by
  exact Finset.disjoint_left.mpr fun a hm hu => johnson_unmarked_not_marked n k a hu hm

/-- A `k`-subset vertex with the ground set partitioned into marked and unmarked points. -/
abbrev Vertex (n k : ℕ) := {x : Finset (JohnsonGround n k) // x.card = k}

instance (n k : ℕ) : Fintype (Vertex n k) := Fintype.ofFinite _

/-- The Johnson graph joins subsets with symmetric difference of size two. -/
def graph (n k : ℕ) : SimpleGraph (Vertex n k) where
  Adj x y := (x.1 ∆ y.1).card = 2
  symm := ⟨fun x y h => by rw [symmDiff_comm]; exact h⟩
  loopless := ⟨fun x h => by simp at h⟩

instance (n k : ℕ) : DecidableRel (graph n k).Adj := fun x y =>
  inferInstanceAs (Decidable ((x.1 ∆ y.1).card = 2))

/-- The vertex consisting of all marked points. -/
def marked (n k : ℕ) : Vertex n k := ⟨johnsonMarked n k, johnson_marked_card n k⟩

variable {n k : ℕ}

/-- Replace a point of a vertex by a point outside it. -/
def swap (x : Vertex n k) (a b : JohnsonGround n k) (ha : a ∈ x.1) (hb : b ∉ x.1) :
    Vertex n k :=
  ⟨insert b (x.1.erase a), by
    rw [Finset.card_insert_of_notMem (fun h => hb (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem ha]
    have := Finset.card_pos.mpr ⟨a, ha⟩
    omega⟩

/-- The number of marked points contained in a vertex. -/
def johnsonLayer (x : Vertex n k) : ℕ := (x.1 ∩ johnsonMarked n k).card

/-- A vertex contains at most `k` marked points. -/
theorem johnson_layer_le (x : Vertex n k) : johnsonLayer x ≤ k :=
  (Finset.card_le_card Finset.inter_subset_left).trans_eq x.2

private theorem johnson_stepLayer (x : Vertex n k) (a b : JohnsonGround n k)
    (ha : a ∈ x.1) (hb : b ∉ x.1) :
    johnsonLayer (swap x a b ha hb) = johnsonLayer x +
      (if b ∈ johnsonMarked n k then 1 else 0) - (if a ∈ johnsonMarked n k then 1 else 0) := by
  let M := johnsonMarked n k
  have he : (x.1.erase a) ∩ M = (x.1 ∩ M).erase a := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_erase]
    tauto
  have hswap : (swap x a b ha hb).1 ∩ M =
      if b ∈ M then insert b ((x.1 ∩ M).erase a) else (x.1 ∩ M).erase a := by
    by_cases hbM : b ∈ M
    · simp only [hbM, ite_true]
      rw [← he]
      ext z
      simp only [swap, Finset.mem_inter, Finset.mem_insert]
      aesop
    · simp only [hbM, ite_false]
      rw [← he]
      ext z
      simp only [swap, Finset.mem_inter, Finset.mem_insert]
      aesop
  have hbE : b ∉ (x.1 ∩ M).erase a := fun hi =>
    hb (Finset.mem_inter.mp (Finset.mem_of_mem_erase hi)).1
  change ((swap x a b ha hb).1 ∩ M).card = (x.1 ∩ M).card +
    (if b ∈ M then 1 else 0) - (if a ∈ M then 1 else 0)
  rw [hswap]
  by_cases haM : a ∈ M
  · have haI := Finset.mem_inter.mpr ⟨ha, haM⟩
    have hp := Finset.card_pos.mpr ⟨a, haI⟩
    by_cases hbM : b ∈ M <;>
      simp [haM, hbM, Finset.card_insert_of_notMem hbE, Finset.card_erase_of_mem haI]
    all_goals omega
  · have haI : a ∉ x.1 ∩ M := fun ha' => haM (Finset.mem_inter.mp ha').2
    have hbI : b ∉ x.1 ∩ M := fun hb' => hb (Finset.mem_inter.mp hb').1
    rw [Finset.erase_eq_of_notMem haI]
    by_cases hbM : b ∈ M
    · simp [haM, hbM, Finset.card_insert_of_notMem hbI]
    · simp [haM, hbM]

private theorem swap_differences (x : Vertex n k) (a b : JohnsonGround n k)
    (ha : a ∈ x.1) (hb : b ∉ x.1) :
    x.1 \ (swap x a b ha hb).1 = {a} ∧ (swap x a b ha hb).1 \ x.1 = {b} := by
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  constructor <;> ext z <;> simp only [swap, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_erase, Finset.mem_singleton]
  · aesop
  · aesop

private theorem adj_iff_differences (x y : Vertex n k) :
    (graph n k).Adj x y ↔ (x.1 \ y.1).card = 1 ∧ (y.1 \ x.1).card = 1 := by
  have hcard : (x.1 \ y.1).card = (y.1 \ x.1).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm y.1 x.1, x.2, y.2]
  have hd : Disjoint (x.1 \ y.1) (y.1 \ x.1) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_sdiff.mp hz').1
  change (x.1 ∆ y.1).card = 2 ↔ _
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hd]
  omega

/-- A swap of one point gives an edge of the true Johnson graph. -/
theorem adj_swap (x : Vertex n k) (a b : JohnsonGround n k) (ha : a ∈ x.1) (hb : b ∉ x.1) :
    (graph n k).Adj x (swap x a b ha hb) := by
  rw [adj_iff_differences]
  obtain ⟨hl, hr⟩ := swap_differences x a b ha hb
  simp [hl, hr]

/-- Each adjacent vertex is given by deleting and inserting the unique differing points. -/
theorem adj_exists_swap {x y : Vertex n k} (h : (graph n k).Adj x y) :
    ∃ (a b : JohnsonGround n k) (ha : a ∈ x.1) (hb : b ∉ x.1), swap x a b ha hb = y := by
  obtain ⟨hl, hr⟩ := (adj_iff_differences x y).mp h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hl
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hr
  have ha' := Finset.mem_sdiff.mp (show a ∈ x.1 \ y.1 by simp [ha])
  have hb' := Finset.mem_sdiff.mp (show b ∈ y.1 \ x.1 by simp [hb])
  refine ⟨a, b, ha'.1, hb'.2, ?_⟩
  apply Subtype.ext
  ext z
  have hza : z ∈ x.1 \ y.1 ↔ z ∈ ({a} : Finset _) := by rw [ha]
  have hzb : z ∈ y.1 \ x.1 ↔ z ∈ ({b} : Finset _) := by rw [hb]
  simp only [Finset.mem_sdiff, Finset.mem_singleton] at hza hzb
  simp only [swap, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨hne, hx⟩)
    · exact hb'.1
    · by_contra hy
      exact hne (hza.mp ⟨hx, hy⟩)
  · intro hy
    by_cases hx : z ∈ x.1
    · exact Or.inr ⟨fun he => ha'.2 (he ▸ hy), hx⟩
    · exact Or.inl (hzb.mp ⟨hy, hx⟩)

/-- Number of points at which a vertex differs from the marked subset. -/
def distanceLayer (x : Vertex n k) : ℕ := k - johnsonLayer x

private theorem distance_layer_eq_sdiff (x : Vertex n k) :
    distanceLayer x = (x.1 \ (marked n k).1).card := by
  rw [Finset.card_sdiff, Finset.inter_comm, x.2]
  rfl

/-- A single edge changes the layer by at most one in either direction. -/
theorem distance_layer_adj {x y : Vertex n k} (h : (graph n k).Adj x y) :
    distanceLayer x ≤ distanceLayer y + 1 ∧ distanceLayer y ≤ distanceLayer x + 1 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := adj_exists_swap h
  have hs := johnson_stepLayer x a b ha hb
  change johnsonLayer (swap x a b ha hb) = _ at hs
  unfold distanceLayer
  split_ifs at hs <;> omega

/-- The marked vertex is the unique vertex at layer zero. -/
theorem distance_layer_eq_zero_iff (x : Vertex n k) : distanceLayer x = 0 ↔ x = marked n k := by
  rw [distance_layer_eq_sdiff, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  constructor
  · intro hx
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le hx
    rw [x.2, (marked n k).2]
  · rintro rfl
    exact Finset.Subset.rfl

/-- Every vertex can reach the marked vertex in its specified number of swaps. -/
theorem exists_walk_to_marked (x : Vertex n k) :
    ∃ p : (graph n k).Walk x (marked n k), p.length = distanceLayer x := by
  suffices h : ∀ d, ∀ y : Vertex n k, distanceLayer y = d →
      ∃ p : (graph n k).Walk y (marked n k), p.length = d by
    exact h _ x rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro y hy
    by_cases hd : d = 0
    · have hm := (distance_layer_eq_zero_iff y).mp (hy.trans hd)
      subst y
      exact ⟨.nil, hd.symm⟩
    · have hp : 0 < (y.1 \ (marked n k).1).card := by
        rw [← distance_layer_eq_sdiff, hy]
        omega
      have hp' : 0 < ((marked n k).1 \ y.1).card := by
        rw [Finset.card_sdiff, Finset.inter_comm (marked n k).1 y.1, y.2] at hp
        rwa [Finset.card_sdiff, (marked n k).2]
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hp
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hp'
      obtain ⟨hay, ham⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨hbm, hby⟩ := Finset.mem_sdiff.mp hb
      let z := swap y a b hay hby
      have hz := johnson_stepLayer y a b hay hby
      change johnsonLayer z = _ at hz
      have hbM : b ∈ johnsonMarked n k := hbm
      have haM : a ∉ johnsonMarked n k := ham
      simp [hbM, haM] at hz
      have hdist : distanceLayer z + 1 = d := by
        have hzle := johnson_layer_le z
        unfold distanceLayer at hy ⊢
        omega
      obtain ⟨p, hplen⟩ := ih (distanceLayer z) (by omega) z rfl
      exact ⟨.cons (adj_swap y a b hay hby) p, by simp [hplen, hdist]⟩

private theorem distance_layer_le_walk_add {x y : Vertex n k} (p : (graph n k).Walk x y) :
    distanceLayer x ≤ p.length + distanceLayer y := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := (distance_layer_adj h).1
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- The layer index by differing points is precisely shortest-path distance. -/
theorem distance_eq_layer (x : Vertex n k) : (graph n k).dist x (marked n k) = distanceLayer x := by
  obtain ⟨p, hp⟩ := exists_walk_to_marked x
  obtain ⟨q, hq⟩ := (show (graph n k).Reachable x (marked n k) from ⟨p⟩).exists_walk_length_eq_dist
  have hzero := (distance_layer_eq_zero_iff (marked n k : Vertex n k)).mpr rfl
  exact le_antisymm ((graph n k).dist_le p |>.trans_eq hp) (by
    simpa [hq, hzero] using distance_layer_le_walk_add q)

/-- The finite set of neighbors of a vertex. -/
def neighbors (x : Vertex n k) : Finset (Vertex n k) := Finset.univ.filter ((graph n k).Adj x)

/-- Summing over actual neighbors is equivalent to summing over all legal deletion–insertion pairs. -/
theorem sum_neighbors_eq_swaps (x : Vertex n k) (g : Vertex n k → ℝ) :
    ∑ y ∈ neighbors x, g y =
      ∑ ab ∈ x.1 ×ˢ (Finset.univ \ x.1),
        if ha : ab.1 ∈ x.1 then if hb : ab.2 ∉ x.1 then g (swap x ab.1 ab.2 ha hb) else 0
        else 0 := by
  symm
  refine Finset.sum_bij (fun ab hab => swap x ab.1 ab.2 (Finset.mem_product.mp hab).1
    (Finset.mem_sdiff.mp (Finset.mem_product.mp hab).2).2) ?_ ?_ ?_ ?_
  · intro ab hab
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_swap ..⟩
  · intro a ha b hb h
    have ha₁ := (Finset.mem_product.mp ha).1
    have ha₂ := (Finset.mem_sdiff.mp (Finset.mem_product.mp ha).2).2
    have hb₁ := (Finset.mem_product.mp hb).1
    have hb₂ := (Finset.mem_sdiff.mp (Finset.mem_product.mp hb).2).2
    obtain ⟨haL, haR⟩ := swap_differences x a.1 a.2 ha₁ ha₂
    obtain ⟨hbL, hbR⟩ := swap_differences x b.1 b.2 hb₁ hb₂
    rw [h, hbL] at haL
    rw [h, hbR] at haR
    exact Prod.ext (Finset.singleton_injective haL.symm) (Finset.singleton_injective haR.symm)
  · intro y hy
    obtain ⟨a, b, ha, hb, rfl⟩ := adj_exists_swap (Finset.mem_filter.mp hy).2
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩, rfl⟩
  · intro ab hab
    simp [(Finset.mem_product.mp hab).1, (Finset.mem_sdiff.mp (Finset.mem_product.mp hab).2).2]

/-- The number of neighbors with one extra marked point. -/
def johnsonBirthRate (k r i : ℕ) : ℕ := (k - i) * (r - i)

/-- The number of neighbors with one fewer marked point. -/
def johnsonDeathRate (k n r i : ℕ) : ℕ := i * ((n - r) - (k - i))

/-- The number of neighbors in the same layer. -/
def johnsonSameRate (k n r i : ℕ) : ℕ := i * (r - i) + (k - i) * ((n - r) - (k - i))

private theorem sum_membership_classes {α : Type*} [DecidableEq α]
    (s M : Finset α) (f : ℕ → ℝ) :
    (∑ a ∈ s, f (if a ∈ M then 1 else 0)) =
      ((s ∩ M).card : ℝ) * f 1 + ((s \ M).card : ℝ) * f 0 := by
  rw [Finset.sum_apply_ite (fun _ => (1 : ℕ)) (fun _ => (0 : ℕ)) f]
  simp [Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff, nsmul_eq_mul]

private theorem swap_rate_sum (x : Vertex n k) (f : ℕ → ℝ) :
    (∑ a ∈ x.1, ∑ b ∈ Finset.univ \ x.1,
      f (johnsonLayer x + (if b ∈ johnsonMarked n k then 1 else 0) -
        (if a ∈ johnsonMarked n k then 1 else 0))) =
      (johnsonBirthRate k k (johnsonLayer x) : ℝ) * f (johnsonLayer x + 1) +
      (johnsonDeathRate k n k (johnsonLayer x) : ℝ) * f (johnsonLayer x - 1) +
      (johnsonSameRate k n k (johnsonLayer x) : ℝ) * f (johnsonLayer x) := by
  let S := x.1
  let T := Finset.univ \ S
  let M := johnsonMarked n k
  let U := johnsonUnmarked n k
  let i := johnsonLayer x
  have hsM : (S ∩ M).card = i := rfl
  have hsU : (S \ M).card = k - i := by rw [Finset.card_sdiff, Finset.inter_comm M, hsM, x.2]
  have htM : (T ∩ M).card = k - i := by
    have h : T ∩ M = M \ S := by
      ext a
      simp only [T, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [h, Finset.card_sdiff, hsM, johnson_marked_card]
  have htU : (T \ M).card = (n - k) - (k - i) := by
    have ht : T \ M = U \ S := by
      ext a
      simp only [T, U, M, Finset.mem_sdiff, Finset.mem_univ, true_and, johnson_unmarked_iff]
      tauto
    have hs : S ∩ U = S \ M := by
      ext a
      simp [U, M, Finset.mem_inter, Finset.mem_sdiff, johnson_unmarked_iff]
    rw [ht, Finset.card_sdiff, hs, hsU, johnson_unmarked_card]
  have hinner (d : ℕ) :
      (∑ b ∈ T, f (i + (if b ∈ M then 1 else 0) - d)) =
        ((T ∩ M).card : ℝ) * f (i + 1 - d) + ((T \ M).card : ℝ) * f (i + 0 - d) :=
    sum_membership_classes T M (fun q => f (i + q - d))
  change (∑ a ∈ S, ∑ b ∈ T, f (i + (if b ∈ M then 1 else 0) -
    (if a ∈ M then 1 else 0))) = _
  simp_rw [hinner]
  rw [sum_membership_classes S M (fun d =>
    ((T ∩ M).card : ℝ) * f (i + 1 - d) + ((T \ M).card : ℝ) * f (i + 0 - d)),
    hsM, hsU, htM, htU]
  change _ = (johnsonBirthRate k k i : ℝ) * f (i + 1) +
    (johnsonDeathRate k n k i : ℝ) * f (i - 1) + (johnsonSameRate k n k i : ℝ) * f i
  simp only [johnsonBirthRate, johnsonDeathRate, johnsonSameRate,
    Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero, Nat.cast_mul, Nat.cast_add]
  ring

/-- The actual Johnson adjacency action on layer-constant functions has three neighbor rates. -/
theorem layer_neighbor_sum (x : Vertex n k) (f : ℕ → ℝ) :
    ∑ y ∈ neighbors x, f (johnsonLayer y) =
      (johnsonBirthRate k k (johnsonLayer x) : ℝ) * f (johnsonLayer x + 1) +
      (johnsonDeathRate k n k (johnsonLayer x) : ℝ) * f (johnsonLayer x - 1) +
      (johnsonSameRate k n k (johnsonLayer x) : ℝ) * f (johnsonLayer x) := by
  rw [sum_neighbors_eq_swaps, Finset.sum_product]
  refine Eq.trans ?_ (swap_rate_sum x f)
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have hb' := (Finset.mem_sdiff.mp hb).2
  rw [dite_eq_left ha, dite_eq_left hb', johnson_stepLayer x a b ha hb']

/-- The overlap with the marked subset is an index among the `k + 1` layers. -/
def layerIndex (x : Vertex n k) : Fin (k + 1) := ⟨johnsonLayer x, Nat.lt_succ_of_le (johnson_layer_le x)⟩

/-- Cardinality of the fiber of a marked-overlap index. -/
def layerCard (n k : ℕ) (i : Fin (k + 1)) : ℕ :=
  (Finset.univ.filter fun x : Vertex n k => layerIndex x = i).card

/-- Each overlap occurs when the complement of the marked subset has at least `k` points. -/
theorem layer_card_pos (hn : 2 * k ≤ n) (i : Fin (k + 1)) : 0 < layerCard n k i := by
  have hi : i.val ≤ k := Nat.le_of_lt_succ i.isLt
  obtain ⟨A, hA, hcA⟩ := Finset.exists_subset_card_eq
    (show i.val ≤ (johnsonMarked n k).card by simpa [johnson_marked_card] using hi)
  obtain ⟨B, hB, hcB⟩ := Finset.exists_subset_card_eq
    (show k - i.val ≤ (johnsonUnmarked n k).card by rw [johnson_unmarked_card]; omega)
  have hdis := (johnson_marked_disjoint_unmarked n k).mono hA hB
  have hcard : (A ∪ B).card = k := by rw [Finset.card_union_of_disjoint hdis, hcA, hcB]; omega
  let x : Vertex n k := ⟨A ∪ B, hcard⟩
  have hx : x.1 ∩ johnsonMarked n k = A := by
    ext a
    simp only [x, Finset.mem_inter, Finset.mem_union]
    have hab (hh : a ∈ B) : a ∉ johnsonMarked n k :=
      johnson_unmarked_not_marked n k a (hB hh)
    aesop
  apply Finset.card_pos.mpr
  refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  apply Fin.ext
  change (x.1 ∩ johnsonMarked n k).card = i.val
  rw [hx, hcA]

/-- A layer amplitude is distributed uniformly on its fiber with square-root normalization. -/
def layerEmbedding (n k : ℕ) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Vertex n k) :=
  WithLp.toLp 2 (fun x => v (layerIndex x) / Real.sqrt (layerCard n k (layerIndex x)))

/-- The embedding preserves the Euclidean norm for `2 * k ≤ n`. -/
theorem norm_layer_embedding (hn : 2 * k ≤ n) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖layerEmbedding n k v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [layerEmbedding, PiLp.toLp_apply]
  rw [← Finset.sum_fiberwise Finset.univ layerIndex]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ x ∈ (Finset.univ.filter (fun x : Vertex n k => layerIndex x = i)),
        (v i / Real.sqrt (layerCard n k i)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = v i ^ 2 := by
      have hi : 0 < (layerCard n k i : ℝ) := by exact_mod_cast layer_card_pos hn i
      rw [Finset.sum_const, nsmul_eq_mul, ← layerCard, div_pow, Real.sq_sqrt hi.le]
      field_simp

/-- Normalized indicators define a linear isometry from the layer space. -/
def normalizedEmbedding (n k : ℕ) (hn : 2 * k ≤ n) :
    EuclideanSpace ℝ (Fin (k + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Vertex n k) where
  toFun := layerEmbedding n k
  map_add' x y := by
    ext z
    simp [layerEmbedding, PiLp.toLp_apply, add_div]
  map_smul' c x := by
    ext z
    simp [layerEmbedding, PiLp.toLp_apply, smul_eq_mul, mul_div_assoc]
  norm_map' := norm_layer_embedding hn

/-- The adjacency operator of the actual Johnson graph on real amplitudes. -/
def adjacency (n k : ℕ) (v : EuclideanSpace ℝ (Vertex n k)) : EuclideanSpace ℝ (Vertex n k) :=
  WithLp.toLp 2 (fun x => ∑ y ∈ neighbors x, v y)

/-- The amplitude per vertex on an overlap layer, extended by zero beyond the layer range. -/
def layerValue (n k : ℕ) (v : EuclideanSpace ℝ (Fin (k + 1))) (i : ℕ) : ℝ :=
  if hi : i < k + 1 then v ⟨i, hi⟩ / Real.sqrt (layerCard n k ⟨i, hi⟩) else 0

private theorem layer_value_index (v : EuclideanSpace ℝ (Fin (k + 1))) (x : Vertex n k) :
    layerValue n k v (johnsonLayer x) = layerEmbedding n k v x := by
  simp [layerValue, johnson_layer_le x, layerEmbedding, layerIndex, PiLp.toLp_apply]

/-- The normalized layer operator has the coefficients of the actual three neighbor rates. -/
def compressedAdjacency (n k : ℕ) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 fun i => Real.sqrt (layerCard n k i) * (
  (johnsonBirthRate k k i : ℝ) * layerValue n k v (i + 1) +
  (johnsonDeathRate k n k i : ℝ) * layerValue n k v (i - 1) +
  (johnsonSameRate k n k i : ℝ) * layerValue n k v i)

/-- Actual adjacency intertwines with the normalized layer operator. -/
theorem adjacency_intertwines (hn : 2 * k ≤ n) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    adjacency n k (layerEmbedding n k v) = layerEmbedding n k (compressedAdjacency n k v) := by
  ext x
  simp only [adjacency, layerEmbedding, compressedAdjacency, PiLp.toLp_apply]
  have hx : Real.sqrt (layerCard n k (layerIndex x)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast layer_card_pos hn (layerIndex x)))
  rw [mul_div_cancel_left₀ _ hx]
  calc
    _ = ∑ y ∈ neighbors x, layerValue n k v (johnsonLayer y) :=
      Finset.sum_congr rfl fun y _ => (layer_value_index v y).symm
    _ = _ := layer_neighbor_sum x (layerValue n k v)

/-- Projection onto the marked vertex. -/
def markProject (n k : ℕ) (v : EuclideanSpace ℝ (Vertex n k)) : EuclideanSpace ℝ (Vertex n k) :=
  WithLp.toLp 2 (fun x => if x = marked n k then v x else 0)

/-- Projection onto the layer of full overlap with the marked vertex. -/
def compressedMark (k : ℕ) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (fun i => if i.val = k then v i else 0)

/-- The marked projector acts on the normalized indicators by projecting to full overlap. -/
theorem mark_intertwines (v : EuclideanSpace ℝ (Fin (k + 1))) :
    markProject n k (layerEmbedding n k v) = layerEmbedding n k (compressedMark k v) := by
  ext x
  have heq : (layerIndex x).val = k ↔ x = marked n k := by
    have h := johnson_layer_le x
    rw [← distance_layer_eq_zero_iff]
    change johnsonLayer x = k ↔ k - johnsonLayer x = 0
    omega
  simp only [markProject, layerEmbedding, compressedMark, PiLp.toLp_apply, heq]
  split_ifs <;> simp

/-- The search Hamiltonian uses the actual adjacency and the marked-vertex projector. -/
def searchOperator (n k : ℕ) (γ : ℝ) (v : EuclideanSpace ℝ (Vertex n k)) :
    EuclideanSpace ℝ (Vertex n k) := (-γ) • adjacency n k v - markProject n k v

/-- The normalized layer search Hamiltonian. -/
def compressedSearch (n k : ℕ) (γ : ℝ) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin (k + 1)) := (-γ) • compressedAdjacency n k v - compressedMark k v

/-- The actual search operator preserves the range of the normalized layer embedding. -/
theorem search_intertwines (hn : 2 * k ≤ n) (γ : ℝ) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    searchOperator n k γ (normalizedEmbedding n k hn v) =
      normalizedEmbedding n k hn (compressedSearch n k γ v) := by
  have ha := adjacency_intertwines hn v
  have hm := mark_intertwines (n := n) v
  change adjacency n k (normalizedEmbedding n k hn v) =
    normalizedEmbedding n k hn (compressedAdjacency n k v) at ha
  change markProject n k (normalizedEmbedding n k hn v) =
    normalizedEmbedding n k hn (compressedMark k v) at hm
  rw [searchOperator, compressedSearch, map_sub, map_smul, ha, hm]

/-- The two normalized layers of `J(n, 1)` give an exact invariant compression of search. -/
theorem two_level_search (hn : 2 * 1 ≤ n) (γ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    searchOperator n 1 γ (normalizedEmbedding n 1 hn v) =
      normalizedEmbedding n 1 hn (compressedSearch n 1 γ v) := search_intertwines hn γ v

private def searchMatrix (n k : ℕ) (γ : ℝ) : Matrix (Vertex n k) (Vertex n k) ℝ :=
  (-γ) • (graph n k).adjMatrix ℝ - Matrix.diagonal (fun x => if x = marked n k then 1 else 0)

private theorem search_matrix_apply (γ : ℝ) (v : EuclideanSpace ℝ (Vertex n k)) :
    (searchMatrix n k γ).toEuclideanLin v = searchOperator n k γ v := by
  ext x
  simp only [searchMatrix, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, SimpleGraph.adjMatrix_mulVec_apply,
    SimpleGraph.neighborFinset_eq_filter, Matrix.mulVec_diagonal, searchOperator, adjacency,
    markProject, PiLp.sub_apply, PiLp.smul_apply, neighbors]
  split_ifs <;> simp

private theorem search_matrix_symmetric (n k : ℕ) (γ : ℝ) :
    (searchMatrix n k γ).toEuclideanLin.IsSymmetric := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
  apply Matrix.isHermitian_iff_isSymm.mpr
  exact (((graph n k).isSymm_adjMatrix (α := ℝ)).smul (-γ)).sub (Matrix.isSymm_diagonal _)

private theorem exists_symmetric_layer_operator (hn : 2 * k ≤ n) (γ : ℝ) :
    ∃ A : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)),
      A.IsSymmetric ∧ ∀ v, A v = compressedSearch n k γ v := by
  let J := normalizedEmbedding n k hn
  refine ⟨J.toLinearMap.adjoint ∘ₗ (searchMatrix n k γ).toEuclideanLin ∘ₗ J.toLinearMap,
    (search_matrix_symmetric n k γ).adjoint_conj J.toLinearMap, ?_⟩
  intro v
  change J.toLinearMap.adjoint ((searchMatrix n k γ).toEuclideanLin (J v)) = _
  rw [search_matrix_apply, search_intertwines hn]
  exact DFunLike.congr_fun J.adjoint_comp_self' _

/-- Any two distinct indices in the layer spectral basis give orthonormal modes on the actual
graph. Their two-dimensional span is invariant, with diagonal action given by their energies. -/
theorem two_mode_search (hn : 2 * k ≤ n) (γ : ℝ) (pick : Fin 2 ↪ Fin (k + 1)) :
    ∃ (w : Fin 2 → EuclideanSpace ℝ (Vertex n k)) (energy : Fin 2 → ℝ),
      Orthonormal ℝ w ∧ ∀ c : Fin 2 → ℝ,
        searchOperator n k γ (∑ i, c i • w i) = ∑ i, (energy i * c i) • w i := by
  obtain ⟨A, hA, happly⟩ := exists_symmetric_layer_operator hn γ
  let J := normalizedEmbedding n k hn
  let b := hA.eigenvectorBasis finrank_euclideanSpace_fin
  let energy (i : Fin 2) := hA.eigenvalues finrank_euclideanSpace_fin (pick i)
  let w (i : Fin 2) := J (b (pick i))
  have hw (i : Fin 2) : searchOperator n k γ (w i) = energy i • w i := by
    change searchOperator n k γ (J (b (pick i))) = _
    rw [search_intertwines hn, ← happly, hA.apply_eigenvectorBasis]
    exact J.map_smul (energy i) (b (pick i))
  refine ⟨w, energy, (b.orthonormal.comp pick pick.injective).comp_linearIsometry J, ?_⟩
  intro c
  rw [← search_matrix_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, search_matrix_apply, hw, smul_smul, mul_comm (c i)]

end Qatlib.Foundations.WalkReduction.JohnsonBridge
