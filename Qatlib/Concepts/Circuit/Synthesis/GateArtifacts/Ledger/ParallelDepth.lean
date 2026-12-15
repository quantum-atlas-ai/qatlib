/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Synthesis.GateArtifacts.Ledger

/-!
# Parallel depth of located gate artifacts

The ledger measures depth by the longest chain of gates sharing wires.
Independent artifacts have depth equal to the maximum of their individual
depths. A word presented as wire-disjoint layers has depth bounded by the
number of layers. Repeating a gate on a nonempty wire set attains this bound.
-/

@[expose] public section

namespace Qatlib.Concepts.GateArtifacts

open Ledger

variable {W : Type*} [DecidableEq W]

/-- An output trail depends only on the baseline at its wire and at touched wires. -/
private theorem trail_from_eq_of_agree (p : Artifact W) (a b : W → ℕ) (w : W)
    (h : ∀ v, v = w ∨ v ∈ wiresOf p → a v = b v) :
    trailFrom p a w = trailFrom p b w := by
  induction p generalizing w with
  | nil => exact h w (Or.inl rfl)
  | cons g p ih =>
      rw [trailFrom_cons, trailFrom_cons]
      split
      · congr 1
        refine Finset.sup_congr rfl fun v hv => ih v ?_
        intro u hu
        apply h u
        right
        rcases hu with rfl | hu
        · exact Finset.mem_union_left _ hv
        · exact Finset.mem_union_right _ hu
      · exact ih w fun v hv => h v (hv.imp_right (Finset.mem_union_right _))

/-- Disjoint artifacts contribute separate wire trails. -/
theorem trail_append_of_disjoint (p q : Artifact W)
    (h : Disjoint (wiresOf p) (wiresOf q)) (w : W) :
    trail (p ++ q) w = trail p w + trail q w := by
  rw [trail_append]
  by_cases hp : w ∈ wiresOf p
  · have hzero (v : W) (hv : v ∈ wiresOf p) : trail q v = 0 :=
      trail_of_not_mem q v (fun hq => Finset.disjoint_left.mp h hv hq)
    rw [trail_from_eq_of_agree p (trail q) (fun _ => 0) w
      (fun v hv => hzero v (hv.elim (fun he => he ▸ hp) id)), hzero w hp, add_zero]
    rfl
  · rw [trailFrom_of_not_mem p (trail q) w hp, trail_of_not_mem p w hp, zero_add]

/-- Concatenation across disjoint wire sets has exactly the maximum component
depth, so the parallel upper bound has no slack. -/
theorem depth_append_eq_max_of_disjoint (p q : Artifact W)
    (h : Disjoint (wiresOf p) (wiresOf q)) :
    depth (p ++ q) = max (depth p) (depth q) := by
  refine le_antisymm (Finset.sup_le_iff.mpr fun w _ => ?_) (max_le ?_ ?_)
  · rw [trail_append_of_disjoint p q h]
    by_cases hp : w ∈ wiresOf p
    · rw [trail_of_not_mem q w (fun hq => Finset.disjoint_left.mp h hp hq), add_zero]
      exact (trail_le_depth p w).trans (le_max_left _ _)
    · rw [trail_of_not_mem p w hp, zero_add]
      exact (trail_le_depth q w).trans (le_max_right _ _)
  · exact Finset.sup_le_iff.mpr fun w _ => by
      have hw := trail_le_depth (p ++ q) w
      rw [trail_append_of_disjoint p q h] at hw
      omega
  · exact Finset.sup_le_iff.mpr fun w _ => by
      have hw := trail_le_depth (p ++ q) w
      rw [trail_append_of_disjoint p q h] at hw
      omega

/-- A layer admits simultaneous execution if distinct occurrences share no wires. -/
def IsParallelLayer (p : Artifact W) : Prop :=
  p.Pairwise fun a b => Disjoint a.wires b.wires

/-- Touched wires are exactly those supplied by an occurrence in the word. -/
private theorem mem_wires_of_iff (p : Artifact W) (w : W) :
    w ∈ wiresOf p ↔ ∃ g ∈ p, w ∈ g.wires := by
  induction p with
  | nil => simp [wiresOf]
  | cons g p ih =>
      rw [wiresOf, Finset.mem_union, ih]
      constructor
      · rintro (hw | ⟨v, hv, hw⟩)
        · exact ⟨g, List.mem_cons_self, hw⟩
        · exact ⟨v, List.mem_cons_of_mem g hv, hw⟩
      · rintro ⟨v, hv, hw⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · exact Or.inl hw
        · exact Or.inr ⟨v, hv, hw⟩

/-- Pairwise wire-disjoint gates consume at most one unit of ledger depth. -/
theorem depth_parallel_layer_le_one (p : Artifact W) (h : IsParallelLayer p) :
    depth p ≤ 1 := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons g p ih =>
      obtain ⟨hg, hp⟩ := List.pairwise_cons.mp h
      have hd : Disjoint (wiresOf [g]) (wiresOf p) := by
        apply Finset.disjoint_left.mpr
        intro w hw hwp
        obtain ⟨v, hv, hwv⟩ := (mem_wires_of_iff p w).mp hwp
        exact Finset.disjoint_left.mp (hg v hv) (by simpa [wiresOf] using hw) hwv
      change depth ([g] ++ p) ≤ 1
      rw [depth_append_eq_max_of_disjoint [g] p hd]
      refine max_le (Finset.sup_le_iff.mpr fun w hw => ?_) (ih hp)
      have hwire : w ∈ g.wires := by simpa [wiresOf] using hw
      change trailFrom [g] (fun _ => 0) w ≤ 1
      simp [trailFrom_cons, trailFrom_nil, sup_zero, hwire]

/-- Flattening a list of wire-disjoint layers in layer order has depth at most
the number of layers. The bound refers to the emitted word. -/
theorem depth_flatten_le_layer_count (layers : List (Artifact W))
    (h : ∀ layer ∈ layers, IsParallelLayer layer) : depth layers.flatten ≤ layers.length := by
  induction layers with
  | nil => exact le_rfl
  | cons layer layers ih =>
      have ha := depth_parallel_layer_le_one layer (h layer List.mem_cons_self)
      have hb := ih fun l hl => h l (List.mem_cons_of_mem layer hl)
      have hc := depth_append_le layer layers.flatten
      change depth (layer ++ layers.flatten) ≤ layers.length + 1
      omega

/-- A chain of repeated gates on a nonempty wire set attains its length as depth.
Taking each occurrence as a singleton layer shows the layer-count bound is tight. -/
theorem depth_replicate_of_nonempty (g : LocatedGate W) (hg : g.wires.Nonempty) (k : ℕ) :
    depth (List.replicate k g) = k := by
  have htrail (n : ℕ) : ∀ w ∈ g.wires, trail (List.replicate n g) w = n := by
    induction n with
    | zero => intro w hw; rfl
    | succ n ih =>
        intro w hw
        change trailFrom (g :: List.replicate n g) (fun _ => 0) w = n + 1
        rw [trailFrom_cons, ite_eq_left hw]
        have hs : g.wires.sup (trail (List.replicate n g)) = n :=
          (Finset.sup_congr rfl ih).trans (Finset.sup_const hg n)
        change 1 + g.wires.sup (trail (List.replicate n g)) = n + 1
        omega
  cases k with
  | zero => rfl
  | succ k =>
      refine le_antisymm (Finset.sup_le_iff.mpr fun w hw => ?_) ?_
      · obtain ⟨v, hv, hwv⟩ := (mem_wires_of_iff _ _).mp hw
        have hvg : v = g := List.eq_of_mem_replicate hv
        subst v
        exact (htrail _ w hwv).le
      · obtain ⟨w, hw⟩ := hg
        simpa only [htrail _ w hw] using trail_le_depth (List.replicate (k + 1) g) w

end Qatlib.Concepts.GateArtifacts
