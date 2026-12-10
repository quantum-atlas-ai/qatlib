/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StarCut22.MainResults.CutProductFourier
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Simple graphs and exact cut-query cost

[StarCut22], Lemma 4.11, recovers the entire masked adjacency vector of
a simple graph using a logarithmic number of quantum cut queries. The
modular registers below are wide enough to decode the result exactly.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Matrix
open Qatlib.Concepts.GraphQuery.CoherentCutOracle
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.StarCut22.MainResults

/-- The least binary width that can also encode a vertex degree of `n`. -/
abbrev cutWidth (n : ℕ) : ℕ := Nat.clog 2 (n + 1)

/-- A cut of a simple graph contains at most one edge for each ordered
pair from the two shores. -/
theorem simple_cut_le (n : ℕ) (g : WeightedGraph (Fin n)) (s : Finset (Fin n))
    (hsimple : ∀ u v, g.weight u v ≤ 1) :
    cutValue g s ≤ n * n := by
  unfold cutValue crossWeight
  calc
    (∑ u ∈ s, ∑ v ∈ Finset.univ \ s, g.weight u v) ≤ ∑ _u ∈ s, n :=
      Finset.sum_le_sum fun u _ => by
        calc
          (∑ v ∈ Finset.univ \ s, g.weight u v) ≤ ∑ _v ∈ Finset.univ \ s, 1 :=
            Finset.sum_le_sum fun v _ => hsimple u v
          _ = (Finset.univ \ s).card := by simp
          _ ≤ n := by simpa using (Finset.card_le_univ (Finset.univ \ s))
    _ = s.card * n := by simp
    _ ≤ n * n := Nat.mul_le_mul_right n (by simpa using (Finset.card_le_univ s))

/-- The cut-value register decodes every possible Boolean cut exactly. -/
theorem simple_cut_codec (n : ℕ) (g : WeightedGraph (Fin n))
    (hsimple : ∀ u v, g.weight u v ≤ 1) (s : Finset (Fin n)) :
    ((cutValue g s : ℕ) : ZMod (n * n + 1)).val = cutValue g s :=
  ZMod.val_natCast_of_lt (Nat.lt_succ_of_le (simple_cut_le n g s hsimple))

/-- Decoding a coordinate of the recovered vector returns its natural value. -/
theorem simple_cut_product_decode (n : ℕ) (g : WeightedGraph (Fin n))
    (s : Finset (Fin n)) (hsimple : ∀ u v, g.weight u v ≤ 1) (i : Fin n) :
    (modularCutProduct n (cutWidth n) g s i).val = cutProduct g s i := by
  have hcard : s.card ≤ n := by simpa using (Finset.card_le_univ s)
  have hwidth : n < 2 ^ cutWidth n := Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
    (Nat.le_pow_clog (by decide) (n + 1))
  exact ZMod.val_natCast_of_lt
    (lt_of_le_of_lt (le_trans (cut_product_le_card_shore g s hsimple i) hcard) hwidth)

/-- In the simple-graph model the actual circuit reads the whole masked
adjacency vector in one basis outcome with all auxiliary registers reset. -/
theorem simple_cut_product_readout (n : ℕ) (g : WeightedGraph (Fin n))
    (s : Finset (Fin n)) (hsimple : ∀ u v, g.weight u v ≤ 1) :
    let width := cutWidth n
    let encode : ℕ → ZMod (n * n + 1) := Nat.cast
    let reset := dotReset (Fin n) (ZMod (2 ^ width)) (ZMod (n * n + 1))
    ApplyGate (cutReadoutGate n width encode ZMod.val g s)
      (TensorState (Uniform (CutVector n width)) (Ket reset)) =
    TensorState (Ket (modularCutProduct n width g s)) (Ket reset) :=
  coherent_cut_product_readout n (cutWidth n) (G := ZMod (n * n + 1)) Nat.cast ZMod.val g s
    (simple_cut_codec n g hsimple)

/-- Compute and uncompute each use one forward or inverse rectangle word,
so exactly twelve cut queries per bit suffice for the whole readout. -/
theorem simple_cut_product_calls (n : ℕ) (g : WeightedGraph (Fin n)) (s : Finset (Fin n)) :
    2 * cutDotCalls (ZMod (2 ^ cutWidth n)) (Nat.cast : ℕ → ZMod (n * n + 1)) g s
      (cutWidth n) (fun (z : CutVector n (cutWidth n)) v => (z v).val) 1 =
    12 * cutWidth n := by
  rw [cut_dot_calls]
  omega

end Qatlib.Papers.StarCut22.MainResults
