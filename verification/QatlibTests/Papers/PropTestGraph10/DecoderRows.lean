/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.PropTestGraph10.MainResults.Model.QueryTester
public import Qatlib.Papers.PropTestGraph10.MainResults.Model.Collision
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section


/-! # The old unpaid decoder and unnormalised collision interfaces

The whole original expansion lower-bound target is refuted at positive
epsilon/alpha/alpha-prime all one. Its old tester permits the accepting
set to inspect the whole graph at zero cost. This is a model defect, not
a quantum algorithm or a counterexample to the fixed paper's lower bound.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace QatlibTests.Papers.PropTestGraph10.DecoderRows
open Qatlib.Papers.PropTestGraph10.MainResults.Model
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

/-- The old tester can put the whole predicate into its input-dependent accepting set with an empty circuit. -/
def decoder (N d : ℕ) (P : BoundedDegreeGraph N d → Prop) : QuantumTester N d where
  I := Unit
  oracle := fun _ => 1
  oracle_unitary := fun _ => one_mem _
  circuit := []
  circuit_unitary := by simp
  start := Ket ()
  start_normalized := normalized_ket ()
  accepting := fun G => if P G then Finset.univ else ∅
  timeCost := 0
  query_le_time := le_rfl

/-- The actual old probability expression gives the arbitrary predicate exactly. -/
theorem readout (N d : ℕ) (P : BoundedDegreeGraph N d → Prop) (G : BoundedDegreeGraph N d) :
    (decoder N d P).acceptProb G = if P G then 1 else 0 := by
  by_cases h : P G <;>
    simp [decoder, QuantumTester.acceptProb, Run, h, MeasureProb, bornProb_ket]

/-- The actual circuit query counter of the unpaid perfect decoder is zero. -/
theorem decoderZero (N d : ℕ) (P : BoundedDegreeGraph N d → Prop) :
    (decoder N d P).queryCost=0 := rfl

/-- The genuine old adjacency-list edit distance of a graph from itself is zero. -/
theorem distanceSelf {N d : ℕ} (G : BoundedDegreeGraph N d) : editDistance G G=0 := by
  simp [editDistance]

/-- For positive dimensions and error, the old unpaid decoder satisfies the full expansion-testing promise at matching positive thresholds. -/
theorem perfectExpand (N d : ℕ) (hN : 0 < N) (hd : 0 < d) (ε α : ℝ) (hε : 0 < ε) :
    TestsExpansion (decoder N d (IsExpander α)) ε α α := by
  constructor
  · intro G hG
    rw [readout, ite_eq_left hG]
    norm_num
  · intro G hfar
    have hnot : ¬IsExpander α G := by
      intro hp
      have h := hfar G hp
      rw [distanceSelf, Nat.cast_zero] at h
      have hpos : 0 < ε*(N : ℝ)*(d : ℝ) :=
        mul_pos (mul_pos hε (Nat.cast_pos.mpr hN)) (Nat.cast_pos.mpr hd)
      exact (not_le_of_gt hpos) h
    rw [readout, ite_eq_right hnot]
    norm_num

/-- The actual zero query function cannot satisfy the old positive n-to-one-quarter over log lower bound. -/
theorem noLower : ¬IsOmegaN14Log (fun _ => 0) := by
  rintro ⟨c,hc,hbound⟩
  have hb := hbound 2 (by decide)
  norm_num only [Nat.cast_ofNat] at hb
  have hp : 0 < c*(2 : ℝ)^(1/4 : ℝ)/Real.log 2 :=
    div_pos (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _))
      (Real.log_pos (by norm_num))
  exact (not_le_of_gt hp) hb

/-- The entire old Theorem2 universal contract fails even at strictly positive thresholds, due to the unpaid graph-dependent decoder. -/
theorem source2False : ¬(∀ (Tf : ∀ N d : ℕ, QuantumTester N d) (ε α α' : ℝ),
    0 < ε → (∀ N : ℕ, 2 ≤ N → ∀ d : ℕ, 3 ≤ d → TestsExpansion (Tf N d) ε α α') →
      IsOmegaN14Log (fun N => ((Tf N 3).queryCost : ℝ))) := by
  intro h
  let Tf : ∀ N d : ℕ, QuantumTester N d := fun N d => decoder N d (IsExpander 1)
  have ht : ∀ N : ℕ, 2 ≤ N → ∀ d : ℕ, 3 ≤ d → TestsExpansion (Tf N d) 1 1 1 := by
    intro N hN d hd
    exact perfectExpand N d (by omega) (by omega) 1 1 (by norm_num)
  have hb := h Tf 1 1 1 (by norm_num) ht
  apply noLower
  simpa only [Tf, decoderZero, Nat.cast_zero] using hb

/-- The old collision interface permits mass two on a singleton, with zero declared time. -/
def excessMass (X Y : ℕ) : CollisionAlgorithm X Y where
  I := Unit
  out := fun _ _ => 2
  out_nonneg := fun _ _ => by norm_num
  accepting := fun _ => Finset.univ
  timeCost := 0

/-- The actual accepted mass of that permitted old collision object is two, so it is not a probability law. -/
theorem excessReadout (X Y : ℕ) (f : Fin X → Fin Y) :
    (excessMass X Y).probTrue f=2 := by
  simp [CollisionAlgorithm.probTrue, excessMass]

end QatlibTests.Papers.PropTestGraph10.DecoderRows
