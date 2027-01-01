/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Charlie
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The local energies for the actual three-site protocol

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The graph support is unchanged after Charlie modifies his edges. -/
theorem star_support (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (hd : 0 < d) :
    Supported G (tunedStar G w d) := by
  intro i j he
  rw [star_entry _ _ _ _ hd,ite_eq_right he]

/-- Degree control bounds every new matrix element by three times the
corresponding bulk entry. -/
theorem star_dominated {w : V} (hd : 0 < d) (hw : (9/10)*d ≤ valence G w) :
    Dominated (tunedStar G w d) (scaledGraph G d) := by
  have hp : 0 < valence G w := by linarith
  constructor
  · intro i j
    rw [graph_entry]
    split <;> simp
  intro i j
  rw [star_entry _ _ _ _ hd,graph_entry]
  by_cases he : G.Adj i j
  · rw [ite_eq_left he,ite_eq_left he,Complex.ofReal_re]
    split
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
        ← div_eq_mul_inv,div_le_div_iff₀ hp hd]
      have hs : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
      nlinarith
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith [inv_pos.mpr hd]
  simp [he]

/-- The column at Charlie is multiplied uniformly by the coupling boost. -/
theorem charlie_column (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (hd : 0 < d) :
    op (tunedStar G w d) (ket w) = (boost G w d:ℂ) • op (scaledGraph G d) (ket w) := by
  ext1 i
  rw [apply_column,PiLp.smul_apply,smul_eq_mul,apply_column,star_entry G w i w hd,
    graph_entry]
  by_cases he : G.Adj i w
  · simp only [he,ite_true,or_true,← Complex.ofReal_mul,boost]
    congr 1
    field_simp
  simp [he]

/-- A nonneighbor's entire column is unchanged. -/
theorem receiver_column {w i : V} (hd : 0 < d) (hne : i ≠ w) (hn : ¬ G.Adj w i) :
    op (tunedStar G w d) (ket i) = op (scaledGraph G d) (ket i) := by
  ext1 j
  rw [apply_column,apply_column,star_entry G w j i hd,graph_entry]
  by_cases he : j = w
  · subst j
    simp [hn]
  simp [he,hne]

/-- Charlie sees the local energy 1+2/D_C. -/
theorem charlie_energy (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (hd : 0 < d)
    (hp : 0 < valence G w) :
    localEnergy (tunedStar G w d) (ket w) = 1+2/valence G w := by
  rw [localEnergy,charlie_column G w hd,scale_norm,mul_pow,sq_abs,outgoing,boost,
    div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  congr 1
  field_simp

/-- Each receiver sees the local energy 1+D_i/d². -/
theorem receiver_energy {w i : V} (hd : 0 < d) (hne : i ≠ w) (hn : ¬ G.Adj w i) :
    localEnergy (tunedStar G w d) (ket i) = 1+valence G i/d^2 := by
  rw [localEnergy,receiver_column hd hne hn,outgoing]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
