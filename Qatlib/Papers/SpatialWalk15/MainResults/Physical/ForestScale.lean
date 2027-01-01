/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Chords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Graph sizes supporting logarithmically many tree layers

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory
open SimpleGraph hiding degree
open scoped Classical
namespace Forest
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k v w u z : V}
variable {G A : SimpleGraph V} {r n m R L : ℕ} {p : unitInterval}
variable {a b c d ε δ η σ : ℝ}
open Sparse (degree degree_pos small small_pos small_pow small_limit window)


/-- The order n=m^(128(m+1)) allows a growing tree neighborhood
while keeping np well above the printed cutoff. -/
def nodes (m : ℕ) := m^(128*(m+1))

/-- Edge probability with expected degree scale m¹⁶. -/
def prob (m : ℕ) : unitInterval :=
  ⟨min 1 (degree m / nodes m),le_min zero_le_one (by unfold degree; positivity),
    min_le_left _ _⟩

/-- Vertex labels of a finite sample. -/
abbrev Site (m : ℕ) := Fin (nodes m)

/-- The graph still uses the actual independent edge measure. -/
abbrev Sample (m : ℕ) := SimpleGraph (Site m)

/-- Depth used in the single-edge deletion test. -/
def reach (m : ℕ) := 2*m+3

/-- Polynomial precision for degree errors and local recurrences. -/
def widthAt (m : ℕ) := small m^6

/-- Physical energy tolerance, before rescaling adjacency. -/
def resolution (m : ℕ) := small m^48

/-- Real expression for the order. -/
theorem nodes_real (m : ℕ) : (nodes m:ℝ) = (m:ℝ)^(128*(m+1)) := by
  rw [nodes,Nat.cast_pow]

/-- A nonzero order has vertices. -/
theorem nodes_pos (hm : 0 < m) : 0 < nodes m := by unfold nodes; positivity

/-- The orders diverge. -/
theorem nodes_limit : Tendsto nodes atTop atTop :=
  tendsto_atTop_mono (fun m => Nat.le_self_pow (by omega : 128*(m+1) ≠ 0) m) tendsto_id

/-- The square-root order is a power with no rounding error. -/
theorem nodes_root (m : ℕ) : Real.sqrt (nodes m) = (m:ℝ)^(64*(m+1)) := by
  rw [nodes_real,show 128*(m+1) = 64*(m+1)*2 by omega,pow_mul,Real.sqrt_sq (by positivity)]

/-- Positive edge probability and exact degree law at positive sizes. -/
theorem prob_eq (hm : 0 < m) : (prob m:ℝ) = degree m/nodes m := by
  have hn := nodes_pos hm
  refine min_eq_right ((div_le_one (by positivity : (0:ℝ)<nodes m)).mpr ?_)
  rw [degree,nodes_real]
  exact pow_le_pow_right₀ (by exact_mod_cast hm) (by omega)

/-- Exact np in the family. -/
theorem density_scale (hm : 0 < m) : scale (nodes m) (prob m) = degree m := by
  have hn := nodes_pos hm
  rw [scale,prob_eq hm,mul_div_cancel₀ _ (by positivity)]

/-- The small edge probability is bounded by a half. -/
theorem prob_half (hm : 2 ≤ m) : (prob m:ℝ) ≤ 1/2 := by
  have hp : 0 < m := by omega
  have hd := degree_pos hp
  have hu : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h : degree m*(m:ℝ) ≤ nodes m := by
    rw [degree,nodes_real,← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have hn := nodes_pos hp
  rw [prob_eq hp,div_le_iff₀ (by positivity)]
  nlinarith

/-- After multiplying by the square-root time scale, the energy
window is unbounded. -/
theorem scaled_resolution :
    Tendsto (fun m => resolution m * Real.sqrt (nodes m)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  rw [resolution,small_pow,nodes_root,one_div,le_inv_mul_iff₀ (by positivity),← pow_succ]
  exact pow_le_pow_right₀ hp (by omega)

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
