/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ReturnState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparison of an arbitrary initial state with the uniform search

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

variable {l i j : V} {D : Finset V}

/-- The reverse-time state from the marked vertex stays close to the
span of that vertex and the initial principal approximation. -/
theorem NearProjector.return_span (h : NearProjector H s b) (hw : ‖w‖ = 1)
    (he : ‖⟪s,w⟫_ℂ‖ ≤ ε) (a t : ℝ) :
    let z := walk (plusOracle H a w) t w
    ‖z - (((a:ℂ)*⟪s,z⟫_ℂ) • s + ⟪w,z⟫_ℂ • w)‖ ≤ |a| * (2*b+ε) := by
  let z := walk (plusOracle H a w) t w
  have hz : ‖z‖ = 1 := (walk_norm (oracle_hermitian h.1 _ _) _ _).trans hw
  have hu : ‖op H z - ⟪s,z⟫_ℂ • s‖ ≤ b := by simpa [hz] using h.2.2.2 z
  have hf : ‖op (plusOracle H a w) z-z‖ = |a| * ‖op H w‖ := by
    simpa only [shifted_eval,Complex.ofReal_one,one_smul] using reverse_energy h.1 hw a t
  dsimp only
  refine (norm_sub_le_norm_sub_add_norm_sub _ (op (plusOracle H a w) z) _).trans ?_
  rw [norm_sub_rev _ (op (plusOracle H a w) z),hf]
  change _ + ‖op (plusOracle H a w) z - (((a:ℂ)*⟪s,z⟫_ℂ) • s + ⟪w,z⟫_ℂ • w)‖ ≤ _
  rw [apply_plus,← smul_smul,add_sub_add_right_eq_sub,← smul_sub,scale_norm]
  linarith [mul_le_mul_of_nonneg_left (h.at_mark hw he) (abs_nonneg a),
    mul_le_mul_of_nonneg_left hu (abs_nonneg a)]

/-- No dependence of the start on the spectral basis is assumed.
The extra cost beyond starting at s is a single initial coordinate
plus terms controlled by the ratio between rate and spectral width. -/
theorem NearProjector.blind (h : NearProjector H s b) (hw : ‖w‖ = 1)
    (hx : ‖x‖ = 1) (he : ‖⟪s,w⟫_ℂ‖ ≤ ε) (a t : ℝ) :
    ‖⟪w,walk (plusOracle H a w) t x⟫_ℂ‖ ≤
      ‖⟪w,walk (plusOracle H a w) t s⟫_ℂ‖ + ‖⟪w,x⟫_ℂ‖ + ε + 2*(|a| * (2*b+ε)) := by
  have hh := oracle_hermitian h.1 a w
  let z := walk (plusOracle H a w) (-t) w
  have hq : ‖⟪w,z⟫_ℂ‖ ≤ 1 := (norm_inner_le_norm (𝕜 := ℂ) w z).trans_eq (by
    rw [show ‖z‖ = 1 from (walk_norm hh _ w).trans hw,hw,mul_one])
  rw [backwards hh w x,backwards hh w s]
  exact (controlled_span h.2.1 hx hq (h.return_span hw he a (-t))).trans
    (by gcongr)

/-- Observed probability from a freely chosen common vector. -/
def fromInput (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (γ t : ℝ)
    (x : EuclideanSpace ℂ V) := ‖walk (graphWalk G i γ) t x i‖^2

/-- The exact convention connecting a dimensionless rate a to a
physical rate a/d and the sign of time. -/
theorem fromInput_eq (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (a d t : ℝ)
    (x : EuclideanSpace ℂ V) :
    fromInput G i (a/d) t x =
      ‖⟪ket i,walk (plusOracle (scaledGraph G d) a (ket i)) (-t) x⟫_ℂ‖^2 := by
  rw [fromInput,graphWalk_eq,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,
    reverse_clock,read_ket]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
