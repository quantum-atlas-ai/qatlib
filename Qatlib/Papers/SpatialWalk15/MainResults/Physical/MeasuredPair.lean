/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CompressionData
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Measured two-level predictions and error bounds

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

open Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical (move stay)

variable {g r : ℝ}

/-- Half-gap identity for the measured parameters. -/
theorem halfGap_sq (g c : ℝ) : halfGap g c ^ 2 = c^2+g^2 :=
  Real.sq_sqrt (by positivity)

/-- A nonzero coupling forces a positive splitting in the compression. -/
theorem halfGap_pos (hg : 0 < g) (c : ℝ) : 0 < halfGap g c := by
  unfold halfGap
  positivity

/-- A normalized real combination in the measured plane. -/
theorem CompressionData.unit_plane (h : CompressionData H w u g c b)
    (he : a^2+d^2 = 1) : ‖plane w u a d‖ = 1 := by
  rw [plane_norm h.left h.right h.off,he,Real.sqrt_one]

/-- All real combinations remain fixed under the unperturbed projector. -/
theorem CompressionData.keep (h : CompressionData H w u g c b) (a d : ℝ) :
    op (twoPlane w u) (plane w u a d) = plane w u a d := by
  rw [plane,map_add,map_smul,map_smul,h.fixed.1,h.fixed.2]

/-- Normalize a nonzero eigenvector in the plane and transport the
eigenpair to the actual operator. -/
theorem FirstOrder.normalized [Nonempty V] (h : FirstOrder A H c a b)
    (hx : op A x = x) (hp : 0 < ‖x‖) (he : op (compressed A H c) x = (a:ℂ) • x)
    (hb : b ≤ 1/2) : LevelWithin (-(A+H)) (-1+c+a) (8*b^2) := by
  apply h.lift (x := direction x) _ _ _ hb
  · rw [direction,map_smul,hx]
  · rw [direction,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      inv_mul_cancel₀ hp.ne']
  rw [direction,map_smul,he,smul_comm]

/-- Both measured levels are within quadratic distance of the actual
spectrum. If the two allowed intervals overlap, the witnesses can agree. -/
theorem CompressionData.levels [Nonempty V] (h : CompressionData H w u g c b)
    (hg : 0 < g) (hb : b ≤ 1/2) :
    LevelWithin (-(twoPlane w u + H)) (-1+c-halfGap g c) (8*b^2) ∧
    LevelWithin (-(twoPlane w u + H)) (-1+c+halfGap g c) (8*b^2) := by
  rw [sub_eq_add_neg _ (halfGap g c)]
  constructor
  · refine h.first.reverse.normalized (h.keep _ _) ?_ (h.columns.lower (halfGap_sq g c)) hb
    rw [plane_norm h.left h.right h.off]
    positivity
  refine h.first.normalized (h.keep _ _) ?_ (h.columns.upper (halfGap_sq g c)) hb
  rw [plane_norm h.left h.right h.off]
  positivity

/-- Unit exchange partner determined by the measured detuning. -/
def companion (w u : EuclideanSpace ℂ V) (g c : ℝ) :=
  plane w u (g/halfGap g c) (-c/halfGap g c)

/-- Verification of the two exchange equations, allowing nonzero
overlap between the input and the partner. -/
theorem CompressionData.swing (h : CompressionData H w u g c b) (hg : 0 < g) :
    Swing (compressed (twoPlane w u) H c) u (companion w u g c) (halfGap g c) := by
  have hr := halfGap_pos hg c
  have he := swing_of_square hr (h.columns.square (halfGap_sq g c))
  have hu : companion w u g c =
      -((halfGap g c:ℂ)⁻¹) • op (compressed (twoPlane w u) H c) u := by
    rw [companion,plane,h.columns.2]
    push_cast
    module
  rw [hu]
  exact he

/-- The second-order estimate is integrated over the requested time,
including the error from the input state. -/
theorem CompressionData.curve (h : CompressionData H w u g c b) (hg : 0 < g)
    (hs : ‖s‖ = 1) (hu : ‖s-u‖ ≤ ε) (ht : 0 ≤ t) :
    |‖⟪w,walk (-(twoPlane w u+H)) t s⟫_ℂ‖^2 -
      (g/halfGap g c)^2*Real.sin (halfGap g c*t)^2| ≤
      2*(ε+3*b+8*t*b^2) := by
  have hr := halfGap_pos hg c
  refine h.first.weight h.fixed.2 (h.keep _ _) h.right ?_ (h.swing hg) hu ht hs h.left h.off ?_
  · apply h.unit_plane
    rw [div_pow,div_pow,neg_sq,← add_div,add_comm,← halfGap_sq,div_self (by positivity)]
  rw [plane,inner_add_right,inner_smul_right,inner_smul_right,
    unit_inner h.left,h.off,mul_zero,mul_one,add_zero]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
