/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.FirstLift
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From measured entries to the detuned plane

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

/-- Half-gap from the measured coupling and the half-detuning. -/
def halfGap (g c : ℝ) := Real.sqrt (c^2+g^2)

/-- Measured entries of the perturbation in an orthonormal pair.
The diagonal of the first entry vanishes on a loopless graph. -/
structure CompressionData (H : Matrix V V ℂ) (w u : EuclideanSpace ℂ V) (g c b : ℝ) :
    Prop where
  /-- Hermitian perturbation. -/
  hermitian : H.IsHermitian
  /-- Nonnegative operator error bound. -/
  nonneg : 0 ≤ b
  /-- Uniform action bound. -/
  error : ∀ x, ‖op H x‖ ≤ b*‖x‖
  /-- Marked state normalization. -/
  left : ‖w‖ = 1
  /-- Unmarked direction normalization. -/
  right : ‖u‖ = 1
  /-- Orthogonality of the two directions. -/
  off : ⟪w,u⟫_ℂ = 0
  /-- Zero self-edge. -/
  loop : ⟪w,op H w⟫_ℂ = 0
  /-- Coupling measured from the full operator. -/
  cross : ⟪w,op H u⟫_ℂ = (g:ℂ)
  /-- Signed diagonal entry after removing the unit projector. -/
  detune : ⟪u,op H u⟫_ℂ = ((-2*c:ℝ):ℂ)

/-- The unperturbed two-site eigenspace projector. -/
def twoPlane (w u : EuclideanSpace ℂ V) := target w + target u

/-- Its action, used for both the compression and trial vectors. -/
theorem twoPlane_eval (w u x : EuclideanSpace ℂ V) :
    op (twoPlane w u) x = ⟪w,x⟫_ℂ • w + ⟪u,x⟫_ℂ • u := by
  rw [twoPlane,map_add,_root_.add_apply,apply_target,apply_target]

/-- The two basis vectors are fixed by this projector. -/
theorem CompressionData.fixed (h : CompressionData H w u g c b) :
    op (twoPlane w u) w = w ∧ op (twoPlane w u) u = u := by
  have hu : ⟪u,w⟫_ℂ = 0 := by rw [← inner_conj_symm,h.off,map_zero]
  rw [twoPlane_eval,twoPlane_eval,unit_inner h.left,unit_inner h.right,hu,h.off,
    zero_smul,zero_smul,one_smul,one_smul,zero_add,add_zero]
  exact ⟨rfl,rfl⟩

/-- Centered compression in the exact measured parameters. -/
theorem CompressionData.columns (h : CompressionData H w u g c b) :
    TwoColumns (compressed (twoPlane w u) H c) w u g c := by
  have he := reflect_real h.hermitian h.cross
  constructor
  · rw [compressed_eval,twoPlane_eval,he,h.loop,zero_smul,zero_add]
    module
  rw [compressed_eval,twoPlane_eval,h.cross,h.detune]
  push_cast
  module

/-- Each entry of a unit-vector compression is bounded by the full
operator norm budget. -/
theorem CompressionData.entry (h : CompressionData H w u g c b) (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) (he : ⟪x,op H y⟫_ℂ = (a:ℂ)) : |a| ≤ b := by
  have hu := norm_inner_le_norm (𝕜 := ℂ) x (op H y)
  rw [he,hx,one_mul,Complex.norm_real,Real.norm_eq_abs] at hu
  simpa [hy] using hu.trans (h.error y)

/-- The measured center and half-gap obey the bounds needed for the
second-order residual. -/
theorem CompressionData.first (h : CompressionData H w u g c b) :
    FirstOrder (twoPlane w u) H c (halfGap g c) b := by
  have hg := h.entry h.left h.right h.cross
  have hc : |c| ≤ b := by
    have hu := h.entry h.right h.right h.detune
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at hu
    linarith [h.nonneg]
  have hb := h.nonneg
  refine ⟨(((target_hermitian _).add (target_hermitian _)).add h.hermitian).neg,
    hb,h.error,hc,?_⟩
  have hv := pow_le_pow_left₀ (abs_nonneg _) hg 2
  have hu := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at hv hu
  rw [halfGap,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith⟩

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
