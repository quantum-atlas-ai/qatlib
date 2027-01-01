/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Gates
public import Qatlib.Papers.QAOAOrig14.MainResults.Optimization.Maximum

@[expose] public section

/-!
# Finite schedules for the original angle box

Use equally spaced left endpoints for the time-dependent evolution.
The sum of the physical angles is exactly the chosen runtime.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {p : ℕ}

open Optimization

/-- The original chronological circuit can also be split at its last layer. -/
theorem circuit_last (c : (V → Bool) → ℝ) (β γ : Fin (p+1) → ℝ) :
    circuit (p+1) β γ c =
      step (β (Fin.last p)) (γ (Fin.last p)) c *
      circuit p (fun i => β i.castSucc) (fun i => γ i.castSucc) c := by
  induction p with
  | zero => simp [circuit]
  | succ p ih =>
    rw [circuit,ih,Matrix.mul_assoc]
    rfl

/-- Angles for k consecutive steps starting at time zero and with spacing h. -/
def mesh (τ h : ℝ) (k : ℕ) : Angles k :=
  (fun i => τ * (1 - (i : ℝ)*h) * h,fun i => τ * ((i : ℝ)*h) * h)

/-- The actual gate sequence implements the full prefix of the product formula. -/
theorem mesh_program (c : (V → Bool) → ℝ) (τ h : ℝ) (k : ℕ) :
    op (circuit k (mesh τ h k).1 (mesh τ h k).2 c) =
      pulses (op (mixer V)) (op (driver c)) τ h k := by
  induction k with
  | zero => exact map_one (toEuclideanCLM (𝕜 := ℂ) (n := V → Bool))
  | succ k ih =>
    rw [circuit_last,pulses,split_op,← ih]
    exact map_mul (toEuclideanCLM (𝕜 := ℂ) (n := V → Bool)) _ _

/-- The full p-layer schedule at runtime τ. -/
def angles (τ : ℝ) (p : ℕ) := mesh τ (p : ℝ)⁻¹ p

/-- The two angles in a layer partition one time step. -/
theorem layer_time (τ : ℝ) (i : Fin p) :
    (angles τ p).1 i + (angles τ p).2 i = τ * (p : ℝ)⁻¹ := by
  unfold angles mesh
  dsimp
  ring

/-- The total time of the approximating circuit is the desired runtime. -/
theorem total_time (τ : ℝ) (hp : 0 < p) :
    ∑ i : Fin p, ((angles τ p).1 i + (angles τ p).2 i) = τ := by
  simp only [layer_time,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_left_comm,mesh_end hp,mul_one]

/-- When one time step is at most π, all angles are in the allowed box. -/
theorem angles_in_box {τ : ℝ} (hτ : 0 ≤ τ) (h : τ * (p : ℝ)⁻¹ ≤ Real.pi) :
    angles τ p ∈ box p := by
  have pair (i : Fin p) : 0 ≤ (angles τ p).1 i ∧ 0 ≤ (angles τ p).2 i := by
    have hi : (i : ℝ) * (p : ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (by exact_mod_cast (Fin.pos i))).mpr (by exact_mod_cast i.isLt.le)
    exact ⟨mul_nonneg (mul_nonneg hτ (sub_nonneg.mpr hi)) (by positivity),
      by simp only [angles,mesh]; positivity⟩
  refine ⟨⟨fun i => (pair i).1,fun i => (pair i).2⟩,fun i => ?_,fun i => ?_⟩
  · exact (le_add_of_nonneg_right (pair i).2).trans ((layer_time τ i).le.trans h)
  · exact (le_add_of_nonneg_left (pair i).1).trans
      ((layer_time τ i).le.trans (h.trans (by linarith [Real.pi_pos])))

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
