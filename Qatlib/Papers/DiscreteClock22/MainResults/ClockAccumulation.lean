/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.ClockStep
public import Qatlib.Papers.DiscreteClock22.MainResults.ClockWindow
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Accumulated error of the discrete-clock split evolution

For [DiscreteClock22], Theorem 8, the perturbed sector evolution is
followed by a unitary clock gate. Comparing the resulting joint state
with the next Gaussian window separates the two errors. Unitarity
accumulates the one-step estimates by addition along the physical word.
-/

set_option autoImplicit false

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.QuditTeleport.TeleportCore
open scoped BigOperators Matrix.Norms.L2Operator

namespace Qatlib.Papers.DiscreteClock22.MainResults

private theorem dist_gate {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) (u v : QState I) :
    dist (toEuclidean_fromVec (U *ᵥ u)) (toEuclidean_fromVec (U *ᵥ v)) =
      dist (toEuclidean_fromVec u) (toEuclidean_fromVec v) := by
  simp only [dist_eq_norm]
  change ‖WithLp.toLp 2 (U *ᵥ u) - WithLp.toLp 2 (U *ᵥ v)‖ =
    ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖
  rw [← WithLp.toLp_sub, ← WithLp.toLp_sub, ← Matrix.mulVec_sub]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [show ∀ w : QState I, ‖WithLp.toLp 2 w‖ ^ 2 = ∑ i, Complex.normSq (w i) from
    fun w => by
      change ‖toEuclidean_fromVec w‖ ^ 2 = _
      simp only [norm_toEuclidean_fromVec_sq, Complex.normSq_eq_norm_sq]]
  exact sum_normSq_mulVec_of_mem_unitaryGroup hU _

variable {N : ℕ} [NeZero N] {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Grouping a joint state by its clock coordinates preserves its squared Euclidean norm. -/
theorem clock_joint_sq (u : QState (ι × ZMod N)) :
    ‖toEuclidean_fromVec u‖ ^ 2 = ‖clockState (fun j i => u (i, j))‖ ^ 2 := by
  rw [norm_toEuclidean_fromVec_sq, Fintype.sum_prod_type, PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (norm_toEuclidean_fromVec_sq (fun i => u (i, j))).symm

omit [DecidableEq ι] in
private theorem product_sq (ψ : QState ι) (w : QState (ZMod N)) :
    ‖toEuclidean_fromVec (TensorState ψ w)‖ ^ 2 =
      (∑ j, Complex.normSq (w j)) * ‖toEuclidean_fromVec ψ‖ ^ 2 := by
  simp only [norm_toEuclidean_fromVec_sq, Complex.normSq_eq_norm_sq, Fintype.sum_prod_type,
    TensorState, norm_mul, mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, mul_comm]

omit [DecidableEq ι] in
/-- Adding the normalized Gaussian clock register preserves the system input norm. -/
theorem clock_input_norm (ψ : QState ι) (δ σ : ℝ) (c : ZMod N) :
    ‖toEuclidean_fromVec (TensorState ψ (gaussState δ σ c))‖ = ‖toEuclidean_fromVec ψ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [product_sq, gauss_state_norm, one_mul]

/-- The sixth angular Fourier moment bounds the transport contribution to
the squared one-step clock error. -/
noncomputable def clockMoveError (δ σ : ℝ) (c : ZMod N) (m : ℤ) : ℝ :=
  ∑ k, (|(m : ℝ)| * |clockAngle k| ^ 3 / 6) ^ 2 *
    Complex.normSq (zmodQFT (gaussState δ σ c) k)

/-- The local sector error budget, using the window radius and the
mesh-independent Gaussian tail bound. -/
noncomputable def clockWindowError (τ δ σ C M : ℝ) (r : ℕ) : ℝ :=
  (|τ| * ((r : ℝ) * (C * δ))) ^ 2 +
    (6 * Real.exp (9 / 4) * Real.exp (-2 * ((δ / σ) * r) ^ 2)) * (|τ| * (2 * M)) ^ 2

/-- A unitary split step of the discretized Hamiltonian incurs at most the
sum of the Gaussian window and transport errors. Its ideal comparison is
the central system evolution and the Gaussian at the shifted grid center. -/
theorem clock_gauss_step (H : ZMod N → Matrix ι ι ℂ) (hH : ∀ j, (H j).IsHermitian)
    (τ : ℝ) (ψ : QState ι) {δ σ C M : ℝ} (c : ZMod N) (r : ℕ) (m : ℤ)
    (hδ : 0 < δ) (hσ : 0 < σ) (hlo : 2 ≤ σ / δ) (hhi : σ / δ ≤ (N : ℝ))
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hstep : ∀ j, ‖H (j + 1) - H j‖ ≤ C * δ) (hbound : ∀ j, ‖H j‖ ≤ M) :
    dist (toEuclidean_fromVec
      (clockStep H τ δ ((m : ℝ) * δ) *ᵥ TensorState ψ (gaussState δ σ c)))
      (toEuclidean_fromVec (TensorState (HamiltonianEvolution (H c) τ *ᵥ ψ)
        (gaussState δ σ (c + (m : ZMod N))))) ≤
      (Real.sqrt (clockWindowError τ δ σ C M r) + Real.sqrt (clockMoveError δ σ c m)) *
        ‖toEuclidean_fromVec ψ‖ := by
  let U := HamiltonianEvolution (H c) τ
  let V := clockFree (N := N) δ ((m : ℝ) * δ)
  let W := TensorGate (1 : Matrix ι ι ℂ) V
  let B := HamiltonianEvolution (Matrix.blockDiagonal H) τ
  let u := gaussState δ σ c
  let v := gaussState δ σ (c + (m : ZMod N))
  let a := toEuclidean_fromVec (W *ᵥ (B *ᵥ TensorState ψ u))
  let b := toEuclidean_fromVec (W *ᵥ TensorState (U *ᵥ ψ) u)
  let d := toEuclidean_fromVec (TensorState (U *ᵥ ψ) v)
  have hU := hamiltonianEvolution_unitary (hH c) τ
  have hW : W ∈ Matrix.unitaryGroup (ι × ZMod N) ℂ := by
    dsimp only [W, V]
    rw [clock_free_exp]
    exact tensorGate_unitary (Submonoid.one_mem _)
      (hamiltonianEvolution_unitary (clock_gen_herm δ) _)
  have hμ : 0 ≤ clockWindowError τ δ σ C M r := by unfold clockWindowError; positivity
  have hν : 0 ≤ clockMoveError δ σ c m := by
    unfold clockMoveError
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  have hnear : dist a b ≤ Real.sqrt (clockWindowError τ δ σ C M r) * ‖toEuclidean_fromVec ψ‖ := by
    dsimp only [a, b]
    rw [dist_gate W hW, dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hμ]
    change ‖WithLp.toLp 2 (B *ᵥ TensorState ψ u) -
      WithLp.toLp 2 (TensorState (U *ᵥ ψ) u)‖ ^ 2 ≤ _
    rw [← WithLp.toLp_sub]
    change ‖toEuclidean_fromVec (B *ᵥ TensorState ψ u - TensorState (U *ᵥ ψ) u)‖ ^ 2 ≤ _
    rw [clock_joint_sq]
    have hinput : TensorState ψ u = fun z => u z.2 * ψ z.1 := by
      funext z
      obtain ⟨i, j⟩ := z
      exact (tensorState_apply ψ u i j).trans (mul_comm _ _)
    rw [hinput]
    simpa only [B,U,u, Pi.sub_apply, tensorState_apply, mul_comm, clockWindowError,
      toEuclidean_fromVec] using
      clock_gauss_control H hH τ ψ c r hδ hσ hlo hhi hC hM hstep hbound
  have hfar : dist b d ≤ Real.sqrt (clockMoveError δ σ c m) * ‖toEuclidean_fromVec ψ‖ := by
    have hprod : W *ᵥ TensorState (U *ᵥ ψ) u = TensorState (U *ᵥ ψ) (V *ᵥ u) := by
      have h := applyGate_tensorGate (1 : Matrix ι ι ℂ) V (U *ᵥ ψ) u
      simpa only [ApplyGate, Matrix.one_mulVec] using h
    dsimp only [b, d]
    rw [hprod, dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hν]
    change ‖WithLp.toLp 2 (TensorState (U *ᵥ ψ) (V *ᵥ u)) -
      WithLp.toLp 2 (TensorState (U *ᵥ ψ) v)‖ ^ 2 ≤ _
    rw [← WithLp.toLp_sub]
    have hd : TensorState (U *ᵥ ψ) (V *ᵥ u) - TensorState (U *ᵥ ψ) v =
        TensorState (U *ᵥ ψ) (V *ᵥ u - v) := by
      funext z
      exact (mul_sub _ _ _).symm
    rw [hd]
    change ‖toEuclidean_fromVec (TensorState (U *ᵥ ψ) (V *ᵥ u - v))‖ ^ 2 ≤ _
    rw [product_sq, norm_toEuclidean_fromVec_sq, norm_toEuclidean_fromVec_sq]
    simp only [← Complex.normSq_eq_norm_sq]
    rw [sum_normSq_mulVec_of_mem_unitaryGroup hU]
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    simpa only [V,u,v,clock_free_run,Pi.sub_apply,clockMoveError] using gauss_move δ σ c m hδ.ne'
  change dist (toEuclidean_fromVec ((W * B) *ᵥ TensorState ψ u)) d ≤ _
  rw [← Matrix.mulVec_mulVec, add_mul]
  exact (dist_triangle a b d).trans (add_le_add hnear hfar)

/-- The center after taking the same signed clock step `j` times. -/
def clockCenter (c : ZMod N) (m : ℤ) (j : ℕ) : ZMod N := c + (j : ZMod N) * (m : ZMod N)

omit [NeZero N] in
private theorem center_succ (c : ZMod N) (m : ℤ) (j : ℕ) :
    clockCenter c m (j + 1) = clockCenter c m j + (m : ZMod N) := by
  simp only [clockCenter, Nat.cast_succ, add_mul, one_mul, add_assoc]

/-- The system evolution along the ideal sequence of grid centers,
with the Hamiltonian fixed at the center of each step. -/
noncomputable def clockIdeal (H : ZMod N → Matrix ι ι ℂ) (τ : ℝ)
    (c : ZMod N) (m : ℤ) (ψ : QState ι) : ℕ → QState ι
  | 0 => ψ
  | j + 1 => HamiltonianEvolution (H (clockCenter c m j)) τ *ᵥ clockIdeal H τ c m ψ j

omit [NeZero N] in
private theorem ideal_norm (H : ZMod N → Matrix ι ι ℂ) (hH : ∀ j, (H j).IsHermitian)
    (τ : ℝ) (c : ZMod N) (m : ℤ) (ψ : QState ι) (j : ℕ) :
    ‖toEuclidean_fromVec (clockIdeal H τ c m ψ j)‖ = ‖toEuclidean_fromVec ψ‖ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [clockIdeal]
    refine Eq.trans ?_ ih
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [norm_toEuclidean_fromVec_sq, ← Complex.normSq_eq_norm_sq]
    exact sum_normSq_mulVec_of_mem_unitaryGroup (hamiltonianEvolution_unitary (hH _) τ) _

/-- For the actual power of the split-step gate, Gaussian transport and
sector errors add over the trajectory of ideal clock centers. This is
the finite circuit-to-product-evolution comparison in Eq. (76) of
[DiscreteClock22]. -/
theorem clock_gauss_power (H : ZMod N → Matrix ι ι ℂ) (hH : ∀ j, (H j).IsHermitian)
    (τ : ℝ) (ψ : QState ι) {δ σ C M : ℝ} (c : ZMod N) (r : ℕ) (m : ℤ)
    (hδ : 0 < δ) (hσ : 0 < σ) (hlo : 2 ≤ σ / δ) (hhi : σ / δ ≤ (N : ℝ))
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hstep : ∀ j, ‖H (j + 1) - H j‖ ≤ C * δ) (hbound : ∀ j, ‖H j‖ ≤ M) (L : ℕ) :
    dist (toEuclidean_fromVec
      (clockStep H τ δ ((m : ℝ) * δ) ^ L *ᵥ TensorState ψ (gaussState δ σ c)))
      (toEuclidean_fromVec (TensorState (clockIdeal H τ c m ψ L)
        (gaussState δ σ (clockCenter c m L)))) ≤
      (∑ j ∈ Finset.range L, (Real.sqrt (clockWindowError τ δ σ C M r) +
        Real.sqrt (clockMoveError δ σ (clockCenter c m j) m))) *
        ‖toEuclidean_fromVec ψ‖ := by
  let A := clockStep H τ δ ((m : ℝ) * δ)
  let u := TensorState ψ (gaussState δ σ c)
  let ideal (j : ℕ) := TensorState (clockIdeal H τ c m ψ j) (gaussState δ σ (clockCenter c m j))
  let w (j : ℕ) := Real.sqrt (clockWindowError τ δ σ C M r) +
    Real.sqrt (clockMoveError δ σ (clockCenter c m j) m)
  change dist (toEuclidean_fromVec (A ^ L *ᵥ u)) (toEuclidean_fromVec (ideal L)) ≤
    (∑ j ∈ Finset.range L, w j) * ‖toEuclidean_fromVec ψ‖
  have hA : A ∈ Matrix.unitaryGroup (ι × ZMod N) ℂ := clock_step_unit H hH τ δ _
  induction L with
  | zero => simp [u, ideal, clockIdeal, clockCenter]
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, Finset.sum_range_succ, add_mul]
    have hloc := clock_gauss_step H hH τ (clockIdeal H τ c m ψ j) (clockCenter c m j) r m
      hδ hσ hlo hhi hC hM hstep hbound
    rw [ideal_norm H hH τ c m ψ j] at hloc
    have hnext : dist (toEuclidean_fromVec (A *ᵥ ideal j)) (toEuclidean_fromVec (ideal (j + 1))) ≤
        w j * ‖toEuclidean_fromVec ψ‖ := by
      simpa only [A, ideal, w, center_succ, clockIdeal] using hloc
    calc
      _ ≤ dist (toEuclidean_fromVec (A *ᵥ (A ^ j *ᵥ u)))
                (toEuclidean_fromVec (A *ᵥ ideal j)) +
          dist (toEuclidean_fromVec (A *ᵥ ideal j)) (toEuclidean_fromVec (ideal (j + 1))) :=
        dist_triangle _ _ _
      _ ≤ _ := by
        rw [dist_gate A hA]
        exact add_le_add ih hnext

end Qatlib.Papers.DiscreteClock22.MainResults
