/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Number-state energy for every even polynomial degree
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


/-- The number vector of index m, with support of size one. -/
def ket (m : ℕ) : core :=
  ⟨lp.single 2 m (1 : ℂ),m+1,fun i hi => lp.single_apply_ne 2 _ _ (by omega)⟩

/-- Each number input is normalized. -/
theorem ket_norm (m : ℕ) : ‖(ket m : State)‖ = 1 := by
  simp [ket,lp.norm_single (by norm_num : (0 : ENNReal) < 2)]

/-- The mth number vector has no occupation beyond m. -/
theorem ket_low (m : ℕ) : Low (m+1) (ket m : State) :=
  fun _ hi => lp.single_apply_ne 2 _ _ (by omega)

/-- Powers on the common polynomial domain agree with cutoff
matrix powers at any sufficiently large dimension. -/
theorem Local.core_power {X : Family} (h : Local 1 X) {m D : ℕ} {v : core}
    (hv : Low m (v:State)) (n : ℕ) (hd : m+n ≤ D) :
    ((h.operator^n) v : State) = lift ((X D)^n) v := by
  induction n with
  | zero => rw [pow_zero,pow_zero,lift_one,hv.pad_cut hd]; rfl
  | succ n ih =>
    have hn : m+n ≤ D := by omega
    have hl : Low (m+n) ((h.operator^n) v : State) := by
      rw [ih hn]
      simpa only [one_mul] using Local.low (Local.pow h n) hv (D := D) (by omega)
    rw [pow_succ',pow_succ',Module.End.mul_apply,h.operator_eq _ hl hd,ih hn,lift_mul]

/-- A degree-k power on the number input has its energy estimate at
dimension m+1+k. Only one new level per factor is required. -/
theorem coordinate_power {X : Family} (h : Local 1 X)
    (hx : ∀ D, ‖X D‖ ≤ 2*‖oscillatorLowering D‖)
    {c : ℂ} (hc : ‖c‖ ≤ 1) (m k : ℕ) (hk : 0 < k) :
    ‖(((c • h.operator)^k) (ket m) : State)‖^2 ≤
      (4*(((m+1+k:ℕ):ℝ)))^k := by
  let D := m+1+k
  have he : ‖cut D (ket m)‖ ≤ 1 := (norm_cut _ _).trans_eq (ket_norm m)
  have h1 : ‖(h.operator^k) (ket m)‖ ≤ (2 * ‖oscillatorLowering D‖)^k := by
    change ‖((h.operator^k) (ket m):State)‖ ≤ _
    rw [h.core_power (ket_low m) k (D := D) le_rfl,norm_lift]
    exact (norm_state _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) he).trans
      ((norm_pow_le' _ hk).trans (pow_le_pow_left₀ (norm_nonneg _) (hx D) k)))
  rw [smul_pow,LinearMap.smul_apply,Submodule.coe_smul_of_tower,norm_smul,norm_pow]
  refine (pow_le_pow_left₀ (by positivity)
    ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hc)).trans h1) 2).trans ?_
  rw [← pow_mul,Nat.mul_comm k 2,pow_mul,mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [lower_norm D]

/-- A uniform polynomial-in-m energy bound for the number state
of the Hamiltonian with even degree q=2k. -/
theorem ket_energy {k : ℕ} (hk : 0 < k) (m : ℕ) :
    pairing (ket m) (hamiltonian k (ket m)) ≤
      (4*((k:ℝ)+1))^k * ((m:ℝ)+1)^k := by
  have hs : ‖(Real.sqrt 2 : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
  have ht : ‖Complex.I*(Real.sqrt 2 : ℂ)⁻¹‖ ≤ 1 := by rw [norm_mul,Complex.norm_I,one_mul]; exact hs
  have h1 := coordinate_power local_plus plus_norm hs m k hk
  have h2 := coordinate_power local_minus minus_norm ht m 1 (by decide)
  rw [pow_one,pow_one] at h2
  let A := 4*((k:ℝ)+1)*((m:ℝ)+1)
  have hg : 4*((m+1+k:ℕ):ℝ) ≤ A := by unfold A; push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  have hq : 4*((m+1+1:ℕ):ℝ) ≤ A :=
    le_trans (by gcongr; omega) hg
  have hc : 1 ≤ A := by linarith [show 0 ≤ (m:ℝ) by positivity,
    show 4*((m+1+1:ℕ):ℝ) = 4*((m:ℝ)+1+1) by push_cast; rfl]
  have h3 : ‖(momentum (ket m) : State)‖^2 ≤ A^k := h2.trans (hq.trans (le_self_pow₀ hc hk.ne'))
  have h4 : ‖((position^k) (ket m) : State)‖^2 ≤ A^k :=
    h1.trans (pow_le_pow_left₀ (by positivity) hg _)
  rw [← mul_pow]
  change _ ≤ A^k
  linarith [energy_eq k (ket m)]

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
