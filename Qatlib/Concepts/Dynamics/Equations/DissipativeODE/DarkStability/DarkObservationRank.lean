/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Equations.DissipativeODE.DarkStability.DarkSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

/-!
# Stabilization of finite dark observations

The vectors invisible to the first powers of the Hamiltonian form a decreasing
sequence of subspaces. A stationary step yields the maximal invariant dark
space. The dimension of the loss kernel bounds the number of steps needed to
test exponential stability.
-/

public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Concepts.DissipativeODE.DarkStability

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Observe the first p Hamiltonian powers, with zero observations allowing
the whole space. -/
def truncatedDarkSpace (H L : Matrix n n ℂ) (p : ℕ) : Submodule ℂ (n → ℂ) :=
  ⨅ k : Fin p, LinearMap.ker (L * H ^ (k : ℕ)).mulVecLin

/-- Membership is annihilation of each of the p finite observations. -/
theorem mem_truncatedDarkSpace {H L : Matrix n n ℂ} {p : ℕ} {v : n → ℂ} :
    v ∈ truncatedDarkSpace H L p ↔ ∀ k < p, L *ᵥ (H ^ k *ᵥ v) = 0 := by
  simp only [truncatedDarkSpace, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    ← Matrix.mulVec_mulVec]
  exact ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k k.isLt⟩

/-- Additional observations can only shrink the surviving subspace. -/
theorem truncatedDarkSpace_antitone (H L : Matrix n n ℂ) :
    Antitone (truncatedDarkSpace H L) := by
  intro p q hpq v hv
  exact mem_truncatedDarkSpace.mpr (fun k hk =>
    mem_truncatedDarkSpace.mp hv k (lt_of_lt_of_le hk hpq))

/-- A vector in the maximal dark space passes every finite observation test. -/
private theorem dark_le_truncated (H L : Matrix n n ℂ) (p : ℕ) :
    darkSpace H L ≤ truncatedDarkSpace H L p := by
  intro v hv
  apply mem_truncatedDarkSpace.mpr
  have hm (k : ℕ) : H ^ k *ᵥ v ∈ darkSpace H L := by
    induction k with
    | zero => simpa only [pow_zero, Matrix.one_mulVec] using hv
    | succ k ih =>
      simpa only [pow_succ', ← Matrix.mulVec_mulVec] using mulVec_mem_darkSpace ih
  intro k _
  exact (darkSpace_isGreatest H L).1.1 (hm k)

/-- Once successive observation kernels agree, the earlier kernel is
already the largest invariant loss-free space. -/
theorem truncatedDarkSpace_eq_of_stationary (H L : Matrix n n ℂ) (p : ℕ)
    (h : truncatedDarkSpace H L p = truncatedDarkSpace H L (p + 1)) :
    truncatedDarkSpace H L p = darkSpace H L := by
  apply le_antisymm _ (dark_le_truncated H L p)
  apply (darkSpace_isGreatest H L).2
  constructor
  · intro v hv
    have hm := mem_truncatedDarkSpace.mp (h ▸ hv) 0 (Nat.zero_lt_succ p)
    simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply, pow_zero, Matrix.one_mulVec] using hm
  · intro v hv
    have hp := mem_truncatedDarkSpace.mp (h ▸ hv)
    apply mem_truncatedDarkSpace.mpr
    intro k hk
    rw [Matrix.mulVec_mulVec v (H ^ k) H, ← pow_succ]
    exact hp (k + 1) (Nat.succ_lt_succ hk)

/-- The dimension still above the dark subspace bounds the number of
additional observations required at any starting depth. -/
theorem truncatedDarkSpace_reaches (H L : Matrix n n ℂ) (p m : ℕ)
    (h : Module.finrank ℂ (truncatedDarkSpace H L p) ≤ Module.finrank ℂ (darkSpace H L) + m) :
    truncatedDarkSpace H L (p + m) = darkSpace H L := by
  induction m generalizing p with
  | zero =>
    simp only [Nat.add_zero] at h ⊢
    exact (Submodule.eq_of_le_of_finrank_le (dark_le_truncated H L p) h).symm
  | succ m ih =>
    by_cases he : truncatedDarkSpace H L p = darkSpace H L
    · apply le_antisymm _ (dark_le_truncated H L _)
      rw [← he]
      exact truncatedDarkSpace_antitone H L (by omega)
    · have hle : truncatedDarkSpace H L (p + 1) ≤ truncatedDarkSpace H L p :=
        truncatedDarkSpace_antitone H L (by omega)
      have hne : truncatedDarkSpace H L (p + 1) ≠ truncatedDarkSpace H L p :=
        fun hf => he (truncatedDarkSpace_eq_of_stationary H L p hf.symm)
      have hdim := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
      have hfinal := ih (p + 1) (by omega)
      simpa only [show p + 1 + m = p + (m + 1) by omega, Nat.succ_eq_add_one] using hfinal

/-- With one observation the invisible space is the kernel of the loss matrix. -/
private theorem truncatedDarkSpace_one (H L : Matrix n n ℂ) :
    truncatedDarkSpace H L 1 = LinearMap.ker L.mulVecLin := by
  ext v
  rw [mem_truncatedDarkSpace, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hv
    simpa only [pow_zero, Matrix.one_mulVec] using hv 0 (by decide)
  · intro hv k hk
    have hzero : k = 0 := by omega
    simpa only [hzero, pow_zero, Matrix.one_mulVec] using hv

/-- After the direct observation the search depth can be bounded by the
kernel's actual dimension minus the surviving dark dimension. -/
theorem truncatedDarkSpace_at_loss_kernel_rank (H L : Matrix n n ℂ) :
    truncatedDarkSpace H L
      (1 + (Module.finrank ℂ (LinearMap.ker L.mulVecLin) - Module.finrank ℂ (darkSpace H L))) =
      darkSpace H L := by
  apply truncatedDarkSpace_reaches
  rw [truncatedDarkSpace_one]
  omega

/-- For a Hermitian Hamiltonian and positive loss the actual evolution
is exponentially stable exactly when the loss-kernel-rank observation is zero. -/
theorem exponentiallyStable_iff_loss_kernel_rank (H L : Matrix n n ℂ)
    (hH : H.IsHermitian) (hL : L.PosSemidef) :
    DissipativeExponentialDecay H L ↔
      truncatedDarkSpace H L (1 + Module.finrank ℂ (LinearMap.ker L.mulVecLin)) = ⊥ := by
  rw [exponentiallyStable_iff_darkSpace_eq_bot H L hH hL]
  constructor
  · intro h
    have hzero : Module.finrank ℂ (darkSpace H L) = 0 := by rw [h, finrank_bot]
    simpa only [h, hzero, Nat.sub_zero] using truncatedDarkSpace_at_loss_kernel_rank H L
  · intro h
    have hb := dark_le_truncated H L (1 + Module.finrank ℂ (LinearMap.ker L.mulVecLin))
    rw [h] at hb
    exact le_bot_iff.mp hb

end Qatlib.Concepts.DissipativeODE.DarkStability
