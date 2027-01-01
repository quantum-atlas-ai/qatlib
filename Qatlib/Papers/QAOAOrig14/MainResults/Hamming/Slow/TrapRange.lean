/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapGap
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeInitial
public import Qatlib.Papers.AdiabVsAnn02.MainResults.CubicBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Operator norms for the auxiliary evolution
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s : ℝ}

/-- Hilbert space of the permutation-invariant sector. -/
abbrev Sector (n : ℕ) := EuclideanSpace ℂ (Fin (n+1))

/-- Bounded operators on the invariant sector. -/
abbrev Op (n : ℕ) := Sector n →L[ℂ] Sector n

/-- The original interpolating Hamiltonian in the symmetric sector. -/
def actual (n : ℕ) (s : ℝ) : Op n := lift (symH 3 n s)

/-- The corresponding right-well operator. -/
def aux (n : ℕ) (s : ℝ) : Op n := lift (well n s)

/-- Slope of the unrescaled auxiliary operator. -/
def velocity (n : ℕ) : Op n := lift (rightCost n)-lift (spinH0 n)

/-- All individual diagonal costs in the auxiliary problem are
nonnegative and have a uniform cubic upper bound. -/
theorem site_range (hn : 4 ≤ n) (i : Fin (n+1)) :
    cost13 3 n i.val+penalty n i.val ∈ Icc (0:ℝ) (6*(n:ℝ)^3) := by
  have hw : i.val ≤ n := by omega
  have hc := cubic_lower hn (le_refl 3) hw
  have hu := cubic_upper 3 hw
  rw [Nat.cast_ofNat] at hu
  have hx : (i.val:ℝ) ≤ n := by exact_mod_cast hw
  exact ⟨add_nonneg (le_trans (by positivity) hc) (penalty_bounds _ _).1,by
    linarith only [hu,(penalty_bounds n i.val).2,mul_le_mul_of_nonneg_left hx (sq_nonneg (n:ℝ))]⟩

/-- Real quadratic-form bounds on the terminal auxiliary cost. -/
theorem cost_range (hn : 4 ≤ n) (v : Fin (n+1) → ℝ) (hv : ∑ i, v i^2 = 1) :
    mean v (rightCost n) ∈ Icc (0:ℝ) (6*(n:ℝ)^3) := by
  rw [rightCost,mean_diag]
  refine ⟨sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (site_range hn i).1,?_⟩
  apply (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (site_range hn i).2
    (sq_nonneg (v i)))).trans_eq
  rw [← sum_mul,hv,one_mul]

/-- The corrected driver has norm at most n cubed in the original units. -/
theorem start_range (hn : 4 ≤ n) (v : Fin (n+1) → ℝ) (hv : ∑ i, v i^2 = 1) :
    mean v (spinH0 n) ∈ Icc (0:ℝ) ((n:ℝ)^3) := by
  have he := QuantumSpike.driver_range v hv
  have hc : (Nat.choose (n-1) 2:ℝ) ≤ (n:ℝ)^2 := by
    rw [Nat.cast_choose_two ℝ,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    nlinarith [show (4:ℝ) ≤ n by exact_mod_cast hn]
  rw [spinH0,mean_smul]
  exact ⟨mul_nonneg (by positivity) he.1,(mul_le_mul hc he.2 he.1 (sq_nonneg _)).trans_eq
    (by ring)⟩

/-- A cubic operator norm controls the slope. -/
theorem velocity_bound (hn : 4 ≤ n) : ‖velocity n‖ ≤ 7*(n:ℝ)^3 := by
  unfold velocity
  apply (norm_sub_le _ _).trans
  linarith only [norm_bound (rightCost_self n) (by positivity) (cost_range hn),
    norm_bound (spinH0_isHermitian n) (by positivity) (start_range hn)]

/-- The entire auxiliary spectrum stays between zero and six times
the cube of the system size. -/
theorem aux_range (hn : 4 ≤ n) (hs : s ∈ Icc (0:ℝ) 1) {x : ℝ}
    (hx : x ∈ spectrum ℝ (aux n s)) : x ∈ Icc (0:ℝ) (6*(n:ℝ)^3) := by
  apply spectral_box (well_self n s) _ hx
  intro v hv
  have hi := start_range hn v hv
  have hf := cost_range hn v hv
  have h := sub_nonneg.mpr hs.2
  rw [well,mean_add,mean_smul,mean_smul]
  refine ⟨add_nonneg (mul_nonneg h hi.1) (mul_nonneg hs.1 hf.1),?_⟩
  linarith only [mul_le_mul_of_nonneg_left hi.2 h,mul_le_mul_of_nonneg_left hf.2 hs.1,
    mul_nonneg h (show 0 ≤ (n:ℝ)^3 by positivity)]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
