/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All fixed-order polynomial moments on a harmonic energy cutoff
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {x p A B : Operator D} {q n m : ℕ}


variable {M : ℕ} {X P : Fin M → Operator D}

/-- Powers of the operator act on the same eigenvector,
with no finite-dimensional assumption. -/
theorem eigen_power {v : D} {c : ℂ} (h : A v = c • v) (j : ℕ) :
    (A^j) v = c^j • v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,ih,map_smul,h,← mul_smul,pow_succ]

/-- All powers of the harmonic oscillator energy are bounded
on the entire low subspace at its top eigenvalue. -/
theorem level_power {v : D} (h : Low X P m v) (hv : ‖v‖ ≤ 1)
    (i : Fin M) (j : ℕ) :
    ‖(twiceEnergy X P i ^ j) v‖ ≤ (2*(m:ℝ)+1)^j := by
  obtain ⟨l,e,a,ν,he,hν,hn,rfl⟩ := h
  let r := fun k => 2*(ν k i:ℝ)+1
  have hr (k) : r k ≤ 2*(m:ℝ)+1 := by
    unfold r
    gcongr
    exact hν _ _
  have hh : ∑ k, ‖a k‖^2 ≤ 1 := by
    rw [← expansion_norm he]
    exact pow_le_one₀ (norm_nonneg _) hv
  have ha : (twiceEnergy X P i ^ j) (∑ k, a k • e k) =
      ∑ k, (a k * ((r k:ℂ)^j)) • e k := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul,eigen_power (hn k i),← mul_smul]
  rw [ha,← sq_le_sq₀ (norm_nonneg _) (by positivity),expansion_norm he]
  calc
    _ ≤ ∑ k, ‖a k‖^2 * ((2*(m:ℝ)+1)^j)^2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hz : 0 ≤ r k := by unfold r; positivity
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hz,mul_pow]
      gcongr
      exact hr k
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (by positivity) hh

/-- Low normalized vectors and their subnormalized truncations.
The fourth power of the scale dominates the level cutoff. -/
def levels (X P : Fin M → Operator D) (s : ℝ) :=
  {v : D | ∃ m : ℕ, (m:ℝ) ≤ s^4 ∧ Low X P m v ∧ ‖v‖ ≤ 1}

/-- The oscillator moment tower on all low inputs carries
constants independent of the number of occupied levels. -/
theorem level_tower (X P : Fin M → Operator D) (i : Fin M) :
    Tower (levels X P) (energy (X i) (P i)) 0 1 := by
  intro j
  refine ⟨3^j,by positivity,?_⟩
  rintro s hs v ⟨m,hm,hl,hv⟩
  rw [mul_one,zero_add,pow_mul,← mul_pow]
  have hh : 2*(m:ℝ)+1 ≤ 3*s^4 := by linarith [one_le_pow₀ hs (n := 4)]
  exact (level_power hl hv i j).trans (pow_le_pow_left₀ (by positivity) hh j)

/-- In the true oscillator cutoff class each weighted polynomial
is controlled at its assigned degree. -/
theorem level_control (hc : Canonical X P) (i : Fin M) (hq : 2 ≤ q) :
    ControlledClass (X i) (P i) q (levels X P) := by
  have hr : Relation (X i) (P i) := by unfold Relation; rw [hc.xp,ite_eq_left rfl]
  exact (level_tower X P i).control hr hq (hc.position i) (hc.momentum i)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
