/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.EnergyGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The harmonic operator domain on exact even-potential trajectories
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
namespace Population
variable {u v w z : Hilbert 1}


/-- A bound for pairing against the tested Hamiltonian
gives an ambient graph vector by Hilbert space duality. -/
theorem represent_image (hC : 0 ≤ C)
    (h : ∀ f : Wave 1, ‖inner ℂ z (inclusion 1 (energyOp d f))‖ ≤ C*‖inclusion 1 f‖) :
    ∃ w : Hilbert 1, Applied d z w ∧ ‖w‖ ≤ C := by
  let F := (innerSL ℂ z).toLinearMap.comp ((inclusion 1).comp (energyOp d))
  let G := F.extendOfNorm (inclusion 1)
  let w := (InnerProductSpace.toDual ℂ (Hilbert 1)).symm G
  have hw : Applied d z w := by
    intro f
    rw [show inner ℂ w (inclusion 1 f) = G (inclusion 1 f) from InnerProductSpace.toDual_symm_apply]
    exact LinearMap.extendOfNorm_eq (f := F) (Coupled.Schrodinger.dense 1) ⟨C,h⟩ f
  refine ⟨w,hw,norm_from_dense (Coupled.Schrodinger.dense 1) hC fun f => ?_⟩
  rw [hw]
  exact h f

/-- Twice the harmonic energy has weight at most 4d for
the even Hamiltonian with potential degree 2d. -/
theorem harmonic_weight (hd : 0 < d) :
    Weighted (Coupled.Schrodinger.position (0:Fin 1)) (momentum 0) (2*d) (4*d) (energyOp 1) :=
  .add (.relax (by omega) (.mul .mom .mom)) (.relax (by omega) (.position_pow _))

/-- Finitely many moments suffice to control the norm of the
harmonic energy on the true graph. This result concerns a
single additional observable and is independent of the order
of the product formula. -/
theorem finite_test (hd : 0 < d) :
    ∃ (l : ℕ) (C : ℝ), 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∀ f ∈ testClass d l s,
      ‖energyOp 1 f‖ ≤ C*s^(4*d) := by
  by_contra! h
  have hh (l : ℕ) := h l ((l:ℝ)+1) (by positivity)
  choose a ha f hf he using hh
  have hc := Coupled.Schrodinger.canonical 1
  have hr : Relation (Coupled.Schrodinger.position (0:Fin 1)) (momentum 0) := by
    unfold Relation
    rw [hc.xp,ite_eq_left rfl]
  have hu := sequence_class hc 0 hd a f hf
  obtain ⟨C,hC,hb⟩ := hu.moments hd hr (hc.position _) (hc.momentum _) (harmonic_weight hd) 0
  obtain ⟨j,hj⟩ := exists_nat_gt C
  have h₁ := hb (a j) (ha j) (f j) ⟨j,rfl,rfl⟩
  rw [pow_zero,mul_one,mul_zero,add_zero] at h₁
  apply (he j).not_ge
  have ha₀ := zero_le_one.trans (ha j)
  exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Every exact image of a low-energy input belongs to the
physical graph of the harmonic Hamiltonian, with the correct
degree of growth uniformly at all real times. -/
theorem harmonic_domain (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ), 1 ≤ s →
      ∀ f ∈ levels (Coupled.Schrodinger.position (M := 1)) momentum s,
      ∀ t : ℝ, ∃ w : Hilbert 1, Applied 1 (evolution d t (inclusion 1 f)) w ∧
        ‖w‖ ≤ C*s^(4*d) := by
  obtain ⟨l,C,hC,hb⟩ := finite_test hd
  refine ⟨C,hC,fun s hs f hf t => ?_⟩
  have hs₀ := zero_le_one.trans hs
  have hh := (regular d l).admits (solves d) t hf
  refine represent_image (by positivity) fun v => ?_
  let S := {y : Hilbert 1 | ‖inner ℂ y (inclusion 1 (energyOp 1 v))‖ ≤ C*s^(4*d)*‖inclusion 1 v‖}
  have hc : IsClosed S := isClosed_le (continuous_id.inner continuous_const).norm continuous_const
  apply closure_minimal _ hc hh
  rintro _ ⟨g,hg,rfl⟩
  change ‖inner ℂ (inclusion 1 g) (inclusion 1 (energyOp 1 v))‖ ≤ _
  rw [← energy_symmetric]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hb s hs g hg) (norm_nonneg _))

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
