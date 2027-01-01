/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.EarlyGap
public import Qatlib.Papers.AdiabVsAnn02.MainResults.LinearGuarantee
public import Qatlib.Papers.AdiabVsAnn02.MainResults.LinearIsolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The affine clock stopped at the midpoint

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.UnstrRandom10.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.AdiabaticFail05.MainResults
open Set Filter
variable {n : ℕ} {s t d a b ε M : ℝ} {f : Reg n → ℝ}


namespace Tracking

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
variable {T : ℝ}

open Qatlib.Papers.AdiabVsAnn02.MainResults (lowTwoGapD lowTwoGap)

/-- Derivative of the half-path in a normalized unit interval. -/
def rate (f : Reg n → ℝ) :=
  (1/2:ℝ) • (lift (diagonal f) - lift (kinetic n))

/-- Rescaling time introduces the same factor on both terms. -/
theorem half_path (f : Reg n → ℝ) (s : ℝ) :
    lift (kinetic n) + s • rate f = lift (field f (s/2)) := by
  have he : field f (s/2) = kinetic n + s • ((1/2:ℝ) • (diagonal f - kinetic n)) := by
    ext i j
    simp only [field,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [he,lift_add,lift_scale,lift_scale,lift_sub,rate]

/-- The affine-path theorem counts multiplicities in the same order. -/
theorem ordered [NeZero n] (f : Reg n → ℝ) (s : ℝ) :
    lowTwoGapD _ (field_hermitian f s) = upper f s - bottom f s := by
  have hc : 2 ≤ Fintype.card (Reg n) := Fintype.one_lt_card
  rw [lowTwoGapD,dite_eq_left hc,lowTwoGap,upper,bottom,second,low]
  simp only [Matrix.IsHermitian.eigenvalues,nextIndex,bottomIndex,ordering,
    Equiv.symm_apply_apply]

/-- The common gap hypothesis needed for the two half-paths. -/
def Separated (f : Reg n → ℝ) :=
  ∀ s ∈ Icc (0:ℝ) (1/2), 1/32 ≤ upper f s - bottom f s

/-- Unperturbed interpolation. -/
theorem plain (n : ℕ) [NeZero n] : Separated (weightPot (n := n)) := by
  intro s hs
  rw [← Early.standard]
  have he : bottom (cost (Equiv.refl (Bits n))) s = n*ProductState.base s :=
    ProductState.first n hs.1
  have hd : 1/2 ≤ ProductState.splitSize s := by
    nlinarith [ProductState.split_pos s,ProductState.split_sq s,sq_nonneg (s-1/2)]
  linarith [ProductState.next_le n hs.1]

/-- Interpolation with the marked corner. -/
theorem marked (hn : 100 ≤ n) : Separated (perturbedPot (n := n)) := by
  intro s hs
  linarith [Early.ground_le n hs.1,Early.second_ge hn hs]

/-- Exact Hamiltonian and gap for the initial half. -/
def data [NeZero n] (h : Separated f) : Data (EuclideanSpace ℂ (Reg n)) where
  A := lift (kinetic n)
  B := rate f
  g := 1/32
  self s := by rw [half_path]; exact lift_self (field_hermitian _ _)
  isolated := by
    intro s hs
    rw [half_path]
    apply isolate (field_hermitian _ _) Fintype.one_lt_card (by norm_num)
    rw [ordered]
    exact h _ ⟨by linarith [hs.1],by linarith [hs.2]⟩

/-- Agreement at all normalized times, not just at the two endpoints. -/
theorem actual [NeZero n] (h : Separated f) (s : ℝ) :
    (data h).H s = lift (field f (s/2)) := half_path f s

end Tracking

end Qatlib.Papers.AdiabPower02.MainResults.Physical
