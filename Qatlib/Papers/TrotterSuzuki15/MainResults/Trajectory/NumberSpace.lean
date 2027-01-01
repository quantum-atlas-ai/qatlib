/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.State
public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteOscillator
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The infinite number space, orthogonal truncations and zero extension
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


/-- The full one-mode Hilbert space in number coordinates. -/
abbrev State := lp (fun _ : ℕ => ℂ) 2

/-- The finite input hypothesis of the source, using the first m
number levels. The highest allowed occupation is m−1. -/
def Low (m : ℕ) (v : State) := ∀ i, m ≤ i → v i = 0

/-- A larger support bound is still valid. -/
theorem Low.mono {m n : ℕ} {v : State} (h : Low m v) (hm : m ≤ n) : Low n v :=
  fun i hi => h i (hm.trans hi)

/-- Truncation at dimension D in the orthonormal number basis. -/
def cut (D : ℕ) : State →ₗ[ℂ] Space (Fin D) where
  toFun v := toLp 2 fun i => v i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extension by zero to the full space of number amplitudes. -/
def pad (D : ℕ) : Space (Fin D) →ₗ[ℂ] State where
  toFun v := ∑ i : Fin D, lp.single 2 i.val (v i)
  map_add' := by intro x y; simp [lp.single_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    rw [RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => lp.single_smul (E:=fun _ : ℕ => ℂ) 2 i.val c (x i)

/-- Coordinates below the truncation are unchanged by restriction. -/
theorem cut_apply (D : ℕ) (v : State) (i : Fin D) : cut D v i = v i.val := rfl

/-- Coordinates below the truncation are unchanged by extension. -/
theorem pad_apply (D : ℕ) (x : Space (Fin D)) (i : Fin D) :
    pad D x i.val = x i := by
  change (∑ j : Fin D, lp.single 2 j.val (x j) : State) i.val = _
  rw [lp.coeFn_sum,Finset.sum_apply,Finset.sum_eq_single i]
  · exact lp.single_apply_self _ _ _
  · intro j _ hj
    exact lp.single_apply_ne _ _ _ (fun he => hj (Fin.ext he.symm))
  simp

/-- Every padded state is supported below the cutoff dimension. -/
theorem pad_low (D : ℕ) (x : Space (Fin D)) : Low D (pad D x) := by
  intro i hi
  change (∑ j : Fin D, lp.single 2 j.val (x j) : State) i = _
  rw [lp.coeFn_sum,Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ => lp.single_apply_ne _ _ _ (by omega)

/-- Projection back to the original finite space is exact. -/
theorem cut_pad (D : ℕ) (x : Space (Fin D)) : cut D (pad D x) = x := by
  ext i
  exact pad_apply D x i

/-- A low-energy vector is unaffected by any sufficiently high cutoff. -/
theorem Low.pad_cut {m D : ℕ} {v : State} (h : Low m v) (hm : m ≤ D) :
    pad D (cut D v) = v := by
  ext i
  by_cases hi : i < D
  · exact pad_apply D (cut D v) ⟨i,hi⟩
  rw [pad_low _ _ i (by omega),h i (by omega)]

/-- The finite number projections converge strongly on the entire
Hilbert space, including vectors outside the finite-energy core. -/
theorem pad_cut_limit (v : State) :
    Tendsto (fun D => pad D (cut D v)) atTop (𝓝 v) := by
  have h := (lp.hasSum_single (by norm_num) v).tendsto_sum_nat
  simp only [Finset.sum_range] at h
  exact h

/-- Parseval's sum in the number coordinates. -/
theorem sum_sq (v : State) : HasSum (fun i : ℕ => ‖v i‖^2) (‖v‖^2) := by
  simpa using lp.hasSum_norm (by norm_num) v

/-- The coordinate cutoff is contractive. -/
theorem norm_cut (D : ℕ) (v : State) : ‖cut D v‖ ≤ ‖v‖ := by
  have h := (sum_sq v).summable.sum_le_tsum (Finset.range D) (fun _ _ => sq_nonneg _)
  rw [(sum_sq v).tsum_eq,Finset.sum_range] at h
  have he : ‖cut D v‖^2 ≤ ‖v‖^2 := by rw [EuclideanSpace.norm_sq_eq]; exact h
  nlinarith [norm_nonneg v]

/-- Zero extension is norm preserving. -/
theorem norm_pad (D : ℕ) (x : Space (Fin D)) : ‖pad D x‖ = ‖x‖ := by
  have he : ‖pad D x‖^2 = ‖x‖^2 := by
    rw [← (sum_sq _).tsum_eq,tsum_eq_sum (s := Finset.range D),Finset.sum_range,
      EuclideanSpace.norm_sq_eq]
    · simp only [pad_apply]
    intro i hi
    rw [pad_low _ _ i (Nat.le_of_not_gt (mt Finset.mem_range.mpr hi)),norm_zero]
    norm_num
  nlinarith [norm_nonneg (pad D x),norm_nonneg x]

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
