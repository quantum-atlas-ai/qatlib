/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.TensorBasis
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Matching
public import Qatlib.Papers.AdiabPower02.GapExamples.Perturbation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The ordered energies, gap, and minimizing parameter of Hamming weight

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CircuitExport
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
variable {n : ℕ} {s : ℝ}
open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.UnstrRandom10.MainResults.Physical

namespace Hamming

open IndependentRegister

/-- The sum of the local one-site costs equals the weight in the source convention. -/
theorem cost_eq (x : Reg n) : cost x = weightPot x := by
  rw [cost, weightPot, boolWeight, Finset.sum_boole]

/-- The physical interpolation in the paper's Hamming-weight convention. -/
theorem full_path (n : ℕ) (s : ℝ) :
    ((1-s:ℝ):ℂ) • initialHamiltonian (weightPot (n := n)) +
      (s:ℂ) • costHamiltonian weightPot = ham n s := by
  rw [← show cost (n := n) = weightPot from funext cost_eq]
  exact original n s

/-- Two lowest energies of the full Hermitian matrix, counted with multiplicity. -/
theorem ordered (hn : 0 < n) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    let h := ham_hermitian n s
    complexLow h = n * lam0 s ∧
    h.eigenvalues (nextIndex (Reg n)) = ((n:ℝ)-1)*lam0 s + lam1 s ∧
    Levels.separation h = gapFun s := by
  let j : Reg n := fun i => decide (i = ⟨0,hn⟩)
  have hj : j ≠ ZeroStr n := fun e => by
    have := congrFun e ⟨0,hn⟩
    simp [j,ZeroStr] at this
  let _ : Nontrivial (Reg n) := ⟨j, ZeroStr n, hj⟩
  obtain ⟨h0,hz,hr,h1,hgap⟩ := tensor_gap s hn
  have hp := Levels.first_pair (ham_hermitian n s) (energy s) hj
    (fun y => hz.trans_le (h0 y)) (fun y hy => h1.trans_le (hr y hy)) (factors n hs)
  exact ⟨hp.1.trans hz, hp.2.1.trans h1, hp.2.2.trans ((congrArg₂ (· - ·) h1 hz).trans hgap)⟩

/-- The full gap takes its minimum at one half, independent of register dimension. -/
theorem gap_minimum (hn : 0 < n) :
    Levels.separation (ham_hermitian n (1/2)) = 1 / Real.sqrt 2 ∧
    ∀ s ∈ Set.Icc (0:ℝ) 1, 1 / Real.sqrt 2 ≤ Levels.separation (ham_hermitian n s) := by
  have hr : Real.sqrt (1/2) = 1/Real.sqrt 2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  constructor
  · refine (ordered hn (by norm_num : (1/2:ℝ) ∈ Set.Icc 0 1)).2.2.trans ?_
    rw [← hr, gapFun]
    congr 1
    ring
  intro r hr'
  rw [← hr, (ordered hn hr').2.2]
  exact gapFun_min r

end Hamming

end Qatlib.Papers.AdiabPower02.MainResults.Physical
