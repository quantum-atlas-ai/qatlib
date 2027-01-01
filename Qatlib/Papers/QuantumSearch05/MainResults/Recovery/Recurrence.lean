/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Registers
public import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.UnitaryCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Why one repeated unitary cannot produce a new attracting limit

The reference is [Grover2005], [arXiv:quant-ph/0503205v1](https://arxiv.org/abs/quant-ph/0503205v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QuantumSearch05.MainResults.Recovery

open Matrix Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.InstrumentCore.Measurement
open Filter Qatlib.Papers.Trainability23.HaarAverages
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I] {U : Matrix I I ℂ}

/-- Arbitrarily late powers return arbitrarily close to the identity.
The proof takes differences of two subsequences inside the compact group. -/
theorem returns (hu : U ∈ unitaryGroup I ℂ) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ Tendsto (fun j => U^(k j)) atTop (𝓝 1) := by
  have hall (r : ℕ) : U^r ∈ unitaryGroup I ℂ := Submonoid.pow_mem _ hu r
  obtain ⟨A,ha,f,hf,ht⟩ := (isCompact_unitaryGroup I).tendsto_subseq hall
  let g := fun j => f j+j
  have hg : Tendsto g atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_left j (f j)) tendsto_id
  let k := fun j => f (g j)-f j
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop_mono ?_ tendsto_id
    intro j
    have hh : f j+j ≤ f (g j) := hf.id_le (g j)
    change j ≤ f (g j)-f j
    omega
  have hmul := (ht.comp hg).mul ht.star
  have ha' : A*star A = 1 := (show A ∈ unitaryGroup I ℂ from ha).2
  rw [ha'] at hmul
  refine ⟨k,hk,hmul.congr' (Eventually.of_forall fun j => ?_)⟩
  change U^(f (g j))*star (U^(f j)) = U^(k j)
  have hh : f (g j) = k j+f j := (Nat.sub_add_cancel
    (le_trans (Nat.le_add_right (f j) j) (hf.id_le (g j)))).symm
  rw [hh,pow_add,Matrix.mul_assoc,show U^(f j)*star (U^(f j)) = 1 from (hall _).2,mul_one]

/-- A continuous real statistic with a limit along all powers must already
take that limiting value at every finite iterate. -/
theorem repeated_statistic (hu : U ∈ unitaryGroup I ℂ)
    (F : Matrix I I ℂ → ℝ) (hc : Continuous F) {a : ℝ}
    (h : Tendsto (fun j : ℕ => F (U^j)) atTop (𝓝 a)) (r : ℕ) : F (U^r) = a := by
  obtain ⟨k,hk,hi⟩ := returns hu
  have hkr : Tendsto (fun j => k j+r) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right _ _) hk
  have ht := hi.mul_const (U^r)
  rw [one_mul] at ht
  have hf := (hc.tendsto _).comp ht
  have hd : Tendsto (fun j => F (U^(k j+r))) atTop (𝓝 (F (U^r))) := by
    simpa only [Function.comp_def,pow_add] using hf
  exact tendsto_nhds_unique hd (h.comp hkr)

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
