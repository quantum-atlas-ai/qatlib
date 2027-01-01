/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Readout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial-time success for the original instance and linear schedule
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open LinearEvolution
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open scoped Matrix.Norms.L2Operator
variable {T : ℝ} {p : ℕ}

/-- The unique zero-cost assignment in the full computational basis
has the true root and every ordinary bit true. -/
theorem solution_iff (w : FullSite n) :
    clause n w.1 (hammingWeight w.2) = 0 ↔ w = solution n := by
  refine ⟨fun hw => ?_,by rintro rfl;exact zero_cost _⟩
  have he : (w.1,WeightSector.index w.2) = target n := by
    by_contra hh
    have ht := other_price hh
    change 1 ≤ clause n w.1 (hammingWeight w.2) at ht
    rw [hw] at ht
    exact one_pos.not_ge ht
  have ha : hammingWeight w.2 = n := congrArg (fun z : Site n => z.2.val) he
  apply Prod.ext
  · exact congrArg (fun z : Site n => z.1) he
  have hz := Annealing.Barrier.inactive w.2
  rw [ha,sub_self] at hz
  have hp (i : Fin n) (_hi : i ∈ univ) : 0 ≤ 1-(bitToNat (w.2 i):ℝ) := by
    cases w.2 i <;> simp [bitToNat]
  funext i
  have ht := (sum_eq_zero_iff_of_nonneg hp).mp hz i (mem_univ _)
  change w.2 i = true
  cases h : w.2 i <;> simp [h,bitToNat] at ht ⊢

/-- Any duration above the stated polynomial threshold yields uniform
physical tracking and near-unit terminal success probability. -/
theorem guarantee (hn : 1 ≤ n) (hp : 1/N n^p ≤ bushGap n) (hT : duration n p ≤ T) :
    Follows n 1 T (2/N n) ∧ 1-(1/N n)^2 ≤ success n T ∧ success n T ≤ 1 := by
  have ht := (duration_pos n p).trans_le hT
  rw [success_eq n ht]
  exact ⟨tracking hn hp hT,readout _ (run_unit n 1 T 1)
    (leakage hn hp hT (Set.right_mem_Icc.mpr zero_le_one))⟩

/-- One fixed polynomial works for all sufficiently large systems and
every longer physical runtime with the linear interpolation. -/
theorem polynomial_time : ∃ p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, 444*N n^(3*p+3) ≤ T →
    Follows n 1 T (2/N n) ∧ 1-(1/N n)^2 ≤ success n T ∧ success n T ≤ 1 := by
  obtain ⟨p,hp⟩ := polynomial_gap
  refine ⟨p,?_⟩
  filter_upwards [hp,eventually_ge_atTop 1] with n h hn
  exact fun _ hT => guarantee hn h hT

/-- With no tuning of the final state, the success probability in the
complete bit space converges to one along a polynomial duration schedule. -/
theorem high_probability :
    ∃ p : ℕ, Tendsto (fun n : ℕ => success n (444*N n^(3*p+3))) atTop (𝓝 1) := by
  obtain ⟨p,hp⟩ := polynomial_time
  refine ⟨p,?_⟩
  have ht : Tendsto N atTop atTop :=
    tendsto_atTop_mono (show ∀ n : ℕ, (n:ℝ) ≤ N n from fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := (tendsto_const_nhds (x := (1:ℝ))).sub
    (((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht).pow 2)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hu tendsto_const_nhds
    (hp.mono fun _ e => (e _ le_rfl).2.1) (hp.mono fun _ e => (e _ le_rfl).2.2)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
