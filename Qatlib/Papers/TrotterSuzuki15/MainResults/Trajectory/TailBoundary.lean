/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.SmallTail
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform norm tail alone cannot bound uncut generator actions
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


/-- The number tail is exactly the squared state error of discarding
all levels starting at the cutoff. -/
theorem tail_distance (v : State) (D : ℕ) :
    ‖v-pad D (cut D v)‖^2 = numberTail v D := by
  rw [← (sum_sq _).tsum_eq,numberTail]
  refine tsum_congr fun i => ?_
  rw [lp.coeFn_sub,Pi.sub_apply]
  by_cases hi : D ≤ i
  · rw [pad_low _ _ _ hi,sub_zero,ite_eq_left hi]
  rw [ite_eq_right hi]
  have he : pad D (cut D v) i = v i :=
    pad_apply D (cut D v) ⟨i,Nat.lt_of_not_ge hi⟩
  rw [he,sub_self,norm_zero]
  norm_num

/-- The derivative of a physical pulse on its polynomial domain
is precisely the action of its stabilized generator. -/
theorem Axis.pulse_origin (a : Axis) (v : core) :
    HasDerivAt (fun s => a.pulse s v) (Local.operator a.locality v : State) 0 := by
  have h := a.evolves.derivative (low_level v) le_rfl
  rw [Local.operator_eq a.locality v (low_level v) le_rfl]
  exact h

/-- Even on the polynomial domain a high mean energy forces at
least one of the two physical generator actions to be large. -/
theorem active_energy (v : core) (hv : ‖(v:State)‖ = 1) :
    pairing v (hamiltonian 1 v) ≤
      ‖(local_potential.operator v : State)‖ + ‖(local_kinetic.operator v : State)‖ := by
  have he : (hamiltonian 1 v : State) = Complex.I •
      ((local_potential.operator v : State) + (local_kinetic.operator v : State)) := by
    rw [harmonic_lift v le_rfl,generators,List.sum_cons,List.sum_singleton,lift_add,
      local_potential.operator_eq v (low_level v) le_rfl,
      local_kinetic.operator_eq v (low_level v) le_rfl]
  refine (re_inner_le_norm (𝕜 := ℂ) (v:State) (hamiltonian 1 v : State)).trans ?_
  rw [hv,one_mul,he,norm_smul,Complex.norm_I,one_mul]
  exact norm_add_le _ _

/-- A fixed arbitrarily small population tail along the whole true
harmonic orbit places no uniform bound on the uncut mean energy or
on the uncut physical generator height. This uses just one mode and
arbitrary normalized superpositions of two finite number vectors. -/
theorem small_tail_unbounded (m : ℕ) {δ : ℝ} (hd : δ ∈ Ioc 0 1) (K : ℝ) :
    ∃ v : core, ‖(v:State)‖ = 1 ∧
      (∀ t, ‖target t v - pad (m+1) (cut (m+1) (target t v))‖^2 = δ) ∧
      K < pairing v (hamiltonian 1 v) ∧
      ∃ a : Axis, K < ‖(Local.operator a.locality v : State)‖ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (m:ℝ) (max K (2*K)/δ))
  have hm : m < n := by exact_mod_cast ((le_max_left _ _).trans_lt hn)
  have hn' : 0 < n := by omega
  have he := (div_lt_iff₀ hd.1).mp ((le_max_right _ _).trans_lt hn)
  have hδ : δ ∈ Icc 0 1 := ⟨hd.1.le,hd.2⟩
  have hnorm := spike_norm hδ hn'
  have hpair : max K (2*K) < pairing (spike δ n) (hamiltonian 1 (spike δ n)) :=
    lt_of_lt_of_le (by linarith [hd.1]) (spike_energy hδ hn')
  refine ⟨spike δ n,hnorm,fun t => ?_,(le_max_left _ _).trans_lt hpair,?_⟩
  · rw [tail_distance,spike_tail hδ hm]
  have hsum := ((le_max_right _ _).trans_lt hpair).trans_le (active_energy _ hnorm)
  by_cases hP : K < ‖(local_potential.operator (spike δ n) : State)‖
  · exact ⟨.position,hP⟩
  refine ⟨.momentum,?_⟩
  change K < ‖(local_kinetic.operator (spike δ n) : State)‖
  linarith

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
