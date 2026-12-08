/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.IsingPart03.MainResults.EndpointGraph

@[expose] public section

/-!
# Magnetic fields in the endpoint expansion

[Lidar2004], Appendix A. A fixed auxiliary spin realizes a
magnetic field. The free spin sum tests the shifted parity vector.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Papers.IsingPart03.MainResults

namespace Qatlib.Papers.IsingPart03.MainResults

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A binary spin character sums to zero off the zero frequency and to the number of spin
assignments at the zero frequency. -/
private theorem spin_character_sum (a : V → ZMod 2) :
    (∑ s : V → ZMod 2, sgn (∑ v, a v * s v)) =
      if a = 0 then (2 : ℂ) ^ Fintype.card V else 0 := by
  classical
  simp only [sgn_sum]
  have hp : (∑ s : V → ZMod 2, ∏ v, sgn (a v * s v)) =
      ∏ v, ∑ x : ZMod 2, sgn (a v * x) := by
    rw [Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ]
  rw [hp]
  simp only [sum_zmod2, mul_zero, mul_one, sgn_zero]
  split_ifs with ha
  · subst a
    simp
    norm_num
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp ha
    have hv' : a v = 1 := (eq_zero_or_one (a v)).resolve_left hv
    rw [Finset.prod_eq_zero (Finset.mem_univ v)]
    simp [hv']

omit [DecidableEq V] in
/-- Coupling every spin to a root spin fixed at one reproduces the magnetic energy term
in [Lidar2004], Appendix A, Eq. (A1). -/
theorem fixed_spin_field_energy (field spin : V → ℂ) :
    (∑ v, field v * (spin v * 1)) = ∑ v, field v * spin v := by
  simp

/-- The selected star edges contribute their indicator (c) to the base parity vector.
Summing over the free spins therefore tests the combined parity in [Lidar2004], Eq. (A2). -/
theorem field_shifted_spin_sum (a c : V → ZMod 2) :
    (∑ s : V → ZMod 2, sgn (∑ v, (a v + c v) * s v)) =
      if a + c = 0 then (2 : ℂ) ^ Fintype.card V else 0 :=
  spin_character_sum (a + c)

end Qatlib.Papers.IsingPart03.MainResults
