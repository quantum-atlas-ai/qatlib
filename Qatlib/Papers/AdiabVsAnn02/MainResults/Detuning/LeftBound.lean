/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.PhysicalTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A strict finite-size improvement at the first well
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

open QuantumSpike (average generator root root_pos root_sq mass_pos occupied vacant
  occupied_average vacant_average dress)
variable {f : ℕ → ℝ}

/-- A negative trial excess gives an upper bound on the actual ground energy
in the same units as the coherent comparison. -/
theorem scaled_test (hn : 0 < n) (h : Mode q n s x)
    {y : Fin (n+1) → ℝ} (hy : E q y s < r*Inertia.mass y) :
    E q (clip n x) s < r := by
  have ht : 0 < scale n := by unfold scale; positivity
  have he : Inertia.excess (symH q n s) (r/scale n) y < 0 := by
    rw [Inertia.excess,sub_neg,div_mul_eq_mul_div,lt_div_iff₀ ht,mul_comm _ (scale n)]
    exact hy
  have hh := Inertia.first_lt h.ground ⟨y,he⟩
  rw [E,mul_comm]
  exact (lt_div_iff₀ ht).mp hh

/-- At the exact q=3 scalar switch, the finite ground energy eventually
improves on the common coherent value by more than 0.03/n in scaled units. -/
theorem left_bound (hw : Wells 3 s θ φ) :
    ∀ᶠ n : ℕ in atTop, ∀ x, Mode 3 n s x →
      E 3 (clip n x) s < factor n*bottom 3 s-3/100/n := by
  have hb := hw.2.2.2.1.scaled
  filter_upwards [finite_sign hw,eventually_ge_atTop 1] with n ht hn
  intro x hx
  rw [hb.value]
  apply scaled_test hn hx (y := dress n (weight θ) (tilt n (weight θ)))
  rw [← sub_neg]
  exact neg_of_mul_neg_right ((trial_excess (locations hw).1 hb hn).trans_lt ht)
    (Nat.cast_nonneg _)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
