/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Start
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Phase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The original uniform input and the elapsed-time Schrödinger trajectory
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open LinearEvolution WeightSector Annealing
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open BushGap (ket ket_unit)
open scoped Matrix.Norms.L2Operator

/-- Full bit-string trajectory at physical time t during a run of duration T. -/
def elapsed (q n : ℕ) (T t : ℝ) :=
  Evolution.state (Hamiltonian q n) T (uniform n) (t/T)

/-- The fixed embedding identifies this trajectory at every time. -/
theorem elapsed_eq (q n : ℕ) (T t : ℝ) :
    elapsed q n T t = embed n (run q n T (t/T)) :=
  cubic_evolution n q T (t/T)

/-- Exact initialization, initial optimality, unscaled physical equation
and normalization on the full bit-string space. -/
theorem execution (q n : ℕ) {T : ℝ} (hT : 0 < T) :
    elapsed q n T 0 = uniform n ∧ InGround q n 0 (uniform n) ∧
      (∀ t, HasDerivAt (elapsed q n T)
        ((-Complex.I) • Hamiltonian q n (t/T) (elapsed q n T t)) t) ∧
      ∀ t, ‖elapsed q n T t‖ = 1 := by
  have hh : Continuous (Hamiltonian q n) :=
    continuous_large n (cost13 q n) (Nat.choose (n-1) 2)
  refine ⟨?_,starts q n,fun t => ?_,fun t => ?_⟩
  · rw [elapsed,zero_div,Evolution.state_initial hh]
  · have h := (Evolution.state_derivative hh T (uniform n) (t/T)).scomp t
      ((hasDerivAt_id' t).div_const T)
    have he : ((1/T:ℝ):ℂ)*(-Complex.I*(T:ℂ)) = -Complex.I := by
      push_cast
      have hn : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
      field_simp
    rw [← Complex.coe_smul,smul_smul,he] at h
    exact h
  · rw [elapsed_eq,WeightSector.isometry,run_unit]

/-- Uniform closeness to the actual complex ground eigenspace in
physical time. No phase or symmetry constraint is imposed on its members. -/
def Follows (q n : ℕ) (T ε : ℝ) :=
  ∀ t ∈ Set.Icc (0:ℝ) T, ∃ v, InGround q n (t/T) v ∧ ‖elapsed q n T t-v‖ ≤ ε

/-- Any such tracking guarantee yields the sector accuracy needed
for the exponential obstruction. -/
theorem restrict_tracking (hq : 3 ≤ q) (hn : 3 ≤ n) {T ε : ℝ} (hT : 0 < T)
    (hε : ε < 1) (h : Follows q n T ε) : Tracks q n T (2*ε) := by
  intro s hs
  have ht : s*T ∈ Set.Icc (0:ℝ) T :=
    ⟨mul_nonneg hs.1 hT.le,mul_le_of_le_one_left hT.le hs.2⟩
  obtain ⟨v,hv,he⟩ := h _ ht
  rw [elapsed_eq,mul_div_cancel_right₀ _ hT.ne'] at he
  rw [mul_div_cancel_right₀ _ hT.ne'] at hv
  exact sector_distance hq hn hs.2 hv (run_unit q n T s) hε he

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
