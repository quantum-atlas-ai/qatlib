/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeDuration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Polynomial-time spike evolution and a terminal guarantee

The time-dependent solution is constructed by ordered evolution.
The uniform tracking estimate and the terminal probability concern
this same physical path and the same ground-space projection.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open LinearEvolution Matrix Real Set
open scoped Matrix.Norms.L2Operator
variable {n m : ℕ} {d : ℝ}
open Evolution
variable {T ε : ℝ}

/-- The unscaled spin Hamiltonian, now acting on complex vectors. -/
def Hamiltonian (n : ℕ) (d s : ℝ) := lift (spikeField n d s)

/-- The actual state at elapsed time t when the schedule lasts T. -/
def evolved (n : ℕ) (d T t : ℝ) :=
  state (Hamiltonian n d) T (initial n) (t/T)

/-- Projector onto the full instantaneous ground space. -/
def projector (n : ℕ) (d s : ℝ) :=
  proj (Hamiltonian n d s) (groundEnergy (Hamiltonian n d s))

private theorem regular (n : ℕ) (d : ℝ) : Continuous (Hamiltonian n d) := by
  simp only [show Hamiltonian n d = fun t : ℝ =>
    d • lift (unitDriver n)+t • slope n d from funext (fun t => (affine n d t).symm)]
  fun_prop

/-- The spin evolution starts at the compressed uniform state and
satisfies the physical Schrödinger equation with s = t/T. No change
of field, energy scale or time parameter enters the estimate. -/
theorem execution (n : ℕ) (d : ℝ) (hT : 0 < T) :
    evolved n d T 0 = initial n ∧
      (∀ t, HasDerivAt (evolved n d T)
        ((-Complex.I) • Hamiltonian n d (t/T) (evolved n d T t)) t) ∧
      ∀ t, ‖evolved n d T t‖ = 1 := by
  refine ⟨?_,fun t => ?_,fun t => ?_⟩
  · rw [evolved,zero_div,state_initial (regular _ _)]
  · have h := (state_derivative (regular n d) T (initial n) (t/T)).scomp t
      ((hasDerivAt_id' t).div_const T)
    have he : ((1/T:ℝ):ℂ)*(-Complex.I*(T:ℂ)) = -Complex.I := by
      push_cast
      have hn : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
      field_simp
    rw [← Complex.coe_smul,smul_smul,he] at h
    exact h
  · rw [evolved,state_norm (regular _ _) (fun s => lift_self (spikeField_isHermitian n d s)),
      initial_norm]

/-- All normalized times in the physical interval meet the desired
accuracy once the explicit finite duration bound is met. -/
theorem normalized_tracking (hm : 0 < m) (hd : 0 < d) (hT : 0 < T)
    (ht : coefficient d*((4*m:ℕ):ℝ)^3*√((4*m:ℕ):ℝ) ≤ ε*T)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    let v := state (Hamiltonian (4*m) d) T (initial (4*m)) s
    ‖(path hm hd).P s v-v‖ ≤ ε := by
  have h := (path hm hd).duration hs hT ((cost_bound (by omega : 0 < 4*m) hd).trans ht)
    (starts hm hd) (initial_norm _)
  have hh : (path hm hd).H = Hamiltonian (4*m) d := funext (path_eq hm hd)
  rw [hh] at h
  exact h

/-- The same guarantee in physical time, using the genuine spectral
projection of the spike Hamiltonian at every instant. -/
theorem tracking (hm : 0 < m) (hd : 0 < d) (hT : 0 < T)
    (ht : coefficient d*((4*m:ℕ):ℝ)^3*√((4*m:ℕ):ℝ) ≤ ε*T)
    {t : ℝ} (hx : t ∈ Icc (0:ℝ) T) :
    ‖projector (4*m) d (t/T) (evolved (4*m) d T t)-evolved (4*m) d T t‖ ≤ ε := by
  have hs : t/T ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hx.1 hT.le,(div_le_one hT).mpr hx.2⟩
  have he : (path hm hd).P (t/T) = projector (4*m) d (t/T) := by
    rw [Data.P,path_eq]
    rfl
  rw [← he]
  exact normalized_tracking hm hd hT ht hs

/-- Terminal success probability of the uniform initial state under
the exact linear path. -/
def success (n : ℕ) (d T : ℝ) := ‖evolved n d T T 0‖^2

/-- The probability of finding the unique optimum after the stated
duration is at least one minus the squared amplitude tolerance. -/
theorem succeeds (hm : 0 < m) (hd : 0 < d) (hT : 0 < T)
    (ht : coefficient d*((4*m:ℕ):ℝ)^3*√((4*m:ℕ):ℝ) ≤ ε*T) :
    1-ε^2 ≤ success (4*m) d T := by
  apply born_bound hm hd ((execution (4*m) d hT).2.2 T)
  rw [evolved,div_self hT.ne']
  exact normalized_tracking hm hd hT ht (right_mem_Icc.mpr zero_le_one)

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
