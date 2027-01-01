/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Orientation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Testing the terminal root state against the actual Hamiltonian
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}

open StrongField (coupling localCost coupling_nonneg form edge_half)
variable {x y c : ℝ} {f v : Site n → ℝ} {z₀ : Fin (n+1)}
  {A B D E F G H : ℕ → ℝ}

/-- Trial supported exactly on the last layer, with the minimizing
relative amplitude of the root in this layer. -/
def endTrial (n : ℕ) (s : ℝ) (u : Site n) :=
  if u.2 = Fin.last n then
    if u.1 = 0 then 1 else turnRatio s (driverScale n s)
  else 0

/-- The ordinary transverse interaction vanishes on this support. -/
theorem trial_spin (n : ℕ) (s : ℝ) (c : Fin 2) :
    mean (branch (endTrial n s) c) (spinSx n) = 0 := by
  rw [Inertia.transverse]
  refine sum_eq_zero fun j _ => ?_
  simp [branch,endTrial,Fin.castSucc_ne_last]

/-- Mass identity for the unnormalized trial. -/
theorem trial_mass (n : ℕ) (s : ℝ) :
    Inertia.mass (endTrial n s) = 1+turnRatio s (driverScale n s)^2 := by
  rw [Inertia.mass,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp [endTrial]

/-- Its Rayleigh quotient is exactly the last-layer energy. -/
theorem trial_end_energy (n : ℕ) (hs : 0 < s) :
    mean (endTrial n s) (bushHLam n 1 s) =
      (drive s*n+lowest s (driverScale n s))*Inertia.mass (endTrial n s) := by
  rw [form,trial_spin,trial_spin,zero_add,mul_zero,sub_zero,add_mul]
  congr 1
  rw [sum_eq_single (Fin.last n)]
  · rw [pair_square n hs,trial_mass]
    simp [endTrial]
  · intro i _ hi
    simp [endTrial,hi,localCost]
  simp

/-- The true ground energy never exceeds this Rayleigh quotient. -/
theorem terminal_upper (hs : 0 < s) (hv : Ground (bushHLam n 1 s) v) :
    mean v (bushHLam n 1 s) ≤ drive s*n+lowest s (driverScale n s) := by
  obtain ⟨c,_,ht⟩ := Inertia.normalize (x := endTrial n s) (by
    intro he
    have ha := trial_mass n s
    rw [he,Inertia.mass] at ha
    simp only [Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero] at ha
    linarith only [ha,sq_nonneg (turnRatio s (driverScale n s))])
  refine (hv.2 _ ht).trans_eq ?_
  rw [Inertia.scale_mean,trial_end_energy n hs]
  have hh : c^2*Inertia.mass (endTrial n s) = 1 := by
    simpa only [Inertia.mass,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum] using ht
  rw [mul_left_comm,hh,mul_one]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
