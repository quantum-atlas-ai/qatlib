/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Tangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Energy expectation in physical units for the tilted left-well trial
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

private theorem raw (hn : 0 < n) (hp : p ∈ Set.Ioo (0:ℝ) 1) (s : ℝ) (f : ℕ → ℝ) :
    n*E 3 (dress n p f) s =
      2*n*(1-s)*factor n*average n p (fun i => f i^2)-
      4*(1-s)*factor n*mean (dress n p f) (spinSx n)+
      n*s*average n p (fun i => cost 3 n i*f i^2) := by
  rw [E,symH,mean_add,mean_smul,mean_smul,spinH0,mean_smul,Inertia.driver,Inertia.mass,
    QuantumSpike.norm hp,← dressed_problem hp,← field_identity hn]
  have he := congrArg (fun z => (n:ℝ)*average n p (fun i => f i^2)*z)
    (field_identity hn s)
  unfold field at *
  linarith only [he]

private theorem spin (hn : 0 < n) (hp : p ∈ Set.Ioo (0:ℝ) 1) (s : ℝ) (f : ℕ → ℝ) :
    4*(1-s)*factor n*mean (dress n p f) (spinSx n) =
      gamma n s p*(average n p (fun i => tangent n p i*f i^2)-
      average n p (fun i => f i*generator n p f i)) := by
  have hr := (spread_pos hp).ne'
  rw [gamma]
  unfold tangent
  rw [← spin_transform hp hn]
  field_simp
  ring

/-- Exact identity for arbitrary reweighting at an interior stationary point. -/
theorem physical_excess (hp : p ∈ Set.Ioo (0:ℝ) 1) (hb : Best 3 s p)
    (hn : 0 < n) (f : ℕ → ℝ) :
    n*(E 3 (dress n p f) s-factor n*V 3 s p*Inertia.mass (dress n p f)) =
      s*average n p (fun i => f i^2*residual n p i)+
        gamma n s p * average n p (fun i => f i*generator n p f i) := by
  rw [mul_sub,raw hn hp,spin hn hp,Inertia.mass,QuantumSpike.norm hp]
  simp only [average,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  linarith only [congrArg (fun z => mass n p i*f i^2*z) (cancellation hp hb hn i)]

/-- Use the quadratic tilt to recover exactly the finite comparison polynomial. -/
theorem trial_excess (hp : p ∈ Set.Ioo (0:ℝ) 1) (hb : Best 3 s p) (hn : 0 < n) :
    n*(E 3 (dress n p (tilt n p)) s-
      (factor n*V 3 s p-3/100/n)*Inertia.mass (dress n p (tilt n p))) =
      testValue s p (1/n) := by
  have he := physical_excess hp hb hn (tilt n p)
  have hf : fraction (1/(n:ℝ)) = factor n := by unfold fraction factor; ring
  rw [diagonal_exact hn,kinetic_exact hn] at he
  rw [testValue,hf,← weight0 hn,← QuantumSpike.norm hp]
  unfold Inertia.mass gamma at *
  have hc : (n:ℝ)*(3/100/n)=3/100 := mul_div_cancel₀ _ (by positivity)
  linarith only [he,congrArg (fun z => z*∑ i, (dress n p (tilt n p) i)^2) hc]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
