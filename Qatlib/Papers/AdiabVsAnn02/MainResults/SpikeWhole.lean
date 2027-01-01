/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.WeightDynamics
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikePolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# An actual bit-space solution and measurement

The spectral estimates concern the preserved symmetric sector.
The probability estimate concerns a measurement of all the bits
in the full space. It uses no gap bound in any other sector.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Annealing WeightSector Matrix
open Qatlib.Papers.SwitchAdiab12.MainResults.Evolution
open scoped Matrix.Norms.L2Operator
variable {m : ℕ} {d T : ℝ}

/-- Ordered full-space evolution from the uniform superposition with
the symmetric one-bit driver and the cost in Eq. (32). -/
def physical (n : ℕ) (d T t : ℝ) :=
  state (large n (spikeCost n) d) T (uniform n) (t/T)

/-- This full bit-space trajectory, at every elapsed time, is the
fixed isometric image of the spin-sector trajectory. -/
theorem physical_eq (n : ℕ) (d T t : ℝ) :
    physical n d T t = embed n (evolved n d T t) := by
  rw [physical,← initial_eq,evolution]
  rfl

/-- The full trajectory has the prescribed equal-amplitude input,
solves Schrödinger's equation in elapsed time and remains normalized. -/
theorem full_execution (n : ℕ) (d : ℝ) (hT : 0 < T) :
    physical n d T 0 = uniform n ∧
    (∀ t, HasDerivAt (physical n d T)
      ((-Complex.I) • large n (spikeCost n) d (t/T) (physical n d T t)) t) ∧
    ∀ t, ‖physical n d T t‖ = 1 := by
  obtain ⟨hi,he,hn⟩ := execution n d hT
  refine ⟨by rw [physical_eq,hi,initial_eq],fun t => ?_,
    fun t => by rw [physical_eq,isometry,hn]⟩
  have hh := ((embed n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (he t)
  rw [show physical n d T = fun t => embed n (evolved n d T t) from funext (physical_eq n d T)]
  change HasDerivAt (fun t => embed n (evolved n d T t))
    (embed n ((-Complex.I) • LinearEvolution.lift
      (WeightSector.reduced n (spikeCost n) d (t/T)) (evolved n d T t))) t at hh
  rw [map_smul,← WeightSector.action] at hh
  exact hh

/-- Full computational-basis probability of the unique optimal string. -/
def readout (n : ℕ) (d T : ℝ) := ‖physical n d T T (fun _ => false)‖^2

/-- Reading out all zeros in the actual basis and reading out
weight zero give exactly the same probability. -/
theorem readout_eq (n : ℕ) (d T : ℝ) : readout n d T = success n d T := by
  rw [readout,physical_eq,zero_string,success]

/-- The time bound applies to the actual n-bit measurement. The
proof uses only the gap on the preserved symmetric sector. -/
theorem full_success (hm : 0 < m) (hd : 0 < d) (hT : 0 < T) {ε : ℝ}
    (ht : coefficient d*((4*m:ℕ):ℝ)^3*Real.sqrt ((4*m:ℕ):ℝ) ≤ ε*T) :
    1-ε^2 ≤ readout (4*m) d T := by
  rw [readout_eq]
  exact succeeds hm hd hT ht

/-- In the full bit space, the quartic duration gives failure at
most 1/n for fixed field. -/
theorem full_polynomial (hm : 0 < m) (hd : 0 < d) :
    1-1/((4*m:ℕ):ℝ) ≤ readout (4*m) d (coefficient d*((4*m:ℕ):ℝ)^4) := by
  rw [readout_eq]
  exact (polynomial hm hd le_rfl).1

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
