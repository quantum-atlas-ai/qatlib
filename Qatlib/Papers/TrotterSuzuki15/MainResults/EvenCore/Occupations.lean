/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform harmonic energy control on number inputs
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}


namespace Population
variable {u v w z : Hilbert 1}


/-- A normalized number vector in the physical one-mode
Schwartz representation. The eigenvalue for twice the
harmonic Hamiltonian is exactly 2j+1. -/
def Number (j : ℕ) (f : Wave 1) :=
  ‖f‖ = 1 ∧ energyOp 1 f = ((2*(j:ℝ)+1:ℝ):ℂ) • f

/-- Harmonic energy and its local-level presentation coincide
in the chosen one-mode coordinates. -/
theorem harmonic_eq :
    energyOp 1 = twiceEnergy Coupled.Schrodinger.position momentum (0:Fin 1) := by
  rw [energyOp,ham,twiceEnergy,mul_one,pow_two,add_comm]

/-- The associated physical vector is normalized. -/
theorem Number.norm {f : Wave 1} (hf : Number m f) : ‖inclusion 1 f‖ = 1 := hf.1

/-- Every number input gives the needed low vector at the
natural scale, including level zero. -/
theorem Number.low {f : Wave 1} (hf : Number m f) :
    f ∈ levels (Coupled.Schrodinger.position (M := 1)) momentum (width ((m+1:ℕ):ℝ)) := by
  have hl : Low Coupled.Schrodinger.position momentum (m+1) f := by
    refine ⟨1,fun _ => f,fun _ => 1,fun _ _ => m,⟨fun _ => hf.1,?_⟩,fun _ _ => Nat.le_succ m,?_,by simp⟩
    · exact fun i j h => (h (Subsingleton.elim i j)).elim
    intro _ i
    rw [Subsingleton.elim i 0,← harmonic_eq]
    exact hf.2
  exact ⟨m+1,(width_four (by positivity)).ge,hl,hf.1.le⟩

/-- Uniform bound for every real time on the actual harmonic
operator image of an evolved number input. The constant can
depend on the even degree and is independent of the level. -/
theorem number_domain (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (f : Wave 1), Number m f → ∀ t : ℝ,
      let y := evolution d t (inclusion 1 f)
      ∃ w : Hilbert 1, Applied 1 y w ∧ ‖w‖ ≤ C*((m:ℝ)+1)^d := by
  obtain ⟨C,hC,h⟩ := harmonic_domain hd
  refine ⟨C,hC,fun m f hf t => ?_⟩
  obtain ⟨w,hw,hb⟩ := h (width ((m+1:ℕ):ℝ)) (width_ge (by exact_mod_cast Nat.le_add_left 1 m)) f hf.low t
  rw [pow_mul,width_four (by positivity),Nat.cast_succ] at hb
  exact ⟨w,hw,hb⟩

/-- The physical expectation of the harmonic Hamiltonian
after even-power evolution is O((m+1)^d), uniformly in time. -/
theorem number_expectation (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (f : Wave 1), Number m f → ∀ t : ℝ,
      let y := evolution d t (inclusion 1 f)
      ∃ w : Hilbert 1, Applied 1 y w ∧ 0 ≤ mean y w ∧
        mean y w ≤ C*((m:ℝ)+1)^d := by
  obtain ⟨C,hC,h⟩ := number_domain hd
  refine ⟨C/2,by positivity,fun m f hf t => ?_⟩
  obtain ⟨w,hw,hb⟩ := h m f hf t
  refine ⟨w,hw,hw.nonnegative,?_⟩
  have hi := re_inner_le_norm (𝕜 := ℂ) (evolution d t (inclusion 1 f)) w
  rw [LinearIsometryEquiv.norm_map,hf.norm,one_mul] at hi
  unfold mean
  linarith

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
