/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime.Images
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The valid linear height bound on the entire physical trajectory
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}
open EvenCore.Population
open scoped Real
namespace Height
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "P₁" => Coupled.Schrodinger.momentum (M := 1) 0
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0
variable {f g : Wave 1}

/-- A literal finite number-state superposition on L². -/
def lowInput (n : ℕ) (z : Hilbert 1) :=
  ∃ c : Fin (n+1) → ℂ, z = ∑ j, c j • inclusion 1 (mode j.val)

/-- Harmonic motion only changes the coefficients by phases.
At every time the state remains in the smooth low sector. -/
theorem survives (hz : lowInput n z) (t : ℝ) :
    ∃ f : Wave 1, inclusion 1 f = evolution 1 t z ∧ ‖f‖ = ‖z‖ ∧
      Low Coupled.Schrodinger.position momentum n f := by
  obtain ⟨c,hc⟩ := hz
  let a := fun j : Fin (n+1) => c j * Complex.exp ((t:ℂ)*frequency j.val)
  let f := ∑ j, a j • mode j.val
  have hf : inclusion 1 f = evolution 1 t z := by
    rw [hc,map_sum]
    simp only [a,map_sum,map_smul,eigenphase,mul_smul]
  refine ⟨f,hf,?_,n+1,fun j => mode j.val,a,fun j _ => j.val,
    orthonormal_mode.comp Fin.val Fin.val_injective,fun j _ => Nat.le_of_lt_succ j.isLt,?_,rfl⟩
  · rw [norm_wave,hf,LinearIsometryEquiv.norm_map]
  intro j i
  rw [Subsingleton.elim i 0,← harmonic_eq]
  exact (number_mode _).2

/-- The correct height estimate is linear on the entire low
unit ball for the three printed generators. -/
theorem linear (h : Low Coupled.Schrodinger.position momentum n f) (hf : ‖f‖ ≤ 1) :
    ∀ S ∈ [positionTerm,momentumTerm,mixedTerm], ‖S f‖ ≤ 4*(n:ℝ)+6 := by
  obtain ⟨hx,hp⟩ := squares (canonical 1) h hf 0
  have he : 2*(n:ℝ)+2 ≤ 4*n+6 := by linarith [(Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  intro S hS
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hS
  rcases hS with rfl|rfl|rfl
  · rw [positionTerm,LinearMap.smul_apply,norm_smul,Complex.norm_I,one_mul]
    exact hx.trans he
  · rw [momentumTerm,LinearMap.smul_apply,norm_smul,Complex.norm_I,one_mul]
    exact hp.trans he
  rw [mixedTerm,LinearMap.smul_apply,norm_smul,Complex.norm_I,one_mul,LinearMap.add_apply]
  refine (norm_add_le _ _).trans ((add_le_add
    (pair_action (canonical 1) h hf (.inl 0) (.inr 0))
    (pair_action (canonical 1) h hf (.inr 0) (.inl 0))).trans_eq (by ring))

/-- Every real time and every printed basis direction share
one bound on arbitrary normalized low superpositions. -/
theorem all_times (hz : lowInput n z) (hn : ‖z‖ ≤ 1) (t : ℝ) :
    ∃ f : Wave 1, inclusion 1 f = evolution 1 t z ∧
      ∀ S ∈ [positionTerm,momentumTerm,mixedTerm], ‖S f‖ ≤ 4*(n:ℝ)+6 := by
  obtain ⟨f,hf,hu,hl⟩ := survives hz t
  exact ⟨f,hf,linear hl (hu.trans_le hn)⟩


end Height

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
