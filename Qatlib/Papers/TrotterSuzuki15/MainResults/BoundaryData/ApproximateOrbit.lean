/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.OuterHamiltonian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform positive-tolerance cutoffs on compact trajectories
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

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


namespace Support
open EvenCore.Population
variable {f g : Wave 1}
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "P₁" => Coupled.Schrodinger.momentum (M := 1) 0


/-- The open error neighborhood of the retained unit ball,
for the first n+1 number states. -/
def neighborhood (ε : ℝ) (n : ℕ) :=
  {z : Hilbert 1 | ∃ f : Wave 1, Low Coupled.Schrodinger.position momentum n f ∧
    ‖f‖ ≤ 1 ∧ dist z (inclusion 1 f) < ε}

/-- Openness follows from a fixed approximate witness. -/
theorem open_neighborhood (ε : ℝ) (n : ℕ) : IsOpen (neighborhood ε n) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro z ⟨f,hf,hn,hd⟩
  exact mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hd))
    fun _ hw => ⟨f,hf,hn,Metric.mem_ball.mp hw⟩

/-- Increasing the cutoff keeps every earlier approximation. -/
theorem increasing (ε : ℝ) : Monotone (neighborhood ε) := by
  intro i j hij z hz
  obtain ⟨f,⟨r,e,a,ν,he,hν,hh,hl⟩,hn,hd⟩ := hz
  exact ⟨f,⟨r,e,a,ν,he,fun b c => (hν b c).trans hij,hh,hl⟩,hn,hd⟩

/-- Positive-tolerance approximation is available on the
whole physical unit ball, with cutoff allowed to depend on
the vector. -/
theorem approximable (hz : ‖z‖ ≤ 1) (he : 0 < ε) :
    ∃ n : ℕ, z ∈ neighborhood ε n := by
  have hh := (expansion z).tendsto_sum_nat
  have ht : Tendsto (fun n => inclusion 1 (retained n z)) atTop (𝓝 z) := by
    simpa only [retained_expansion] using hh
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp ht ε he).exists
  refine ⟨n,retained n z,?_,(retained_le n z).trans hz,by rwa [dist_comm]⟩
  cases n with
  | zero =>
    rw [retained,Finset.range_zero,Finset.sum_empty]
    exact ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,
      ⟨fun i => i.elim0,fun i => i.elim0⟩,fun i => i.elim0,fun i => i.elim0,by simp⟩
  | succ n =>
    obtain ⟨r,e,a,ν,he,hν,hh,hl⟩ := retained_low n z
    exact ⟨r,e,a,ν,he,fun b c => (hν b c).trans (Nat.le_succ n),hh,hl⟩

/-- A single finite cutoff works simultaneously for a compact
family of normalized or subnormalized physical inputs. -/
theorem compact_cutoff {K : Set (Hilbert 1)} (hK : IsCompact K)
    (hn : ∀ z ∈ K, ‖z‖ ≤ 1) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ z ∈ K, NearLow n ε z := by
  have h : K ⊆ ⋃ n : ℕ, neighborhood ε n :=
    fun z hz => mem_iUnion.mpr (approximable (hn z hz) he)
  obtain ⟨N,hN⟩ := hK.elim_directed_cover _ (open_neighborhood ε) h (increasing ε).directed_le
  refine ⟨N,fun n hle z hz => ?_⟩
  obtain ⟨f,hf,hi,hb⟩ := increasing ε hle (hN hz)
  exact ⟨f,hf,hi,hb.le⟩

/-- Every continuous physical trajectory on a compact interval
admits a uniform occupation approximation at any fixed positive
norm tolerance. The cutoff may depend on all parameters. -/
theorem approximate (h : Solves (generators q).sum U) (hz : ‖z‖ ≤ 1) (he : 0 < ε) (t : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → LowOrbit U z n t ε := by
  have hn : ∀ w ∈ (fun s => U s z) '' Icc 0 t, ‖w‖ ≤ 1 := by
    rintro _ ⟨s,_,rfl⟩
    rwa [LinearIsometryEquiv.norm_map]
  obtain ⟨N,hN⟩ := compact_cutoff (isCompact_Icc.image (h.continuous z)) hn he
  exact ⟨N,fun n hn s hs => hN n hn _ ⟨s,hs,rfl⟩⟩

end Support

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
