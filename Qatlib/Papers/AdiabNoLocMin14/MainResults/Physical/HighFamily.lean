/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.HighGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The counterfamily satisfies the endpoint and single-peak assumptions at every size

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


namespace Runtime

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
open scoped Matrix.Norms.L2Operator
variable {T ε g M : ℝ}

namespace Escape

open Qatlib.Papers.SwitchAdiab12.MainResults.Interpolation
open scoped InnerProductSpace
variable {A B : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}
variable {v z : EuclideanSpace ℂ V} {q : ℝ → EuclideanSpace ℂ V} {F : ℝ → ℝ}

/-- The size labels start at N = 3. There is at least one high site. -/
abbrev Sites (k : ℕ) := Fin (k+3)

/-- The number of vertices as a real variable. -/
def size (k : ℕ) : ℝ := ((k+3:ℕ):ℝ)

/-- The complete graph on these vertices. -/
abbrev graph (k : ℕ) : SimpleGraph (Sites k) := ⊤

/-- The high-site energy is independent of the running time. -/
def costs (k : ℕ) := heights (0 : Sites k) 1 (wall (k+3))

/-- Measured success of the unshifted physical evolution at the end of the switch. -/
def result (k : ℕ) (T : ℝ) := success (graph k) (costs k) profile T 0

/-- The energy range is unbounded, although the final spectral gap is exactly one. -/
theorem large_range (k : ℕ) : 8*(size k)^2 ≤ width (costs k) := by
  let z : Sites k := ⟨2,by omega⟩
  have h0 : z ≠ 0 := fun h => by
    have hh := congrArg Fin.val h
    simp [z] at hh
  have h1 : z ≠ 1 := fun h => by
    have hh := congrArg Fin.val h
    simp [z] at hh
  have hz : costs k z = wall (k+3) := by simp [costs,heights,h0,h1]
  have h := inside_width (costs k) z 0
  rw [hz,show costs k 0 = 0 by simp [costs,heights],sub_zero] at h
  exact (wall_large (by omega : 1 ≤ k+3)).trans h

/-- These are instances on the connected complete graph satisfying all the
shape hypotheses. The terminal basis state is single-peaked even in the weak sense. -/
theorem admissible (k : ℕ) :
    (graph k).Connected ∧ IsSingleBasin (graph k) (costs k) ∧
    AtLeast (costs k) 0 1 ∧ pathGap (graph k) (costs k) 1 = 1 ∧
    (∀ r ∈ Ico (0:ℝ) 1, PeakedAt (graph k) (costs k) r) ∧
    IsSinglePeaked (graph k) (Pi.single 0 (1:ℝ)) ∧
    (∀ r ∈ Icc (0:ℝ) 1, 1/4 ≤ pathGap (graph k) (costs k) r) := by
  have h := instance_data (show (0 : Fin (k+3)) ≠ 1 from zero_ne_one)
  simp only [Fintype.card_fin] at h
  exact h

/-- Both the physical equation and the success estimate hold at the same duration. -/
theorem finite_time (k : ℕ) (hT : 0 < T) :
    let u := physical (graph k) (costs k) profile T
    u 0 = uniform (Sites k) ∧
    (∀ t, HasDerivAt u ((-Complex.I) • operator (graph k) (costs k) (profile (t/T)) (u t)) t) ∧
    (∀ t, ‖u t‖ = 1) ∧
    result k T = ‖u T 0‖^2 ∧ result k T ≤ 3/size k + 4*T/(size k)^7 := by
  obtain ⟨hi,hd,hn,hf⟩ := execution (graph k) (costs k) profile_properties.1.continuous hT
  refine ⟨hi,hd,hn,hf 0,?_⟩
  have h := collapse (graph k) (show (0 : Fin (k+3)) ≠ 1 from zero_ne_one) hT.le
  simp only [Sites,Fintype.card_fin] at h
  exact h

end Escape

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
