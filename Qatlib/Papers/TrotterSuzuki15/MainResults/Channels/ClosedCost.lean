/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.ClosedTower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Closed-operator reading of the numerical test for a fixed state
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}
open SourceTermCount

/-- Norm measurements made using graph closures taken after
each full nested operator has been formed. -/
def closedReadings (k : ℕ) : Set ℝ :=
  {d | ∃ (i : Fin 2) (xs : List (Fin 2)), xs.length = k ∧
    ∃ s ∈ Icc 0 clock, ∃ v, (evolution s mixture,v) ∈ closure (nestedGraph i xs) ∧ d = ‖v‖}

/-- Unique values and attained maxima of the closed operators
at each series depth. -/
theorem closed_max (hk : 2 ≤ k) : IsGreatest (closedReadings k) 0 := by
  constructor
  · refine ⟨0,List.replicate k 0,List.length_replicate,0,⟨le_rfl,by linarith [clock_range.1]⟩,
      0,?_,(norm_zero).symm⟩
    rw [closed_zero _ _ (by simpa using hk)]
    rfl
  rintro d ⟨i,xs,hx,s,_,v,hv,rfl⟩
  rw [closed_zero _ _ (by omega)] at hv
  change v = 0 at hv
  rw [hv,norm_zero]

/-- Exact maxima for this graph-closure reading. -/
def closedProfile (k : ℕ) := sSup (closedReadings k)

/-- The graph-closure convention gives a convergent series
of value zero at every positive order and segment count. -/
theorem closed_series (hp : 0 < p) (r : ℕ) :
    Converges (2*p) (Wall.size p) r clock closedProfile ∧
    Trajectory.budget (2*p) (Wall.size p) r clock closedProfile = 0 := by
  have h (j : ℕ) : closedProfile (2*p+j) = 0 := (closed_max (by omega)).csSup_eq
  simp only [Converges,Trajectory.budget,h,mul_zero,summable_zero,tsum_zero,and_self]

/-- With graph closures in the series, no fixed number of pulses
can meet all precisions on this fixed input despite the vanishing
series. The stronger common-domain reading is addressed by the
separate finite-channel input sequence. -/
theorem closed_obstruction (hp : 0 < p) (r : ℕ) :
    Fixed ∧ ‖mixture‖ = 1 ∧
    Converges (2*p) (Wall.size p) r clock closedProfile ∧
    Trajectory.budget (2*p) (Wall.size p) r clock closedProfile = 0 ∧
    ∃ η > 0, ∀ xs : List (Gate Space), (∀ G ∈ xs, Legal G) →
      xs.length ≤ r*Wall.size p → ∀ c : ℂ, ‖c‖ = 1 →
        η < ‖c • evolution clock mixture - product xs mixture‖ := by
  obtain ⟨n,hn⟩ := (large_resolution.eventually
    (eventually_gt_atTop (8*((r*Wall.size p:ℕ):ℝ)))).exists
  obtain ⟨hc,hb⟩ := closed_series hp r
  refine ⟨fixed,mixture_norm,hc,hb,tolerance n,tolerance_pos _,fun xs hw hl c hh =>
    lt_of_not_ge (fun he => ?_)⟩
  have hh' : (xs.length:ℝ) ≤ ((r*Wall.size p:ℕ):ℝ) := by exact_mod_cast hl
  have hx := le_self_pow₀ (resolution_ge n) (by decide : 4 ≠ 0)
  linarith only [mixed_lower n xs hw hh he,hh',hx,hn]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
