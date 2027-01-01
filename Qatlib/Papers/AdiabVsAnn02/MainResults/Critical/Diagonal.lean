/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Poincare
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A growing sequence of bad constants, if uniform control fails
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {L K P : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}

/-- From failures at arbitrarily large thresholds and sizes, choose a
single moving threshold going to infinity along an ultrafilter of sizes. -/
theorem diagonal {Q : ℕ → ℕ → Prop} (h : ∀ m, ∃ n, m ≤ n ∧ Q n m) :
    ∃ (U : Ultrafilter ℕ) (K : ℕ → ℕ), (U : Filter ℕ) ≤ atTop ∧
      Tendsto K U atTop ∧ ∀ᶠ n in U, Q n (K n) := by
  classical
  let K (n : ℕ) := Nat.findGreatest (Q n) n
  let F := Filter.comap K atTop
  have hF : F.NeBot := by
    apply Filter.comap_neBot
    intro s hs
    obtain ⟨m,hm⟩ := mem_atTop_sets.mp hs
    obtain ⟨n,hn,he⟩ := h m
    exact ⟨n,hm _ (Nat.le_findGreatest hn he)⟩
  let U := Ultrafilter.of F
  have ht : Tendsto K U atTop := map_le_iff_le_comap.mpr (Ultrafilter.of_le F)
  refine ⟨U,K,?_,ht,?_⟩
  · have hh : Tendsto id U atTop := tendsto_atTop_mono
      (show ∀ n, K n ≤ id n from fun n => Nat.findGreatest_le n) ht
    simpa only [Filter.Tendsto,Filter.map_id] using hh
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  exact Nat.findGreatest_of_ne_zero rfl (Nat.ne_of_gt hn)

/-- A failure of one between-peaks row bound, restricted away from the
terminal window where an independent constant bound is already known. -/
def Failure (n m : ℕ) :=
  ∃ (s : ℝ) (X : Shape) (a b c : Fin 2) (i j p : ℕ),
    Band n s X ∧ (m:ℝ) < N n*(1-s) ∧
    Peak n s X a i ∧ Peak n s X b j ∧ i < p ∧ p < j ∧ (m:ℝ) < (j:ℝ)-i ∧
    ¬Controlled n s X c p ((j:ℝ)-i) m

/-- Excluding a failure for one threshold controls every candidate peak pair
at times with larger total transverse field. -/
theorem no_failure {m : ℕ} {X : Shape} (h : ¬Failure n m) (g : Band n s X)
    (ht : (m:ℝ) < N n*(1-s)) : PeakControl n s X m := by
  intro a b i j _ hi hj
  by_cases hh : (j:ℝ)-i ≤ m
  · exact Or.inl hh
  refine Or.inr fun c p hl hr => ?_
  exact Classical.byContradiction fun he => h ⟨s,X,a,b,c,i,j,p,g,ht,hi,hj,hl,hr,lt_of_not_ge hh,he⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
