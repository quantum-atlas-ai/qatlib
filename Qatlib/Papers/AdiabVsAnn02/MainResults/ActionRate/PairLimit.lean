/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Forbidden
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical balancing parameters and both peak positions converge
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}

/-- The two auxiliary supports are separated at the stated fraction of the lattice. -/
theorem support_split (hn : 0 < n) (hi : i ≤ cut n) (hj : cut n < j) :
    position n i ≤ 37/80 ∧ 37/80 ≤ position n j := by
  unfold cut at hi hj
  have h₁ : (80:ℝ)*i ≤ 37*n := by exact_mod_cast (show 80*i ≤ 37*n by omega)
  have h₂ : (37:ℝ)*n ≤ 80*j := by exact_mod_cast (show 37*n ≤ 80*j by omega)
  unfold position
  constructor
  · exact (div_le_iff₀ (by positivity)).mpr (by linarith only [h₁])
  · exact (le_div_iff₀ (by positivity)).mpr (by linarith only [h₂])

/-- Any sequence of finite balancing pairs along a cofinal ultrafilter
selects the proved transition and its two specific wells. -/
theorem pair_limit (hw : Wells q t θ φ) (hq : 3 ≤ q) (hU : (U : Filter ℕ) ≤ atTop)
    (hp : ∀ᶠ n in U, Pair q n (S n) (X n) (I n) (J n)) :
    Tendsto S U (𝓝 t) ∧
    Tendsto (fun n => position n (I n)) U (𝓝 (weight θ)) ∧
    Tendsto (fun n => position n (J n)) U (𝓝 (weight φ)) := by
  have hm := hp.mono fun _ h => h.1
  have hi := hp.mono fun _ h => h.2.1
  have hj := hp.mono fun _ h => h.2.2.1
  obtain ⟨s,hs,ht⟩ := compact_limit (hm.mono fun n h =>
    (show S n ∈ Set.Icc (0:ℝ) 1 from ⟨h.time.1,h.time.2.le⟩))
  obtain ⟨a,_,ha⟩ := site_limit hU (hi.mono fun _ h => h.1)
  obtain ⟨b,_,hb⟩ := site_limit hU (hj.mono fun _ h => h.1)
  have hu := peak_limit hU ht hm hi ha
  have hv := peak_limit hU ht hm hj hb
  have he := hp.mono fun _ h =>
    support_split (lt_of_lt_of_le (by norm_num : 0 < 4) h.1.1) h.2.2.2.1 h.2.2.2.2.1
  have h₁ : a ≤ 37/80 := le_of_tendsto ha (he.mono fun _ h => h.1)
  have h₂ : 37/80 ≤ b := ge_of_tendsto hb (he.mono fun _ h => h.2)
  have hs' : 0 < s := hs.1.lt_of_ne fun e => by
    subst s
    linarith only [initial_best hu,h₁]
  have h₃ := right_of_cut hq hs' hv h₂
  obtain ⟨e,e₁,e₂⟩ := identify hw hq hs hu hv (by linarith only [h₁,h₃])
  rw [e] at ht
  rw [e₁] at ha
  rw [e₂] at hb
  exact ⟨ht,ha,hb⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
