/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.DistinctPeaks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Localization of any exponentially narrow physical gap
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

variable {r : ℝ}

/-- The macroscopic location of every exponentially large obstruction is
the unique scalar switching time, and both maxima approach its wells. -/
theorem bottleneck_limit (hw : Wells q t θ φ) (hq : 3 ≤ q)
    (hU : (U : Filter ℕ) ≤ atTop) (hr : 0 < r)
    (hp : ∀ᶠ n in U, Bottleneck q n (S n) (X n) (I n) (J n) (P n) (exp (n*r))) :
    Tendsto S U (𝓝 t) ∧
    Tendsto (fun n => position n (I n)) U (𝓝 (weight θ)) ∧
    Tendsto (fun n => position n (J n)) U (𝓝 (weight φ)) := by
  have hm := hp.mono fun _ h => h.1
  obtain ⟨s,hs,ht⟩ := compact_limit (hm.mono fun n h =>
    (show S n ∈ Set.Icc (0:ℝ) 1 from ⟨h.time.1,h.time.2.le⟩))
  obtain ⟨hs',hi,hj⟩ := two_peaks hU hr ht hs.2 hp
  obtain ⟨a,_,ha⟩ := site_limit hU (hi.mono fun _ h => h.1)
  obtain ⟨b,_,hb⟩ := site_limit hU (hj.mono fun _ h => h.1)
  have hu := peak_limit hU ht hm hi ha
  have hv := peak_limit hU ht hm hj hb
  have hab : a ≤ b := limit_order ha hb
    (hp.mono fun _ h => h.2.2.1.1.trans h.2.2.1.2.le)
  have hn : a < b := hab.lt_of_ne fun e => by
    subst b
    exact no_collapse hU hr ht hs' hp (internal ⟨hs.1,hs'⟩ hu) ha hb
  obtain ⟨e,e₁,e₂⟩ := identify hw hq hs hu hv hn
  rw [e] at ht
  rw [e₁] at ha
  rw [e₂] at hb
  exact ⟨ht,ha,hb⟩

/-- A path sequence with any fixed positive exponential rate necessarily
converges to the scalar switching time. -/
theorem narrow (hw : Wells q t θ φ) (hq : 3 ≤ q) (hU : (U : Filter ℕ) ≤ atTop)
    (hr : 0 < r) (hs : ∀ᶠ n in U, S n ∈ Set.Ico (0:ℝ) 1)
    (hg : ∀ᶠ n in U, symGapAt q n (S n) < exp (-(n*r))) : Tendsto S U (𝓝 t) := by
  have ht := absorb hU tendsto_const_nhds (half_lt_self hr) 4 4
  have he : ∀ᶠ n in U,
      ∃ x i j k, Bottleneck q n (S n) x i j k (exp (n*(r/2))) := by
    filter_upwards [(eventually_ge_atTop 4).filter_mono hU,ht,hs,hg] with n hn hh hs' hg'
    refine bottleneck_exists hn hq hs' (exp_pos _).le ?_
    have hp := symmetric_positive_at hq (by omega : 3 ≤ n) hs'.2.le
    apply (mul_le_mul_of_nonneg_right hh hp.le).trans_lt
    rw [exp_neg] at hg'
    have ht' := mul_lt_mul_of_pos_left hg' (exp_pos ((n:ℝ)*r))
    rwa [mul_inv_cancel₀ (exp_pos _).ne'] at ht'
  obtain ⟨X,hx⟩ := ActionRate.select he
  obtain ⟨I,hi⟩ := ActionRate.select hx
  obtain ⟨J,hj⟩ := ActionRate.select hi
  obtain ⟨K,hk⟩ := ActionRate.select hj
  exact (bottleneck_limit hw hq hU (half_pos hr) hk).1

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
