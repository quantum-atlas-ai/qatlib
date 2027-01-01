/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushComparison
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cauchy estimates for position moments across different dimensions

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {A B D : ℕ → ℝ} {P : Doublet n a} {Q : Doublet m b}


/-- One constant controls both the vector error and the position-coefficient error. -/
def momentCap (k : ℕ) := 4*normCap k*5*defectCap+cap (rateBound envelope k)

/-- Positivity for rescaling estimates. -/
theorem momentCap_pos (k : ℕ) : 0 < momentCap k := by
  have hu := norm_pos k
  have hv : 0 < defectCap := cap_pos _
  have hw := cap_pos (rateBound envelope k)
  unfold momentCap
  positivity

/-- A reciprocal-length estimate uniform in the larger dimension, including
all amplitudes beyond the occupation cutoff of the smaller matrix. -/
theorem Ready.moments (hn : Ready n) (hm : Ready m) (h : n ≤ m) (ha : Band a)
    (P : Doublet n a) (D : Doublet m a) (q : Bool) (k : ℕ) :
    |moment m k (D.vec q)-moment n k (P.vec q)| ≤ momentCap k/N n := by
  obtain ⟨f,hf,hs⟩ := short_dual n (P.vec q)
  obtain ⟨g,hg⟩ := dual_exists m f
  have hp := (hn.all _ ha P).1
  have hd := (hm.all _ ha D).1
  have hr := hp.accurate h hf hs hg
  have ht := hd.error_mass (hn.aligned hm ha P q) hr
  have hv : 5*(defectCap/N n) ∈ Set.Icc (0:ℝ) 0.5 :=
    ⟨by linarith only [hn.small.1],by linarith only [hn.small.2]⟩
  have hh := compare_moment (D.unit q) hr.1 (hd.position q k)
    (hp.cross_power hf hs hg k) hv ht
  refine (abs_sub_le _ (moment m k g) _).trans ?_
  refine (add_le_add hh (hp.transported h hf hs hg k)).trans_eq ?_
  rw [momentCap]
  ring

/-- Existence of an ordinary limit value with a rate for *every* sufficiently
large spin, obtained by comparing with a single unbounded subnet. -/
theorem moment_exists (a : ℝ) (q : Bool) (k : ℕ) :
    ∃ x : ℝ, Band a → |x| ≤ normCap k ∧
      ∀ n, Ready n → ∀ P : Doublet n a, |moment n k (P.vec q)-x| ≤ momentCap k/N n := by
  by_cases ha : Band a
  · let U := Ultrafilter.of (atTop : Filter ℕ)
    have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
    let D := fun m : ℕ => states (m+1) (by omega) a
    let F := fun m => moment (m+1) k ((D m).vec q)
    have ht := (tendsto_add_atTop_nat 1).mono_left hU
    have hv := ht.eventually ready
    have hr : ∀ᶠ m in U, F m ∈ Set.Icc (-normCap k) (normCap k) :=
      hv.mono fun m h => abs_le.mp (((h.all _ ha (D m)).1).moment_bound q k)
    obtain ⟨x,hx,hf⟩ := ActionRate.compact_limit hr
    refine ⟨x,fun _ => ⟨abs_le.mpr hx,fun n hn P => ?_⟩⟩
    rw [abs_sub_comm]
    refine le_of_tendsto ((hf.sub_const _).abs) ?_
    filter_upwards [hv,ht.eventually (eventually_ge_atTop n)] with m hm h
    exact hn.moments hm h ha P (D m) q k
  exact ⟨0,fun h => (ha h).elim⟩

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
