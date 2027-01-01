/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.SplitShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local response and strict critical-window test in the split phase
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
open Bifurcation

/-- Bounded response to any bounded displacement from the selected well. -/
theorem split_local (g : Setup U S X) (h : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n))
    (hv : Twin s x y) (hs : Tendsto S U (𝓝 s)) (hx : Tendsto X₀ U (𝓝 x))
    (hy : Tendsto Y₀ U (𝓝 y)) :
    LocalPotential U S (unitScale (separation X₀ Y₀)) (origin X₀) := by
  intro I hi hz
  obtain ⟨hd,hr⟩ := split_bounds h g.large
  have ha := hd.position (home_limit hx) hz
  have hu := limited (hv.scale_limit hs hx hy ha (home_open hv.pos))
  have ht := aspect_bound U (separation X₀ Y₀)
  have hf : Limited U (offset (separation X₀ Y₀) (origin X₀) I) := (hz.mul ht).sub hr
  have he := (hu.mul (hf.pow 2)).div tendsto_const_nhds (by norm_num : (0:ℝ) < 5)
  have hl := (g.secants hs hv.stop (origin X₀) (fun n => pos n (I n))).mul ht
  apply ((he.mul (hz.pow 2)).add (hl.mul hz)).congr
  exact (h.and hi).mono fun _ e => (split_shape e.1 e.2).symm

/-- Vanishing aspect ratio makes the second well exactly one normalized
unit away and removes the finite shift on the probe scale. -/
theorem split_response (g : Setup U S X) (h : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n))
    (hv : Twin s x y) (hs : Tendsto S U (𝓝 s)) (hx : Tendsto X₀ U (𝓝 x))
    (hy : Tendsto Y₀ U (𝓝 y)) (hr : Tendsto (aspect (separation X₀ Y₀)) U (𝓝 0))
    (hi : ∀ᶠ n in U, I n ≤ n)
    (hz : Tendsto (coord (unitScale (separation X₀ Y₀)) (origin X₀) I) U (𝓝 (-u))) :
    Tendsto (potential S (unitScale (separation X₀ Y₀)) (origin X₀) I) U
      (𝓝 (doubleScale s x y (home x)*u^2/5)) := by
  have ha := (split_bounds h g.large).1.position (home_limit hx) (limited hz)
  have hp := hv.scale_limit hs hx hy ha (home_open hv.pos)
  have hh : Tendsto (proportion (separation X₀ Y₀)) U (𝓝 1) :=
    tendsto_const_nhds.congr' (EventuallyEq.symm (aspect_zero hr))
  have hf : Tendsto (offset (separation X₀ Y₀) (origin X₀) I) U (𝓝 (-1)) := by
    have ht := (hz.mul hr).sub hh
    rw [mul_zero,zero_sub] at ht
    exact ht
  have hl := (g.secants hs hv.stop (origin X₀) (fun n => pos n (I n))).vanish hr
  have he := (((hp.mul (hf.pow 2)).div_const 5).mul (hz.pow 2)).add (hl.mul hz)
  rw [neg_sq,neg_sq,one_pow,mul_one,zero_mul,add_zero,div_mul_eq_mul_div] at he
  apply he.congr'
  exact (h.and hi).mono fun _ e => (split_shape e.1 e.2).symm

/-- A strict trial bound below the finite lift of the second well.
The inequality applies along arbitrary moving split parameters with
vanishing aspect ratio and separation at most one eighth. -/
theorem split_strict (g : Setup U S X) (h : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n))
    (hv : Twin s x y) (hs : Tendsto S U (𝓝 s)) (hx : Tendsto X₀ U (𝓝 x))
    (hy : Tendsto Y₀ U (𝓝 y)) (hr : Tendsto (aspect (separation X₀ Y₀)) U (𝓝 0))
    (hd : home y-home x ≤ 1/8) :
    ∀ᶠ n in U, cost S (unitScale (separation X₀ Y₀)) (origin X₀) X n < 7*s/5 := by
  obtain ⟨I,u,hu,hi,hz,hp⟩ := (split_bounds h g.large).1.test g hs hv.stop
    (home_limit hx) (home_open hv.pos)
  exact hp _ _ (split_response g h hv hs hx hy hr hi hz)
    (strict_bump (by linarith only [hv.time_lower]) (hv.local_scale hd) hv.kinetic hu)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
