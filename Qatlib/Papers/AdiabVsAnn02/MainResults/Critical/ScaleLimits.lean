/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Scales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Critical and mesoscopic energy scales in the large-size limit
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

/-- The energy scale stays bounded and is no smaller than the quartic scale. -/
structure Scale (U : Ultrafilter ℕ) (D : ℕ → ℝ) : Prop where
  /-- The physical system diverges in size. -/
  large : (U : Filter ℕ) ≤ atTop
  /-- Lower scale cutoff. -/
  floor : ∀ᶠ n in U, core n ≤ D n
  /-- Upper scale cutoff. -/
  bound : Limited U D

/-- The natural finite-width cutoff is an admissible energy scale. -/
theorem level_scale (hU : (U : Filter ℕ) ≤ atTop) (h : Limited U G) :
    Scale U (fun n => level n (G n)) := by
  refine ⟨hU,Eventually.of_forall fun _ => le_max_left _ _,?_⟩
  obtain ⟨r,hr⟩ := h
  refine ⟨max 1 r,hr.mono fun n hh => ?_⟩
  change |max (core n) (G n)| ≤ max 1 r
  rw [abs_of_pos ((core_pos n).trans_le (le_max_left _ _))]
  exact max_le_max (core_le_one _) ((le_abs_self _).trans hh)

/-- The critical scale tends to zero. -/
theorem core_zero (hU : (U : Filter ℕ) ≤ atTop) : Tendsto core U (𝓝 0) := by
  have hb : Limited U core := ⟨1,Eventually.of_forall fun n => by
    rw [abs_of_pos (core_pos n)];exact core_le_one n⟩
  obtain ⟨a,ha⟩ := hb.limit
  have he : Tendsto (fun n => core n^3) U (𝓝 0) := by
    apply (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop (size_top hU)).congr'
    exact Eventually.of_forall fun n => (div_eq_iff (size_pos n).ne').mpr
      (by linarith only [core_cube n])
  have hx := tendsto_nhds_unique (ha.pow 3) he
  rwa [← show a = 0 from eq_zero_of_pow_eq_zero hx]

/-- Strict positivity of the chosen energy scale. -/
theorem Scale.positive (h : Scale U D) : ∀ᶠ n in U, 0 < D n :=
  h.floor.mono fun n hn => (core_pos n).trans_le hn

/-- The global grid-drift remainder is negligible at every allowed energy scale. -/
theorem Scale.root_mesh (h : Scale U D) :
    Tendsto (fun n => 1/√(N n)/D n) U (𝓝 0) := by
  have hh : Tendsto (fun n => √(core n)) U (𝓝 0) := by
    simpa only [sqrt_zero] using (core_zero h.large).sqrt
  apply squeeze_zero' _ _ hh
  · filter_upwards [h.positive] with n hn
    positivity
  filter_upwards [h.floor,h.positive] with n hn hd
  have hc := core_pos n
  have hp := size_pos n
  apply le_sqrt_of_sq_le
  rw [div_pow,div_pow,one_pow,sq_sqrt hp.le]
  rw [div_le_iff₀ (by positivity : 0 < D n^2),div_le_iff₀ hp]
  linarith only [core_cube n,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hc.le hn 2) (mul_pos hp hc).le]

/-- In units of the chosen energy scale the lattice spacing tends to zero. -/
theorem Scale.mesh (h : Scale U D) :
    Tendsto (fun n => 1/(N n*D n)) U (𝓝 0) := by
  have hu : Tendsto (fun n => √(N n)) U atTop := tendsto_sqrt_atTop.comp (size_top h.large)
  apply (h.root_mesh.div_atTop hu).congr'
  filter_upwards [h.positive] with n hd
  have hp := size_pos n
  have hh := sqrt_pos.mpr hp
  field_simp
  exact (sq_sqrt hp.le).symm

/-- The width vanishes in the original coordinate. -/
theorem Scale.narrow (h : Scale U D) :
    Tendsto (fun n => width n (D n)) U (𝓝 0) := by
  have ht := (h.mesh.div_const 5).sqrt
  simp only [zero_div,sqrt_zero] at ht
  apply ht.congr'
  filter_upwards [h.positive] with n hd
  have hp := size_pos n
  unfold width
  congr 1
  field_simp

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
