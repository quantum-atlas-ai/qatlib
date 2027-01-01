/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Tracking
public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Tail

@[expose] public section

/-!
# Adiabatic convergence without an endpoint gap

First choose a cutoff strictly before the end. On its left the maximum
is uniformly isolated. Its right side costs at most twice the length of
the remaining operator path, independently of runtime.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Nontrivial E]

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral Evolution

variable [CompleteSpace E] {A B : E →L[ℂ] E}

private theorem choose_cut (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ Ioo (0 : ℝ) 1, 2 * D * (1-a) < ε := by
  have hc : Continuous (fun a : ℝ => 2 * D * (1-a)) := by fun_prop
  have ht : Tendsto (fun a : ℝ => 2 * D * (1-a)) (𝓝[<] 1) (𝓝 0) := by
    simpa using (hc.continuousWithinAt (x := 1) (s := Iio 1)).tendsto
  exact (Eventually.and (Ioo_mem_nhdsLT zero_lt_one : ∀ᶠ a : ℝ in 𝓝[<] 1, a ∈ Ioo 0 1)
    (ht.eventually (gt_mem_nhds hε))).exists

/-- Along the straight-line evolution, unit inputs approaching the top
eigenspace at time zero yield asymptotically optimal final energy. The
top eigenvalue need be simple only for rescaled times strictly below one. -/
theorem Tracks.final_energy {x : ℝ → E} (h : Tracks A x)
    (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hs : ∀ t ∈ Ico 0 1, SimpleTop (line A B t)) :
    Tendsto (fun τ => energy B (U (line A B) τ 1 (x τ))) atTop (𝓝 (peak B)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨a,⟨ha₀,ha₁⟩,hd⟩ := choose_cut ‖B-A‖ (half_pos hε)
  have hseg := h.segment ha hb ha₀ (fun t ht => hs t ⟨ht.1,ht.2.trans_lt ha₁⟩)
  filter_upwards [Metric.tendsto_nhds.mp hseg.limit _ (half_pos hε)] with τ hτ
  have hn : ‖U (line A B) τ 1 (x τ)‖ = 1 :=
    (state_norm (smooth_line A B).continuous (line_self ha hb) τ (x τ) 1).trans (h.1 τ)
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (energy_le B hn))]
  rw [dist_comm,Real.dist_eq] at hτ
  exact (tail_loss ha hb τ ha₁.le (h.1 τ)).trans_lt
    ((add_lt_add (lt_of_le_of_lt (le_abs_self _) hτ) hd).trans_eq (add_halves ε))

/-- A linear run starting in a maximizing ket approaches the top energy,
including cost functions with multiple maximizers. -/
theorem adiabatic_maximum (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hs : ∀ t ∈ Ico 0 1, SimpleTop (line A B t))
    {v : E} (hv : ‖v‖ = 1) (he : energy A v = peak A) :
    Tendsto (fun τ => energy B (U (line A B) τ 1 v)) atTop (𝓝 (peak B)) :=
  (tracks_constant ha hv he).final_energy ha hb hs

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
