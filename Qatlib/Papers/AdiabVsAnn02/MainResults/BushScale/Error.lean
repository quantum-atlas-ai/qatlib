/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.CubicCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Joint control of full tracking and actual endpoint success
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}

open LinearEvolution
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open scoped Matrix.Norms.L2Operator
variable {T c : ℝ}

/-- At prescribed leakage below one, the true physical state remains
near the instantaneous ground line and reads out the satisfying assignment
with the corresponding quadratic probability guarantee. -/
theorem tracks_and_reads (hT : 0 < T) (hε : ε < 1)
    (hc : Data.cost (path n).g ‖(path n).B‖ ≤ ε*T) :
    Follows n 1 T (2*ε) ∧ 1-ε^2 ≤ success n T ∧ success n T ≤ 1 := by
  have hl (s) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      ‖(path n).P s (run n 1 T s)-run n 1 T s‖ ≤ ε := by
    have hh := (path n).duration hs hT hc (begins n) (ket_unit (uniform_unit n))
    rw [show (path n).H = generator n 1 from funext (path_eq n)] at hh
    exact hh
  rw [success_eq n hT]
  refine ⟨?_,readout _ (run_unit n 1 T 1) (hl _ (Set.right_mem_Icc.mpr zero_le_one))⟩
  intro t h
  have hs : t/T ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg h.1 hT.le,(div_le_one hT).mpr h.2⟩
  obtain ⟨x,hx,c,hc⟩ := projected_line hs (run n 1 T (t/T))
  have he := hl _ hs
  rw [hc,norm_sub_rev] at he
  obtain ⟨a,ha,hh⟩ := phase (run_unit _ _ _ _) (ket_unit hx.1) hε he
  refine ⟨_,expands_ground hs hx,a,ha,?_⟩
  rw [elapsed,evolution_full,← expand_ket,← map_smul,← map_sub,expand_norm]
  exact hh

/-- The prefactor and size threshold are independent of the target
accuracy and the choice of any larger physical runtime. -/
theorem cubic_time : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ ε ∈ Set.Ioo (0:ℝ) 1, ∀ T : ℝ, c*N n^3/ε ≤ T →
      Follows n 1 T (2*ε) ∧ 1-ε^2 ≤ success n T ∧ success n T ≤ 1 := by
  obtain ⟨c,hc,he⟩ := error_numerator
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with n hn
  intro ε hε T ht
  have hN := size_pos n
  have hp := hε.1
  have hT := lt_of_lt_of_le (by positivity) ht
  exact tracks_and_reads hT hε.2 (hn.trans (by rw [mul_comm ε];exact (div_le_iff₀ hp).mp ht))

/-- In particular a quartic duration gives inverse-size uniform tracking
and inverse-square failure probability. -/
theorem quartic_time : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, c*N n^4 ≤ T →
    Follows n 1 T (2/N n) ∧ 1-(1/N n)^2 ≤ success n T ∧ success n T ≤ 1 := by
  obtain ⟨c,hc,he⟩ := cubic_time
  refine ⟨c,hc,?_⟩
  filter_upwards [he,eventually_ge_atTop 1] with n hn hv
  intro T ht
  have hh : 1/N n ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨one_div_pos.mpr (size_pos n),(div_lt_one (size_pos n)).mpr
      (by unfold N;exact lt_add_of_pos_left 1 (by positivity))⟩
  have hd : c*N n^3/(1/N n) ≤ T := by
    rw [one_div,div_inv_eq_mul]
    exact (show c*N n^3*N n = c*N n^4 by ring).trans_le ht
  simpa only [← mul_div_assoc,mul_one] using hn _ hh T hd

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
