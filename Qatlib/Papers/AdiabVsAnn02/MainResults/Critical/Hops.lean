/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Tilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Directional coefficients after factoring out the moving root vector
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

/-- Left coupling in the transformed row. -/
def leftHop (n i : ℕ) (s : ℝ) (b : Fin 2) :=
  drive s*prevEdge n i*tilt n i s b 1

/-- Coupling to the layer of one higher weight. -/
def rightHop (n i : ℕ) (s : ℝ) (b : Fin 2) :=
  drive s*edge n i*tilt n i s b (-1)

/-- The full on-site potential after the local change of amplitude. -/
def site (n i : ℕ) (s : ℝ) (b : Fin 2) :=
  block n i s-(leftHop n i s b+rightHop n i s b)

/-- Sum bound for the adjacent physical links. -/
theorem link_sum (hn : 1 ≤ n) (hi : i ≤ n) : prevEdge n i+edge n i ≤ N n := by
  have he := mul_le_mul_of_nonneg_left (span_le (Set.Ioo_subset_Icc_self (pos_range hi)))
    (size_pos n).le
  exact (link_comparison hn hi).2.trans (by unfold middle;linarith only [he])

/-- The remainder in a weighted single-link approximation is at most
half the inverse total transverse field. -/
theorem hop_remainder (i : ℕ) (hs : s ∈ Set.Ico (0:ℝ) 1) (b : Fin 2)
    (ht : |t| = 1) (hz : z ∈ Set.Icc (0:ℝ) (N n)) :
    drive s*z*tilt n i s b t-drive s*z+skew n i s b*t*z/(2*N n) ∈
      Set.Icc (0:ℝ) (1/(2*N n*(1-s))) := by
  have hn := size_pos n
  have hc := sub_pos.mpr hs.2
  have he := tilt_remainder n i hs b ht
  have hp : 0 < drive s := half_pos hc
  have hh : drive s*z*tilt n i s b t-drive s*z+skew n i s b*t*z/(2*N n) =
      drive s*z*(tilt n i s b t-1+skew n i s b*t/(N n*(1-s))) := by
    unfold drive
    field_simp
  rw [hh]
  refine ⟨mul_nonneg (mul_nonneg hp.le hz.1) he.1,?_⟩
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hz.2 hp.le) he.2 he.1
    (mul_nonneg hp.le hn.le)).trans
  unfold drive
  exact le_of_eq (by field_simp)

/-- The new amplitudes preserve at least half of both couplings once
the total transverse field is at least two. -/
theorem hop_lower (i : ℕ) (hs : s ∈ Set.Ico (0:ℝ) 1) (b : Fin 2)
    (h : 2 ≤ N n*(1-s)) :
    drive s*prevEdge n i/2 ≤ leftHop n i s b ∧
    drive s*edge n i/2 ≤ rightHop n i s b := by
  have hc := sub_pos.mpr hs.2
  have hp := mul_pos (size_pos n) hc
  have hs' := skew_range n i hs b
  have he (w t : ℝ) (hw : 0 ≤ w) (ht : |t| = 1) :
      drive s*w/2 ≤ drive s*w*tilt n i s b t := by
    have hh : skew n i s b*t/(N n*(1-s)) ≤ 1/2 := by
      rw [div_le_iff₀ hp]
      have ht' : t ≤ 1 := (le_abs_self t).trans_eq ht
      linarith only [h,(mul_le_of_le_one_right hs'.1 ht').trans hs'.2]
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [hh,(tilt_remainder n i hs b ht).1]) (mul_nonneg (half_pos hc).le hw)
  exact ⟨he _ _ (sqrt_nonneg _) (by norm_num),he _ _ (sqrt_nonneg _) (by norm_num)⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
