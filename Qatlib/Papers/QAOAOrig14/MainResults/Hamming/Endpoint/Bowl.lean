/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Chords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict convexity of the effective potential in the right interval
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow Trap
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n w : ℕ} {s δ : ℝ}

/-- Exactly the prefactor of a coupling, in units of the unscaled square root. -/
def width (n : ℕ) (s : ℝ) := (1-s)*(Nat.choose (n-1) 2:ℝ)/2

/-- Row sum of the confined Hamming Hamiltonian. -/
def floorEnergy (n w : ℕ) (s : ℝ) :=
  onsite 3 n w s + s*penalty n w - width n s * spanEdge n w

/-- The divided difference of the cubic has a definite sign in the last fifth. -/
theorem cost_chord {a b c : ℕ} (hn : 4*n ≤ 5*a) (hab : a < b) (hbc : b < c) :
    ((c:ℝ)-a)*cost13 3 n b < ((c:ℝ)-b)*cost13 3 n a+((b:ℝ)-a)*cost13 3 n c := by
  have ha : (4:ℝ)*n ≤ 5*a := by exact_mod_cast hn
  have hb : (a:ℝ) < b := by exact_mod_cast hab
  have hc : (b:ℝ) < c := by exact_mod_cast hbc
  have hi : 0 < 7*((a:ℝ)+b+c)+9-15*n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := mul_pos (mul_pos (sub_pos.mpr hb) (sub_pos.mpr hc))
    (mul_pos (sub_pos.mpr (hb.trans hc)) hi)
  unfold cost13
  push_cast
  linarith only [hp]

/-- A strict chord bound. The vanishing coupling at the very last layer
is included in the same formula as the interior couplings. -/
theorem floor_chord {a b c : ℕ} (hn : 4*n ≤ 5*a) (hab : a < b) (hbc : b < c)
    (hcn : c ≤ n) (hs : s ∈ Ioc (0:ℝ) 1) :
    ((c:ℝ)-a)*floorEnergy n b s <
      ((c:ℝ)-b)*floorEnergy n a s+((b:ℝ)-a)*floorEnergy n c s := by
  have ht : 0 ≤ width n s :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (Nat.cast_nonneg _)) (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_left (span_chord hab.le hbc.le hcn) ht
  have h₂ := mul_lt_mul_of_pos_left (cost_chord hn hab hbc) hs.1
  have h₃ (w : ℕ) (ha : a ≤ w) : penalty n w = 0 :=
    ite_eq_right (by omega : ¬7*w ≤ 3*n)
  simp only [floorEnergy,h₃ a le_rfl,h₃ b hab.le,h₃ c (hab.trans hbc).le,onsite]
  linarith only [h₁,h₂]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
