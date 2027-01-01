/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PackedDirection
public import Qatlib.Papers.WongMultimark16.Search.Physical.PackedArrow
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The g and b eigenstate combinations in Figure 6b

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n s d k : ℕ} {i : Label m} {u v : Vertex m} {γ : ℝ}


namespace PackedDiagram

/-- The correction to the ordinary white class is small. -/
theorem g_distance (e : Fin 2 ↪ Label m) (hm : 3 ≤ m) :
    ‖flat m - (data m).embed (paint (special e) table) (ket 6)‖ ≤ (ρ m)^2 + 4*ρ m := by
  have h := realize e hm
  have hg : (classes (paint (special e) table) {6}).card = (m-1)*(m-1-1) := by
    rw [h.event_size]
    simp [Diagram.size,data]
    omega
  have he := bulk_distance (q := 1) hm hg
  rw [← h.basis,Nat.cast_one,show 2*((1:ℝ)+1) = 2^2 by norm_num,
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)] at he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (start m) _).trans (add_le_add ?_ ?_)
  · rw [norm_sub_rev]
    exact flat_error (by omega)
  linarith

/-- Uniform finite-size errors on the normalized physical combinations. -/
theorem directions (e : Fin 2 ↪ Label m) (hm : 3 ≤ m) {a : ℝ}
    (ha : 0 < a) (hc : a ≤ 1/4) (ht : 64*ρ m ≤ (a/2)^2) :
    Directions (generator (packed (e 0) (lastMark e)) (1+3/m)) (-(m:ℝ)-3) (ρ m)
      (a/2*ρ m) a ((data m).embed (paint (special e) table) (ket 6))
      ((data m).embed (paint (special e) table) (ket 1)) := by
  have hv : (lastMark e).1 ≠ e 0 := e.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
  have hp : 0 < m := by omega
  have hu := full_directions hp hv (half_pos ha) (by linarith) ht
  have hb := (norm_sub_le_norm_sub_add_norm_sub (fullMode (e 0)) (club (e 0)) _).trans
    (add_le_add (full_target hp (e 0)).le (b_distance e hm))
  refine (hu.change (g_distance e hm) hb).mono ?_
  have hh : (ρ m)^2 ≤ ρ m := by nlinarith [rho_le hp,rho_pos hp]
  nlinarith

/-- Asymptotic proportionality, with the physical energy shift retained. -/
theorem limiting {a : ℝ} (ha : 0 < a) (hc : a ≤ 1/4) :
    ∀ᶠ m : ℕ in atTop, ∀ e : Fin 2 ↪ Label m,
    Directions (generator (packed (e 0) (lastMark e)) (1+3/m)) (-(m:ℝ)-3) (ρ m)
      (a/2*ρ m) a ((data m).embed (paint (special e) table) (ket 6))
      ((data m).embed (paint (special e) table) (ket 1)) := by
  have hs := rho_limit.const_mul 64
  rw [mul_zero] at hs
  filter_upwards [eventually_ge_atTop 3,hs.eventually_lt_const
    (show (0:ℝ)<(a/2)^2 by positivity)] with m hm ht
  exact fun e => directions e hm ha hc ht.le

end PackedDiagram

end Qatlib.Papers.WongMultimark16.Search.Physical
