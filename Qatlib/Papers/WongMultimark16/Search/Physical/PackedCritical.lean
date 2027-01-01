/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PackedBlocks
public import Qatlib.Papers.WongMultimark16.Search.Physical.PackedInterval
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Eigenstate and transfer conclusions at the exact B.2 crossing

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

namespace PackedDiagram

open Leading

/-- The leading two directions at the exact radical, retaining the
absolute energy shift. The common color normalization is implicit
in the basis embedding. -/
theorem critical (ha : 0 < a) (hc : a ≤ 1/4) :
    ∀ᶠ m : ℕ in atTop, ∀ e : Fin 2 ↪ Label m,
    Directions (generator (packed (e 0) (lastMark e)) (packedRate (1/m))) (-(m:ℝ)-3) (ρ m)
      (a*ρ m) a ((data m).embed (paint (special e) table) (ket 6))
      ((data m).embed (paint (special e) table) (ket 1)) := by
  have hs := rho_limit.const_mul 64
  rw [mul_zero] at hs
  filter_upwards [eventually_ge_atTop 3,
    hs.eventually_lt_const (show (0:ℝ)<(a/2)^2 by positivity)] with m hm ht
  intro e
  have hp : 0 < m := by omega
  have hv : (lastMark e).1 ≠ e 0 := e.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
  have hr := packed_bounds (by positivity : 0 < (1:ℝ)/m)
  have hu : packedRate (1/(m:ℝ)) ≤ 1+3/m := by
    rw [show 3/(m:ℝ) = 3*(1/m) by ring]
    exact sub_nonneg.mp hr.2.1
  have hd := interval_directions hp hv hr.1 hu (half_pos ha) (by linarith) ht.le
  have hw : |-(m*packedRate (1/m))-(-(m:ℝ)-3)| ≤ a/2*ρ m := by
    refine (radical_center hp).trans ?_
    have h₀ : 5*ρ m ≤ a/2 := by nlinarith [rho_pos hp]
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₀ (rho_pos hp).le
  have hj := hd.center hw
  rw [← add_mul,add_halves] at hj
  have hb := (norm_sub_le_norm_sub_add_norm_sub (fullMode (e 0)) (club (e 0)) _).trans
    (add_le_add (full_target hp (e 0)).le (b_distance e hm))
  refine (hj.change (g_distance e hm) hb).mono ?_
  have hh : (ρ m)^2 ≤ ρ m := by nlinarith [rho_le hp,rho_pos hp]
  nlinarith

/-- At that very rate the complete physical walk reaches the union
of the marked cells in the stated time. -/
theorem critical_success {f : (m : ℕ) → Finset (Vertex m)}
    (hf : ∀ᶠ m in atTop, ∃ e : Fin 2 ↪ Label m, f m = packed (e 0) (lastMark e)) :
    Tendsto (fun m => chance (f m) (walk (generator (f m) (packedRate (1/m)))
      (Real.pi/2 * Real.sqrt m) (start m))) atTop (𝓝 1) := by
  apply packed_success _ packed_tuned
  filter_upwards [hf] with m he
  obtain ⟨e,h⟩ := he
  exact ⟨e 0,lastMark e,e.injective.ne (show (1 : Fin 2) ≠ 0 by decide),h⟩

end PackedDiagram

end Qatlib.Papers.WongMultimark16.Search.Physical
