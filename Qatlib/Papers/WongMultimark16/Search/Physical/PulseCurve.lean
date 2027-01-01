/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.OrbitExchange
public import Qatlib.Papers.WongMultimark16.Search.Physical.TwoStage
public import Qatlib.Papers.WongMultimark16.Search.Physical.LastDetuned
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite error envelopes for the two transfer curves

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

/-- A uniform error over the long interval, with both initial
appearances of the corrected input counted. -/
def pathError (m p k : ℕ) (β : ℝ) :=
  firstError m p k β + (ρ m)^2*(1+2*Real.sqrt ((p:ℝ)*k))

/-- Throughout the first pulse the input and the active-clique state
rotate at the stated first-stage frequency. -/
theorem Layout.first_path (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card)
    (hb : Near k (m*γ)) (ht : t ∈ Icc 0 (firstTime m R.card k)) :
    ‖walk (generator F γ) t (start m) -
      rotation (-(m*γ)) (firstCoupling m R.card k) t (start m) (uniform (rows R))‖ ≤
        pathError m R.card k (m*γ) := by
  obtain ⟨hi,ho⟩ := h.first_bounds hm hp hb (γ := γ) rfl
  have he := rotation_bound (generator_hermitian F γ) ht.1 hi ho
  have ha := h.input_bound hm hb
  have hb' := h.output_bound hm hp hb
  rw [norm_sub_rev] at hb'
  have hx := rotation_change ha hb'
    (-(m*γ)) (firstCoupling m R.card k) t
  have hw : ‖walk (generator F γ) t (start m) - walk (generator F γ) t (initialMode F (m*γ))‖ ≤
      (ρ m)^2*(1+2*Real.sqrt ((R.card:ℝ)*k)) := by rwa [input_error]
  rw [norm_sub_rev] at hx
  refine ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hw ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add he hx)))).trans ?_
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2
    (by norm_num : (0:ℝ) ≤ 2)) ((norm_nonneg _).trans hi)
  rw [← mul_assoc (2*firstTime _ _ _),time_scale hm] at hh
  unfold pathError firstError
  linarith only [hh]

/-- Correct detuning gives a vanishing uniform error on the long pulse. -/
theorem Tuned.path_limit {g : ℕ → ℝ} (hg : Tuned (firstCenter k) g) (p : ℕ) :
    Tendsto (fun m => pathError m p k (m*g m)) atTop (𝓝 0) := by
  have h := (rho_limit.pow 2).mul_const (1+2*Real.sqrt ((p:ℝ)*k))
  simpa only [pathError,show (0:ℝ)^2 = 0 by norm_num,zero_mul,add_zero]
    using (hg.first_limit p).add h

end Qatlib.Papers.WongMultimark16.Search.Physical
