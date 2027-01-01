/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.ModeRecovery
public import Qatlib.Papers.WongMultimark16.Search.Physical.CoherentRows
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full first-stage energy and direction limits at the actual pulse rate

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

/-- The two trial combinations are approximated by actual eigenvectors
to every desired relative precision. The error in the energy is measured
in units of the half-splitting. -/
theorem initial_directions {g : ℕ → ℝ} (hs : tableCounts p k) (hp : 0 < p) (hk : 0 < k)
    (hg : Tuned (firstCenter k) g) (ha : 0 < a) (hc : a ≤ 1/4) :
    ∀ᶠ m : ℕ in atTop, ∀ (R : Finset (Label m)) (F : Finset (Vertex m)),
    R.card = p → Layout R F k →
    Directions (generator F (g m)) (-(m*g m)) (firstCoupling m p k)
      (a*firstCoupling m p k) a (start m) (uniform (rows R)) := by
  have he := ((hg.in_limit p).add ((hg.out_limit p).const_mul (ρ p))).const_mul 4
  simp only [mul_zero,zero_add] at he
  have ht := rho_limit.const_mul (2*(firstCenter k*Real.sqrt p))
  rw [mul_zero] at ht
  have hz : 0 < a*(firstCenter k*Real.sqrt p)*(a/2) := by
    have := firstCenter_pos k
    positivity
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (k+2),hg.near hk,
    ht.eventually_lt_const zero_lt_one,(pair_loss_limit p k).eventually_lt_const
      (by positivity : 0 < a/2),he.eventually_lt_const hz] with m hm hn hb h₁ h₂ h₃
  rintro R F rfl h
  exact h.first_directions hm hp hk (h.coherent hs hn) hb ha hc h₁.le h₂.le h₃.le

end Qatlib.Papers.WongMultimark16.Search.Physical
