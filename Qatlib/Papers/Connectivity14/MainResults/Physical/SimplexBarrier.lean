/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexHigh
public import Qatlib.Papers.Connectivity14.MainResults.Physical.ScheduleBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform time obstruction for piecewise-constant simplex searches

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Simplex

variable {i j l o p q : Label m} {u v w z : Vertex m}

/-- At any real jumping rate there is a reference state close to the
actual uniform input with residual at most 6/M^(3/2). -/
theorem approximate_mode (hm : 0 < m) (u : Vertex m) (γ : ℝ) :
    ∃ (v : Vec m) (E : ℝ), ‖start m - v‖ ≤ 2*ρ m ∧
      ‖op (search u γ) v - (E:ℂ) • v‖ ≤ 6*(ρ m)^3 := by
  rcases le_or_gt |γ| (2/(m:ℝ)) with h|h
  · refine ⟨outside u,energy m γ,outside_close hm u,(limited hm u h).trans ?_⟩
    linarith [pow_nonneg (rho_pos hm).le 3]
  obtain ⟨q,hq,hb,hg⟩ := adjust hm h
  exact ⟨adjusted u q,energy m γ,adjusted_close hm u hb,adjusted_error hm u hq hg⟩

/-- The marked amplitude of the true initial state. -/
theorem entry_small (hm : 0 < m) (u : Vertex m) : ‖start m u‖ ≤ ρ m := by
  have hp := rho_pos (show 0 < m*(m+1) by positivity)
  rw [start_at,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  unfold ρ
  apply inv_anti₀ (by positivity)
  exact Real.sqrt_le_sqrt (by exact_mod_cast (show m ≤ m*(m+1) by nlinarith))

/-- No bounded-amplitude hypothesis on any of the piecewise-constant rates.
Cost accounts for every segment, through the last physical evolution. -/
theorem any_rates (hm : 0 < m) (u : Vertex m) (L : List Pulse) :
    ‖run (search u) L (start m) u‖ ≤ (4*L.length+1:ℝ)*ρ m + elapsed L*(6*(ρ m)^3) := by
  have he := finite_switches (hermitian u) u L (start m) (approximate_mode hm u)
  linarith [entry_small hm u]

/-- If all rates are at most B/M in magnitude there is no dependence
on the number of switches. -/
theorem bounded_rates (hm : 0 < m) (u : Vertex m) (L : List Pulse)
    (h : ∀ p ∈ L, |p.1| ≤ b/(m:ℝ)) :
    ‖run (search u) L (start m) u‖ ≤ 2*ρ m + elapsed L*(2*b*(ρ m)^3) := by
  have he := common_mode (ε:=2*b*(ρ m)^3) (hermitian u) u L (start m) (outside u)
    (fun p hp => ⟨_,limited hm u (h p hp)⟩)
  rw [outside_at,norm_zero,add_zero] at he
  exact he.trans (add_le_add_left (outside_close hm u) _)

/-- Without a rate cap, the time integral of |γ| controls all the
inter-clique transport from the outside comparison state. -/
theorem integrated (hm : 0 < m) (u : Vertex m) (L : List Pulse) :
    ‖run (search u) L (start m) u‖ ≤ 2*ρ m + Physical.action L*(2*ρ m) := by
  let price := fun p : Pulse => p.2.val*(|p.1| * ρ m*2)
  have hs : ∀ p ∈ L, ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖walk (search u p.1) p.2.val (outside u)-z • outside u‖ ≤ price p := by
    intro p _
    exact ⟨phase (energy m p.1) p.2.val,phase_norm _ _,
      approximate (hermitian _ _) p.2.property (outside_error hm u p.1)⟩
  have he := amplitude (hermitian u) u L (start m) (outside u) price hs
  have hc : charge price L = Physical.action L * (2*ρ m) := by
    clear he hs
    induction L with
    | nil => simp [Physical.action,charge]
    | cons p L ih =>
      rw [show charge price (p::L) = price p + charge price L by simp [charge],
        show Physical.action (p::L) = p.2.val*|p.1| + Physical.action L by
          simp [Physical.action,charge],ih]
      dsimp [price]
      ring
  rw [hc,outside_at,norm_zero,add_zero] at he
  exact he.trans (add_le_add_left (outside_close hm u) _)

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
