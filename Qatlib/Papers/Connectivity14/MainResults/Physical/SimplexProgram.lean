/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Schedule
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexSuccess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A physical switching program and its actual running time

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

/-- The precise two-step evolution, in chronological order. -/
def program (m : ℕ) (γ : ℝ) : List Pulse :=
  [(γ,⟨simplexTime1 m,by unfold simplexTime1; positivity⟩),
   (gammaC2 m,⟨simplexTime2 m,by unfold simplexTime2; positivity⟩)]

/-- The physical execution starts at the full uniform state. -/
theorem execute (u : Vertex m) (γ : ℝ) :
    run (search u) (program m γ) (start m) = output u γ := rfl

/-- The cost is the sum of the two actual durations for every rate choice. -/
theorem duration (m : ℕ) (γ : ℝ) :
    elapsed (program m γ) = simplexTotalTime m := by
  simp [elapsed,charge,program,simplexTotalTime]

/-- Actual vertex count expressed as a real number. -/
theorem count_real (m : ℕ) :
    (Fintype.card (Vertex m):ℝ) = simplexN m := by
  rw [card,Nat.cast_mul,Nat.cast_add,Nat.cast_one,simplexN]

/-- Composition of the two physical stages attains the stated Θ(N^(3/4))
time with N the exact number of physical vertices. -/
theorem runtime (γ : ℕ → ℝ) :
    Asymptotics.IsTheta atTop (fun m : ℕ => elapsed (program m (γ m)))
      (fun m : ℕ => nPow34 (Fintype.card (Vertex m))) := by
  have ht := simplex_total_runtime_isTheta_N.comp_tendsto
    (show Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def,duration,count_real] using ht

/-- Joint operational result for each instance. Both first-stage rates
in the paper satisfy the same uniform finite-size bounds. -/
theorem physical (hm : 3 ≤ m) (u : Vertex m) (h : chosen m γ) :
    (program m γ).length = 2 ∧
    elapsed (program m γ) = Real.pi/4*((m:ℝ)*Real.sqrt m) + Real.pi/2*Real.sqrt m ∧
    |‖⟪blue u,walk (search u γ) (simplexTime1 m) (start m)⟫_ℂ‖^2 - 1| ≤
        (9+23*Real.pi)^2/(m:ℝ) ∧
    |‖run (search u) (program m γ) (start m) u‖^2 - 1| ≤
        (7+25*Real.pi)^2/(m:ℝ) :=
  ⟨rfl,duration m γ,both hm u h⟩

/-- Any sequence of allowed physical runs attains high success at both
specified times while using the stated total evolution time. -/
theorem algorithm (γ : ℕ → ℝ) (h : ∀ m, chosen m (γ m)) (f g : ℕ → ℝ)
    (ht : ∀ᶠ m : ℕ in atTop, ∃ u : Vertex m,
      f m = blueProbability u (γ m) ∧ g m = ‖run (search u) (program m (γ m)) (start m) u‖^2) :
    Tendsto f atTop (𝓝 1) ∧ Tendsto g atTop (𝓝 1) ∧
    Asymptotics.IsTheta atTop (fun m : ℕ => elapsed (program m (γ m)))
      (fun m : ℕ => nPow34 (Fintype.card (Vertex m))) := by
  have he : experiments f g := by
    refine ht.mono fun m hm => ?_
    obtain ⟨u,hu⟩ := hm
    exact ⟨u,γ m,h m,hu⟩
  exact ⟨(converges he).1,(converges he).2,runtime γ⟩

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
