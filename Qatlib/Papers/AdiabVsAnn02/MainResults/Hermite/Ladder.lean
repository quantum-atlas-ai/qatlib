/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Entrywise convergence to the harmonic coordinate recurrence
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}
variable {A B : Sheet}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)
variable {F G : ℕ → ℕ → ℝ}

/-- The two exact spin couplings divided by the square root of size. -/
theorem links_normalized (n i : ℕ) :
    prevEdge n i/radius n = √((i:ℝ)*(1-i/N n)) ∧
    Coherent.edge n i/radius n = √(((i:ℝ)+1)*(1-((i:ℝ)+1)/N n)) := by
  have hp := (size_pos n).le
  rw [prevEdge,Coherent.edge,radius,← sqrt_div' _ hp,← sqrt_div' _ hp]
  constructor <;> congr 1 <;> unfold N <;> field_simp <;> ring

/-- The incoming and outgoing couplings tend to the two square-root ladder factors. -/
theorem link_limits (hU : (U : Filter ℕ) ≤ atTop) (i : ℕ) :
    Tendsto (fun n => prevEdge n i/radius n) U (𝓝 √(i:ℝ)) ∧
    Tendsto (fun n => Coherent.edge n i/radius n) U (𝓝 √((i:ℝ)+1)) := by
  have h (x : ℝ) : Tendsto (fun n => √(x*(1-x/N n))) U (𝓝 √x) := by
    have hh := ((((tendsto_const_nhds (x := x)).div_atTop (size_top hU)).const_sub 1).const_mul x).sqrt
    simpa only [sub_zero,mul_one] using! hh
  exact ⟨(h _).congr' (Eventually.of_forall fun _ => (links_normalized _ _).1.symm),
    (h _).congr' (Eventually.of_forall fun _ => (links_normalized _ _).2.symm)⟩

/-- Coefficientwise convergence on a fixed ultrafilter of sizes. -/
def Rows (U : Ultrafilter ℕ) (F : ℕ → ℕ → ℝ) (f : ℕ → ℝ) :=
  ∀ i, Tendsto (fun n => F n i) U (𝓝 (f i))

/-- The limiting coordinate operator in the number basis. -/
def ladder (σ : ℝ) (f : ℕ → ℝ) (i : ℕ) :=
  -σ*(√(i:ℝ)*f (i-1)+√((i:ℝ)+1)*f (i+1))

/-- The finite tridiagonal action converges along any coefficientwise
convergent family. No upper bound on the support is required. -/
theorem Rows.op (h : Rows U F f) (hU : (U : Filter ℕ) ≤ atTop) (σ : ℝ) :
    Rows U (fun n => Hermite.op n σ (F n)) (ladder σ f) := by
  intro i
  obtain ⟨hl,hr⟩ := link_limits hU i
  have hh := ((hl.mul (h (i-1))).add (hr.mul (h (i+1)))).const_mul (-σ)
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  change -σ*(prevEdge n i/radius n*F n (i-1)+Coherent.edge n i/radius n*F n (i+1)) =
    Hermite.op n σ (F n) i
  rw [Hermite.op]
  ring

/-- The limiting linear residual. -/
def Sheet.firstRow (A : Sheet) (f : ℕ → ℝ) (i : ℕ) :=
  ladder A.width f i-A.center*f i

/-- The limiting quadratic residual. -/
def Sheet.secondRow (A : Sheet) (f : ℕ → ℝ) (i : ℕ) :=
  ladder A.width (ladder A.width f) i-A.shift*f i

/-- Convergence of both residuals follows directly from the finite bandwidth. -/
theorem Rows.pair (h : Rows U F f) (hU : (U : Filter ℕ) ≤ atTop) (A : Sheet) :
    Rows U (fun n => A.line n (F n)) (A.firstRow f) ∧
      Rows U (fun n => A.square n (F n)) (A.secondRow f) := by
  have hh := h.op hU A.width
  exact ⟨fun i => (hh i).sub ((h i).const_mul _),
    fun i => (hh.op hU A.width i).sub ((h i).const_mul _)⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
