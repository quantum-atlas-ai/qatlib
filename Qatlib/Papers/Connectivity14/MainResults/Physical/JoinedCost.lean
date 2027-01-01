/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedLower
public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedLimit
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The upper and lower square-root bounds use the same vertex count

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

namespace Joined

variable {i j l : Fin m} {p q : Bool} {z : ℂ}

/-- Any instance at a sufficiently large size gives a one-shot success
probability of at least 1/4 under both conventions. -/
theorem one_shot :
    ∀ᶠ m : ℕ in atTop, ∀ i j : Fin m, i ≠ j →
      1/4 ≤ success (adjacencySearch j i) i ∧ 1/4 ≤ success (laplacianSearch j i) i := by
  have ht := tendsto_natCast_atTop_atTop.const_div_atTop (6*Real.pi)
  refine (ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)).mono fun m h i j hi => ?_
  obtain ⟨ha,hb⟩ := actual hi
  rw [abs_le] at ha hb
  constructor <;> linarith

/-- Existence of genuine adjacency instances for all sufficiently large
sizes and the limiting one-shot probability. -/
theorem family :
    ∃ f, (∀ᶠ m : ℕ in atTop, ∃ i j : Fin m, i ≠ j ∧
      f m = success (adjacencySearch j i) i) ∧ Tendsto f atTop (𝓝 (1/2)) := by
  have he : ∀ m : ℕ, ∃ a, 2 ≤ m → ∃ i j : Fin m, i ≠ j ∧
      a = success (adjacencySearch j i) i := by
    intro m
    by_cases hm : 2 ≤ m
    · let i : Fin m := ⟨0,by omega⟩
      let j : Fin m := ⟨1,hm⟩
      exact ⟨_,fun _ => ⟨i,j,by simp [i,j],rfl⟩⟩
    exact ⟨0,fun h => (hm h).elim⟩
  choose f hf using he
  have hs := (eventually_ge_atTop 2).mono hf
  refine ⟨f,hs,limit ?_⟩
  refine hs.mono fun m h => ?_
  obtain ⟨i,j,hi,hf⟩ := h
  exact ⟨i,j,hi,.inl hf⟩

/-- A positive fixed number of runs has cost Θ(√N), using N=2m
vertices of the physical register. -/
theorem runtime (hk : 0 < k) :
    Asymptotics.IsTheta atTop (fun m : ℕ => (k:ℝ) * time m)
      (fun m : ℕ => Real.sqrt (Fintype.card (Vertex m))) := by
  have ht : Tendsto (fun m : ℕ => (Fintype.card (Vertex m):ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R:=ℝ))
    intro m
    simp only [card,Nat.cast_mul,Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have he := (joined_runtime_isTheta.comp_tendsto ht).const_mul_left
    (by positivity : (k:ℝ) ≠ 0)
  simpa only [Function.comp_def,← elapsed] using he

/-- Fixed confidence with the corresponding physical duration. -/
theorem repeated {f : ℕ → ℝ} (h : trials f) (he : 0 < ε) :
    ∃ k : ℕ, Asymptotics.IsTheta atTop (fun m : ℕ => (k:ℝ)*time m)
      (fun m : ℕ => Real.sqrt (Fintype.card (Vertex m))) ∧
      ∀ᶠ m in atTop, 1-ε < 1-(1-f m)^k := by
  obtain ⟨k,hk,ha⟩ := confidence h he
  exact ⟨k,runtime hk,ha.mono fun _ hs => hs.1⟩

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
