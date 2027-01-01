/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.ForkTest
public import Qatlib.Papers.RiemannQITE25.MainResults.TreeChannel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# A single physical probe for all records bypassing a stored join

The two child cuts determine the response at one off-code label.
Together with the corresponding on-code column this gives a probe
of squared norm two. Each bypassing record contributes at least
four times its logical probability in one output row of that probe.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.TreeProbe

open Matrix FlagTree ForkTest FlagObstruction WireSeparation TreeCapacity RecordPartition
open TreeChannel

/-- The two entry products force the off-code response, including the
phases contributed by the writer on all four addresses. -/
theorem ratio {f : Pair → Bool → ℂ} {d : Pair → ℂ} {z : ℂ}
    (h₁ : f (true,true) true * f (false,false) false =
      f (true,false) false * f (false,true) true)
    (h₂ : f (false,true) true * f (false,false) false =
      f (false,true) false * f (false,false) true)
    (he : ∀ u : Pair, f u (u.1 && u.2) * d u = z) (hz : z ≠ 0) :
    f (false,false) true * (d (false,false) * d (true,true)) =
    f (false,false) false * (d (false,true) * d (true,false)) := by
  have h₀ : f (true,true) true * f (false,false) false * f (false,false) false =
      f (true,false) false * (f (false,true) false * f (false,false) true) := by
    rw [h₁,mul_assoc,h₂]
  apply mul_right_cancel₀ (mul_ne_zero hz hz)
  conv_lhs => rw [← show f (false,true) false * d (false,true) *
    (f (true,false) false * d (true,false)) = z * z from
    congrArg₂ (· * ·) (he (false,true)) (he (true,false))]
  conv_rhs => rw [← show f (false,false) false * d (false,false) *
    (f (true,true) true * d (true,true)) = z * z from
    congrArg₂ (· * ·) (he (false,false)) (he (true,true))]
  linear_combination -(d (false,false) * d (true,true) * d (false,true) * d (true,false)) * h₀

variable {W : Type} [DecidableEq W] {T : FlagTree.Tree W} {j : Fork W} [Fintype W]

/-- Off-code test vector on the whole physical input register. -/
def probe (j : Fork W) (d : Pair → ℂ) : Bits W → ℂ :=
  Pi.single (input j (false,false) false) (d (false,true) * d (true,false)) +
  Pi.single (input j (false,false) true) (d (false,false) * d (true,true))

/-- The two distinct probe labels are orthogonal. -/
theorem size (j : Fork W) {d : Pair → ℂ} (hd : ∀ u, ‖d u‖ = 1) :
    ∑ i, ‖probe j d i‖ ^ 2 = 2 := by
  have hn : input j (false,false) false ≠ input j (false,false) true := by
    intro h
    have := congrFun h j.tip
    simp [input] at this
  have he (i : Bits W) : ‖probe j d i‖ ^ 2 =
      (if i = input j (false,false) false then (1:ℝ) else 0) +
      (if i = input j (false,false) true then (1:ℝ) else 0) := by
    by_cases h₁ : i = input j (false,false) false
    · simp [probe,h₁,hn,hd]
    by_cases h₂ : i = input j (false,false) true
    · simp [probe,h₂,hn.symm,hd]
    · simp [probe,h₁,h₂]
  simp only [he, Finset.sum_add_distrib]
  norm_num

variable {J : Type} [Fintype J] {K : J → Map W} {d : Address T → ℂ}

/-- The response bound holds simultaneously for every fine record
whose components fail to connect two sectors at this join. -/
theorem detects {r : ℝ} (hv : Valid T) (hc : Correct T d K r)
    (hd : ∀ x, ‖d x‖ = 1)
    (a : Pair → Address T) (ha : ∀ u : Pair,
      stored T (a u) = input j u (u.1 && u.2) ∧ clean T (a u) = output T j u)
    (k : J) {p : W → W} (hs : ∀ S, Respects p S → Separate S (K k))
    (h : load p j = 0) :
    4 * ‖scalar T d (K k)‖ ^ 2 ≤
      ‖(readout T (K k) *ᵥ probe j (d ∘ a)) (a (false,false))‖ ^ 2 := by
  let f := response T j (K k)
  let g := d ∘ a
  let z := scalar T d (K k)
  have he (u : Pair) : f u (u.1 && u.2) * g u = z := by
    have hm := entry hv hc k (a u)
    rw [(ha u).1,(ha u).2] at hm
    exact hm
  by_cases hz : z = 0
  · change 4 * ‖z‖ ^ 2 ≤ _
    rw [hz,norm_zero]
    norm_num
  obtain ⟨h₁,h₂⟩ := exchanges T hs h
  have hr := ratio h₁ h₂ he hz
  have hm : ‖f (false,false) false‖ = ‖z‖ := by
    have hx := congrArg norm (he (false,false))
    simpa [norm_mul,g,hd] using hx
  have hx : (readout T (K k) *ᵥ probe j g) (a (false,false)) =
      2 * (f (false,false) false * (g (false,true) * g (true,false))) := by
    rw [probe,Matrix.mulVec_add,Pi.add_apply]
    simp only [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,readout,of_apply,(ha (false,false)).2]
    rw [two_mul]
    exact congrArg (_ + ·) hr
  change 4 * ‖z‖ ^ 2 ≤ ‖(readout T (K k) *ᵥ probe j g) (a (false,false))‖ ^ 2
  rw [hx]
  norm_num [norm_mul,hm,g,hd]
  nlinarith

end Qatlib.Papers.RiemannQITE25.MainResults.TreeProbe
