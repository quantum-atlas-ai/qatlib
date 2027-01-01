/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.CompleteFar
public import Qatlib.Papers.WongMultimark16.Search.Physical.Readout
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform-in-time failure and arbitrary sparse mark counts

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {n k : ℕ} {F : Finset (Fin n)} {a b c γ β t ω : ℝ} {x y : EuclideanSpace ℂ (Fin n)}


namespace Complete

/-- Every real-rate generator preserves the physical norm. -/
theorem hermitian (F : Finset (Fin n)) (γ : ℝ) : (search F γ).IsHermitian := by
  have ha : (allOnes n).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp [allOnes]
  have hr : IsSelfAdjoint (-(γ:ℂ)) := by simp [IsSelfAdjoint,RCLike.star_def]
  exact ((ha.sub Matrix.isHermitian_one).smul hr).sub (oracle_hermitian F)

variable {f : (n : ℕ) → Finset (Fin n)} {g : ℕ → ℝ}

/-- For rates beyond the accuracy window the entire probability curve
converges uniformly to zero, including arbitrarily late times. -/
theorem flat_curve (hk : 0 < k) (hf : ∀ᶠ n in atTop, (f n).card = k)
    (hg : ∀ᶠ n in atTop, 0 < g n)
    (hu : Tendsto (fun n => |mismatch n k (g n)|) atTop atTop) (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ t : ℝ, chance (f n) (walk (search (f n) (g n)) t (start n)) < a := by
  have hh := far hk hf hg hu (half_pos ha)
  filter_upwards [hh,hf,(coupling_limit k).eventually_lt_const (half_pos ha),
    eventually_gt_atTop k] with n h hn hc hu'
  intro t
  have ht := (model (hk.trans hu') hk hn (g n))
  have he := chance_norm (f n) ((walk_norm (hermitian (f n) (g n)) t _).trans ht.2.2.2.2.1)
  have hs := observed_bound (contract (f n)) (h.2 t).le
  rw [ht.2.2.1,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (overlap_range hk hu').1,ht.2.2.2.2.2,mul_one] at hs
  exact he.trans_lt (hs.trans_lt (by linarith))

/-- The red curve of Figure 1b remains small for every observation time. -/
theorem wrong_curve (hk : 0 < k) (hf : ∀ᶠ n in atTop, (f n).card = k) (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ t : ℝ, chance (f n) (walk (search (f n) (2/n)) t (start n)) < a := by
  refine flat_curve hk hf ?_ (double_rate hk) ha
  filter_upwards [eventually_gt_atTop 0] with n hn
  positivity

/-- With varying sparse counts the correct little-o scale contains
an additional square root of the marked count. -/
theorem sparse_iff (hf : ∀ᶠ n in atTop, 0 < (f n).card ∧ (f n).card < n)
    (hs : Tendsto (fun n => ((f n).card:ℝ)/n) atTop (𝓝 0))
    (hg : ∀ᶠ n in atTop, 0 < g n) :
    Tendsto (fun n => chance (f n) (walk (search (f n) (g n))
      (lastTime n (f n).card) (start n))) atTop (𝓝 1) ↔
    Tendsto (fun n : ℕ => Real.sqrt n*((n:ℝ)*g n-1)*ρ (f n).card) atTop (𝓝 0) := by
  let c := fun n => lastCoupling n (f n).card
  have hc : Tendsto c atTop (𝓝 0) := by
    have hh := hs.sqrt
    rw [Real.sqrt_zero] at hh
    apply hh.congr'
    filter_upwards [hf] with n h
    rw [← overlap_sq,Real.sqrt_sq (overlap_range h.1 h.2).1.le]
  have hr : ∀ᶠ n in atTop, 0 < c n ∧ c n ≤ 1 :=
    hf.mono (fun _ h => ⟨(overlap_range h.1 h.2).1,(overlap_range h.1 h.2).2.le⟩)
  have hu := scaled_pos hg
  have ht : ∀ᶠ n in atTop, c n * lastTime n (f n).card = Real.pi/2 :=
    hf.mono (fun _ h => last_clock (h.1.trans h.2) h.1)
  have he : (fun n => chance (f n) (walk (search (f n) (g n))
      (lastTime n (f n).card) (start n))) =ᶠ[atTop]
      (fun n : ℕ => binaryProbability (n*g n) (c n) (lastTime n (f n).card)) := by
    filter_upwards [hf,hu,hr] with n h h₁ h₂
    exact (model (h.1.trans h.2) h.1 rfl (g n) (F := f n)).probability h₁ h₂.1 _
  have hd : (fun n : ℕ => scaledError (n*g n) (c n)) =ᶠ[atTop]
      (fun n : ℕ => Real.sqrt n*((n:ℝ)*g n-1)*ρ (f n).card) :=
    hf.mono (fun _ h => mismatch_eq (h.1.trans h.2) h.1 _)
  exact ⟨fun h => (unit_requires hc hr hu (h.congr' he)).congr' hd,
    fun h => (tuned_clock hc (hr.mono (fun _ z => z.1)) hu ht (h.congr' hd.symm)).congr' he.symm⟩

end Complete

end Qatlib.Papers.WongMultimark16.Search.Physical
