/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Discrete.Spectra.GraphSpectral.SpectralCheeger.FiniteSweep
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Relation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cheeger's inequalities for finite reversible Markov chains

A reversible chain is represented by its symmetric stationary edge flow. The probability
weights may vanish. Its spectral gap is presented by the variational characterization using
positive-variance tests, so zero-mass vertices are ignored. The conductance minimum uses cuts
of positive mass at most one half. The results apply to lazy and non-lazy chains alike.
-/

namespace Qatlib.Concepts.GraphSpectral.SpectralCheeger

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V]

/-- Stationary edge flow of a reversible chain, with row sums equal to its probability law. -/
structure ReversibleFlow (V : Type*) [Fintype V] where
  /-- Stationary mass. -/
  mass : V → ℝ
  /-- Joint law of the starting and ending vertices. -/
  weight : V → V → ℝ
  /-- Edge flow is nonnegative. -/
  nonneg : ∀ x y, 0 ≤ weight x y
  /-- Detailed balance makes the edge flow symmetric. -/
  symm : ∀ x y, weight x y = weight y x
  /-- The starting marginal is the stationary law. -/
  row_sum : ∀ x, ∑ y, weight x y = mass x
  /-- The law is normalized. -/
  total : ∑ x, mass x = 1

namespace ReversibleFlow

variable (W : ReversibleFlow V)

/-- A transition kernel with a normalized reversible law induces symmetric stationary flow. -/
def ofKernel (π : V → ℝ) (P : V → V → ℝ) (hπ : ∀ x, 0 ≤ π x)
    (hP : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1)
    (hbal : ∀ x y, π x * P x y = π y * P y x)
    (htotal : ∑ x, π x = 1) : ReversibleFlow V where
  mass := π
  weight x y := π x * P x y
  nonneg x y := mul_nonneg (hπ x) (hP x y)
  symm := hbal
  row_sum x := by simp only [← mul_sum, hrow, mul_one]
  total := htotal

/-- The ending marginal equals the starting marginal. -/
theorem col_sum (y : V) : ∑ x, W.weight x y = W.mass y := by
  simp_rw [fun x => W.symm x y]
  exact W.row_sum y

/-- Stationary masses are nonnegative. -/
theorem mass_nonneg (x : V) : 0 ≤ W.mass x :=
  W.row_sum x ▸ sum_nonneg fun y _ => W.nonneg x y

/-- Flow across a cut, counted once in the direction from the set to its complement. -/
noncomputable def cutFlow (s : Finset V) : ℝ := by
  classical
  exact ∑ x ∈ s, ∑ y ∈ sᶜ, W.weight x y

/-- Dirichlet energy, with one half compensating for ordered pairs. -/
noncomputable def energy (f : V → ℝ) : ℝ := (∑ x, ∑ y, W.weight x y * (f x - f y)^2) / 2

/-- Stationary mean of a vertex function. -/
def mean (f : V → ℝ) : ℝ := ∑ x, W.mass x * f x

/-- Stationary variance of a vertex function. -/
def variance (f : V → ℝ) : ℝ := ∑ x, W.mass x * (f x - W.mean f)^2

/-- The admissible cuts have positive stationary mass at most one half. -/
noncomputable def cuts : Finset (Finset V) := by
  classical
  exact univ.filter fun s => 0 < setMass W.mass s ∧ setMass W.mass s ≤ 1 / 2

/-- Membership in the finite set of admissible cuts. -/
theorem mem_cuts (s : Finset V) :
    s ∈ W.cuts ↔ 0 < setMass W.mass s ∧ setMass W.mass s ≤ 1 / 2 := by
  classical
  simp [cuts]

/-- A chain with at least two positive-mass vertices admits a Cheeger cut. -/
theorem cuts_nonempty {x y : V} (hxy : x ≠ y) (hx : 0 < W.mass x) (hy : 0 < W.mass y) :
    W.cuts.Nonempty := by
  classical
  have hsum : W.mass x + W.mass y ≤ 1 := by
    rw [← W.total, ← sum_pair hxy]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => W.mass_nonneg z)
  by_cases h : W.mass x ≤ 1 / 2
  · exact ⟨{x}, (W.mem_cuts _).mpr (by simpa [setMass] using And.intro hx h)⟩
  · exact ⟨{y}, (W.mem_cuts _).mpr (by
      simpa [setMass] using And.intro hy (show W.mass y ≤ 1 / 2 by linarith))⟩

/-- Minimum ratio of boundary flow to stationary mass over admissible cuts. -/
noncomputable def conductance (h : W.cuts.Nonempty) : ℝ := by
  classical
  exact (W.cuts.image fun s => W.cutFlow s / setMass W.mass s).min' (image_nonempty.mpr h)

/-- The set of Rayleigh quotients over positive-variance functions. -/
def quotients : Set ℝ := {q | ∃ f : V → ℝ, 0 < W.variance f ∧ q = W.energy f / W.variance f}

/-- The variational spectral gap on the support of the stationary law. Its nontrivial domain
is ensured in the Cheeger theorems by the existence of an admissible cut. -/
noncomputable def gap : ℝ := sInf W.quotients

/-- Dirichlet energy is nonnegative. -/
theorem energy_nonneg (f : V → ℝ) : 0 ≤ W.energy f :=
  div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (W.nonneg x y) (sq_nonneg _)) (by norm_num)

/-- The Dirichlet form is the stationary second moment minus the one-step correlation. -/
theorem energy_eq_second_moment_sub (f : V → ℝ) : W.energy f =
    (∑ x, W.mass x * (f x)^2) - ∑ x, ∑ y, W.weight x y * (f x * f y) := by
  have hl : (∑ x, ∑ y, W.weight x y * (f x)^2) = ∑ x, W.mass x * (f x)^2 := by
    simp_rw [← sum_mul, W.row_sum]
  have hr : (∑ x, ∑ y, W.weight x y * (f y)^2) = ∑ x, W.mass x * (f x)^2 := by
    rw [sum_comm]
    simp_rw [← sum_mul, W.col_sum]
  unfold energy
  have hxy (x y : V) : W.weight x y * (f x - f y)^2 = W.weight x y * (f x)^2 +
      W.weight x y * (f y)^2 - 2 * (W.weight x y * (f x * f y)) := by ring
  simp_rw [hxy, sum_sub_distrib, sum_add_distrib, ← mul_sum, hl, hr]
  ring

/-- Boundary flow is nonnegative. -/
theorem cutFlow_nonneg (s : Finset V) : 0 ≤ W.cutFlow s :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => W.nonneg x y

/-- A minimum cut attains conductance. -/
theorem conductance_attained (h : W.cuts.Nonempty) :
    ∃ s ∈ W.cuts, W.conductance h = W.cutFlow s / setMass W.mass s := by
  classical
  let f (s : Finset V) := W.cutFlow s / setMass W.mass s
  obtain ⟨s, hs, he⟩ := mem_image.mp ((W.cuts.image f).min'_mem (image_nonempty.mpr h))
  exact ⟨s, hs, he.symm⟩

/-- Conductance is nonnegative. -/
theorem conductance_nonneg (h : W.cuts.Nonempty) : 0 ≤ W.conductance h := by
  obtain ⟨s, hs, he⟩ := W.conductance_attained h
  rw [he]
  exact div_nonneg (W.cutFlow_nonneg s) ((W.mem_cuts s).mp hs).1.le

/-- A cut of mass at most one half carries at least its mass times the conductance. -/
theorem conductance_mul_mass_le (h : W.cuts.Nonempty) (s : Finset V)
    (hs : setMass W.mass s ≤ 1 / 2) : W.conductance h * setMass W.mass s ≤ W.cutFlow s := by
  classical
  have hm : 0 ≤ setMass W.mass s := sum_nonneg fun x _ => W.mass_nonneg x
  rcases hm.eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    exact W.cutFlow_nonneg s
  · apply (le_div_iff₀ hp).mp
    exact min'_le _ _ (mem_image_of_mem _ ((W.mem_cuts s).mpr ⟨hp, hs⟩))

/-- For zero-one functions, absolute and squared differences both count crossing pairs. -/
private theorem indicator_pair_sum (s : Finset V) (k : ℝ → ℝ)
    (hzero : k 0 = 0) (hone : k 1 = 1) (hneg : k (-1) = 1) :
    ∑ x, ∑ y, W.weight x y * k (indicator s x - indicator s y) = 2 * W.cutFlow s := by
  classical
  rw [← sum_add_sum_compl s]
  have hin (x : V) (hx : x ∈ s) :
      ∑ y, W.weight x y * k (indicator s x - indicator s y) = ∑ y ∈ sᶜ, W.weight x y := by
    have hsame : ∑ y ∈ s, W.weight x y * k (indicator s x - indicator s y) = 0 :=
      sum_eq_zero fun y hy => by simp [indicator, hx, hy, hzero]
    have hcross : (∑ y ∈ sᶜ, W.weight x y * k (indicator s x - indicator s y)) =
        ∑ y ∈ sᶜ, W.weight x y :=
      sum_congr rfl fun y hy => by simp [indicator, hx, mem_compl.mp hy, hone]
    rw [← sum_add_sum_compl s, hsame, hcross, zero_add]
  have hout (x : V) (hx : x ∈ sᶜ) :
      ∑ y, W.weight x y * k (indicator s x - indicator s y) = ∑ y ∈ s, W.weight x y := by
    have hcross : (∑ y ∈ s, W.weight x y * k (indicator s x - indicator s y)) =
        ∑ y ∈ s, W.weight x y :=
      sum_congr rfl fun y hy => by simp [indicator, mem_compl.mp hx, hy, hneg]
    have hsame : ∑ y ∈ sᶜ, W.weight x y * k (indicator s x - indicator s y) = 0 :=
      sum_eq_zero fun y hy => by simp [indicator, mem_compl.mp hx, mem_compl.mp hy, hzero]
    rw [← sum_add_sum_compl s, hcross, hsame, add_zero]
  rw [sum_congr rfl hin, sum_congr rfl hout, sum_comm (s := sᶜ)]
  have hsymm : (∑ x ∈ s, ∑ y ∈ sᶜ, W.weight y x) = W.cutFlow s :=
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => W.symm y x
  rw [hsymm]
  change W.cutFlow s + W.cutFlow s = _
  ring

/-- The indicator of a cut has energy equal to its boundary flow. -/
theorem energy_indicator (s : Finset V) : W.energy (indicator s) = W.cutFlow s := by
  unfold energy
  rw [W.indicator_pair_sum s (fun u => u^2) (by norm_num) (by norm_num) (by norm_num)]
  ring

/-- Centering at the mean minimizes the weighted sum of squared deviations. -/
theorem sum_sq_sub_eq (f : V → ℝ) (m : ℝ) :
    ∑ x, W.mass x * (f x - m)^2 = W.variance f + (W.mean f - m)^2 := by
  have hcenter : ∑ x, W.mass x * (f x - W.mean f) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, W.total, one_mul]
    exact sub_self _
  calc
    _ = ∑ x, (W.mass x * (f x - W.mean f)^2 +
        (W.mass x * (f x - W.mean f)) * (2 * (W.mean f - m)) +
        W.mass x * (W.mean f - m)^2) := sum_congr rfl fun x _ => by ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, hcenter, W.total]
      change W.variance f + 0 * (2 * (W.mean f - m)) + 1 * (W.mean f - m)^2 = _
      rw [zero_mul, add_zero, one_mul]

/-- The indicator of a cut of mass `p` has variance `p * (1 - p)`. -/
theorem variance_indicator (s : Finset V) :
    W.variance (indicator s) = setMass W.mass s * (1 - setMass W.mass s) := by
  classical
  have hm : W.mean (indicator s) = setMass W.mass s := sum_mul_indicator _ _
  have hsq : ∑ x, W.mass x * (indicator s x - 0)^2 = setMass W.mass s := by
    rw [← sum_mul_indicator]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ s <;> simp [indicator, hx]
  have he := W.sum_sq_sub_eq (indicator s) 0
  rw [hsq, hm] at he
  linarith [show setMass W.mass s * (1 - setMass W.mass s) =
    setMass W.mass s - (setMass W.mass s - 0)^2 by ring]

/-- The variational gap is at most twice the conductance, using a minimum cut indicator. -/
theorem cheeger_upper (h : W.cuts.Nonempty) : W.gap ≤ 2 * W.conductance h := by
  obtain ⟨s, hs, he⟩ := W.conductance_attained h
  obtain ⟨hp, hhalf⟩ := (W.mem_cuts s).mp hs
  have hv : 0 < W.variance (indicator s) := by
    rw [W.variance_indicator]
    exact mul_pos hp (by linarith)
  calc
    W.gap ≤ W.energy (indicator s) / W.variance (indicator s) :=
      csInf_le ⟨0, fun _ ⟨f, hf, hq⟩ => hq ▸ div_nonneg (W.energy_nonneg f) hf.le⟩
        ⟨indicator s, hv, rfl⟩
    _ ≤ 2 * W.conductance h := by
      apply (div_le_iff₀ hv).mpr
      rw [W.energy_indicator, W.variance_indicator, he]
      have hcancel : (W.cutFlow s / setMass W.mass s) * setMass W.mass s = W.cutFlow s :=
        div_mul_cancel₀ _ hp.ne'
      rw [mul_assoc, ← mul_assoc (W.cutFlow s / setMass W.mass s), hcancel]
      nlinarith [mul_nonneg (W.cutFlow_nonneg s) (sub_nonneg.mpr hhalf)]

/-- A sum of squares supported on a half-mass set obeys the Cheeger energy bound. -/
private theorem cheeger_small_support (h : W.cuts.Nonempty) (f : V → ℝ)
    (hf : ∀ x, 0 ≤ f x)
    (hs : setMass W.mass (univ.filter fun x => 0 < f x) ≤ 1 / 2) :
    W.conductance h ^ 2 / 2 * (∑ x, W.mass x * (f x)^2) ≤ W.energy f := by
  classical
  let n := ∑ x, W.mass x * (f x)^2
  have hn : 0 ≤ n := sum_nonneg fun x _ => mul_nonneg (W.mass_nonneg x) (sq_nonneg _)
  rcases hn.eq_or_lt with hn | hn
  · change W.conductance h ^ 2 / 2 * n ≤ _
    rw [← hn, mul_zero]
    exact W.energy_nonneg f
  have hsweep : 2 * W.conductance h * n ≤ variation W.weight (fun x => (f x)^2) := by
    apply finite_sweep _ _ _ _ (fun x => sq_nonneg (f x))
    intro s hsub
    have hmass : setMass W.mass s ≤ 1 / 2 := le_trans
      (sum_le_sum_of_subset_of_nonneg (fun x hx => mem_filter.mpr ⟨mem_univ _, by
        have hp := hsub x hx
        by_contra hnot
        have hz := le_antisymm (le_of_not_gt hnot) (hf x)
        simp [hz] at hp⟩) (fun x _ _ => W.mass_nonneg x)) hs
    have hcut := W.conductance_mul_mass_le h s hmass
    unfold variation
    rw [W.indicator_pair_sum s abs (by norm_num) (by norm_num) (by norm_num), mul_assoc]
    linarith
  have hcs : variation W.weight (fun x => (f x)^2) ^ 2 ≤
      (2 * W.energy f) * (4 * n) := by
    let s := (univ : Finset V) ×ˢ (univ : Finset V)
    have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (r := fun p : V × V => W.weight p.1 p.2 * |(f p.1)^2 - (f p.2)^2|)
      (f := fun p => W.weight p.1 p.2 * (f p.1 - f p.2)^2)
      (g := fun p => W.weight p.1 p.2 * (f p.1 + f p.2)^2)
      (fun p _ => mul_nonneg (W.nonneg _ _) (sq_nonneg _))
      (fun p _ => mul_nonneg (W.nonneg _ _) (sq_nonneg _))
      (fun p _ => by rw [mul_pow, sq_abs]; apply le_of_eq; ring)
    simp only [s, sum_product] at hc
    have hadd : ∑ x, ∑ y, W.weight x y * (f x + f y)^2 ≤ 4 * n := calc
      _ ≤ ∑ x, ∑ y, W.weight x y * (2 * (f x)^2 + 2 * (f y)^2) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg (f x - f y)]) (W.nonneg x y)
      _ = 4 * n := by
        simp_rw [mul_add, sum_add_distrib]
        rw [sum_comm (f := fun x y => W.weight x y * (2 * (f y)^2))]
        simp_rw [← sum_mul, W.row_sum, W.col_sum]
        dsimp [n]
        rw [← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun x _ => by ring
    have he : ∑ x, ∑ y, W.weight x y * (f x - f y)^2 = 2 * W.energy f := by
      unfold energy
      ring
    rw [he] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left hadd (by linarith [W.energy_nonneg f]))
  have hv : 0 ≤ variation W.weight (fun x => (f x)^2) :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (W.nonneg x y) (abs_nonneg _)
  have hl : 0 ≤ 2 * W.conductance h * n :=
    mul_nonneg (mul_nonneg (by norm_num) (W.conductance_nonneg h)) hn.le
  have hsq := ((sq_le_sq₀ hl hv).mpr hsweep).trans hcs
  change W.conductance h ^ 2 / 2 * n ≤ _
  apply le_of_mul_le_mul_right _ hn
  nlinarith only [hsq]

/-- Every vertex function satisfies the uniform Poincaré bound given by squared conductance.
The proof splits it at a stationary median and sweeps its two nonnegative parts. -/
theorem cheeger_poincare (h : W.cuts.Nonempty) (f : V → ℝ) :
    W.conductance h ^ 2 / 2 * W.variance f ≤ W.energy f := by
  classical
  obtain ⟨m, hlo, hhi⟩ := exists_weighted_median W.mass f W.total
  let p (x : V) := max (f x - m) 0
  let q (x : V) := max (m - f x) 0
  have hp := W.cheeger_small_support h p (fun _ => le_max_right _ _) (by
    simpa [p, lt_max_iff, sub_pos] using hhi)
  have hq := W.cheeger_small_support h q (fun _ => le_max_right _ _) (by
    simpa [q, lt_max_iff, sub_pos] using hlo)
  have hsplit (x : V) : (f x - m)^2 = (p x)^2 + (q x)^2 := by
    rcases le_total (f x) m with hx | hx
    · simp [p, q, max_eq_right (sub_nonpos.mpr hx), max_eq_left (sub_nonneg.mpr hx)]
      ring
    · simp [p, q, max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx)]
  have hnorm : W.variance f ≤ (∑ x, W.mass x * (p x)^2) + ∑ x, W.mass x * (q x)^2 := by
    have hs := W.sum_sq_sub_eq f m
    simp_rw [hsplit, mul_add, sum_add_distrib] at hs
    linarith [sq_nonneg (W.mean f - m)]
  have hpair (x y : V) : (p x - p y)^2 + (q x - q y)^2 ≤ (f x - f y)^2 := by
    rcases le_total (f x) m with hx | hx <;> rcases le_total (f y) m with hy | hy
    · simp [p, q, max_eq_right (sub_nonpos.mpr hx), max_eq_right (sub_nonpos.mpr hy),
        max_eq_left (sub_nonneg.mpr hx), max_eq_left (sub_nonneg.mpr hy)]
      ring_nf
      exact le_rfl
    · simp [p, q, max_eq_right (sub_nonpos.mpr hx), max_eq_left (sub_nonneg.mpr hy),
        max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hy)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
    · simp [p, q, max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hy),
        max_eq_right (sub_nonpos.mpr hx), max_eq_left (sub_nonneg.mpr hy)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
    · simp [p, q, max_eq_left (sub_nonneg.mpr hx), max_eq_left (sub_nonneg.mpr hy),
        max_eq_right (sub_nonpos.mpr hx), max_eq_right (sub_nonpos.mpr hy), sub_sub_sub_cancel_right]
  have he : W.energy p + W.energy q ≤ W.energy f := by
    unfold energy
    rw [← add_div, ← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sum_le_sum fun x _ => ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun y _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hpair x y) (W.nonneg x y)
  calc
    _ ≤ W.conductance h ^ 2 / 2 *
        ((∑ x, W.mass x * (p x)^2) + ∑ x, W.mass x * (q x)^2) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ W.energy p + W.energy q := by rw [mul_add]; exact add_le_add hp hq
    _ ≤ _ := he

/-- The conductance squared divided by two is a lower bound for the variational gap. -/
theorem cheeger_lower (h : W.cuts.Nonempty) : W.conductance h ^ 2 / 2 ≤ W.gap := by
  obtain ⟨s, hs, _⟩ := W.conductance_attained h
  obtain ⟨hp, hhalf⟩ := (W.mem_cuts s).mp hs
  have hv : 0 < W.variance (indicator s) := by
    rw [W.variance_indicator]
    exact mul_pos hp (by linarith)
  have hq : W.quotients.Nonempty :=
    ⟨W.energy (indicator s) / W.variance (indicator s), indicator s, hv, rfl⟩
  change _ ≤ sInf W.quotients
  refine le_csInf hq ?_
  rintro _ ⟨f, hf, rfl⟩
  exact (le_div_iff₀ hf).mpr (W.cheeger_poincare h f)

/-- A positive gap is equivalent to strictly positive flow across every admissible cut. -/
theorem gap_pos_iff (h : W.cuts.Nonempty) :
    0 < W.gap ↔ ∀ s ∈ W.cuts, 0 < W.cutFlow s := by
  classical
  constructor
  · intro hg s hs
    have hp := ((W.mem_cuts s).mp hs).1
    have hc := W.conductance_mul_mass_le h s ((W.mem_cuts s).mp hs).2
    have hg' := W.cheeger_upper h
    exact (mul_pos (by linarith) hp).trans_le hc
  · intro hc
    obtain ⟨s, hs, he⟩ := W.conductance_attained h
    have hpos : 0 < W.conductance h := he ▸
      div_pos (hc s hs) ((W.mem_cuts s).mp hs).1
    exact (div_pos (pow_pos hpos 2) (by norm_num)).trans_le (W.cheeger_lower h)

/-- A positive-mass cut vertex exists on each side of an admissible cut. -/
private theorem exists_pos_of_mass_pos (s : Finset V) (hs : 0 < setMass W.mass s) :
    ∃ x ∈ s, 0 < W.mass x := by
  by_contra h
  exact (not_le_of_gt hs) (sum_nonpos fun x hx => le_of_not_gt fun hpos => h ⟨x, hx, hpos⟩)

/-- Every positive-flow endpoint has positive stationary mass. -/
theorem mass_pos_of_weight_pos {x y : V} (h : 0 < W.weight x y) : 0 < W.mass x := by
  rw [← W.row_sum]
  exact h.trans_le (single_le_sum (fun z _ => W.nonneg x z) (mem_univ y))

/-- The variational gap is positive exactly when all positive-mass vertices are joined by
paths of positive flow. Zero-mass vertices play no role in this connectivity criterion. -/
theorem gap_pos_iff_reachable (h : W.cuts.Nonempty) : 0 < W.gap ↔
    ∀ x y, 0 < W.mass x → 0 < W.mass y →
      Relation.ReflTransGen (fun u v => 0 < W.weight u v) x y := by
  classical
  rw [W.gap_pos_iff h]
  constructor
  · intro hcut x y hx hy
    by_contra hxy
    let s : Finset V := univ.filter fun v =>
      Relation.ReflTransGen (fun u v => 0 < W.weight u v) x v
    have hx' : x ∈ s := mem_filter.mpr ⟨mem_univ _, .refl⟩
    have hy' : y ∈ sᶜ := mem_compl.mpr fun hmem => hxy (mem_filter.mp hmem).2
    have hzero (u : V) (hu : u ∈ s) (v : V) (hv : v ∈ sᶜ) : W.weight u v = 0 := by
      apply le_antisymm _ (W.nonneg u v)
      exact le_of_not_gt fun huv => mem_compl.mp hv
        (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.tail huv⟩)
    have hleft : W.cutFlow s = 0 := sum_eq_zero fun u hu => sum_eq_zero fun v hv =>
      hzero u hu v hv
    have hright : W.cutFlow sᶜ = 0 := sum_eq_zero fun u hu => sum_eq_zero fun v hv => by
      rw [W.symm u v]
      exact hzero v (by simpa using hv) u hu
    have hsplit := sum_add_sum_compl s W.mass
    rw [W.total] at hsplit
    change setMass W.mass s + setMass W.mass sᶜ = 1 at hsplit
    by_cases hs : setMass W.mass s ≤ 1 / 2
    · have hp : 0 < setMass W.mass s := hx.trans_le
        (single_le_sum (fun v _ => W.mass_nonneg v) hx')
      exact (ne_of_gt (hcut s ((W.mem_cuts s).mpr ⟨hp, hs⟩))) hleft
    · have hp : 0 < setMass W.mass sᶜ := hy.trans_le
        (single_le_sum (fun v _ => W.mass_nonneg v) hy')
      exact (ne_of_gt (hcut sᶜ ((W.mem_cuts _).mpr ⟨hp, by linarith⟩))) hright
  · intro hconn s hs
    obtain ⟨hp, hhalf⟩ := (W.mem_cuts s).mp hs
    have hsplit := sum_add_sum_compl s W.mass
    rw [W.total] at hsplit
    change setMass W.mass s + setMass W.mass sᶜ = 1 at hsplit
    obtain ⟨x, hx, hxp⟩ := W.exists_pos_of_mass_pos s hp
    obtain ⟨y, hy, hyp⟩ := W.exists_pos_of_mass_pos sᶜ (by linarith)
    by_contra hflow
    have hzero := le_antisymm (le_of_not_gt hflow) (W.cutFlow_nonneg s)
    have hclosed (u v : V) (hu : u ∈ s) (hw : 0 < W.weight u v) : v ∈ s := by
      by_contra hv
      have hle : W.weight u v ≤ W.cutFlow s :=
        (single_le_sum (fun z _ => W.nonneg u z) (mem_compl.mpr hv)).trans
          (single_le_sum (fun z _ => sum_nonneg fun t _ => W.nonneg z t) hu)
      linarith
    have closed_path {v : V} (path : Relation.ReflTransGen (fun u v => 0 < W.weight u v) x v) :
        v ∈ s := by
      induction path with
      | refl => exact hx
      | tail _ huv ih => exact hclosed _ _ ih huv
    exact mem_compl.mp hy (closed_path (hconn x y hxp hyp))

end ReversibleFlow
end Qatlib.Concepts.GraphSpectral.SpectralCheeger
