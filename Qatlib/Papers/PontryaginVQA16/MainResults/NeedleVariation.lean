/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.PontryaginVQA16.MainResults.BangBangOptimal
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Needle variations and switching for linear controlled evolutions

For [Yang et al., Section III.A](https://arxiv.org/abs/1607.06473v3), the
terminal derivative pulls back through the remaining evolution to give the
costate. Replacing a short constant-control pulse changes the endpoint to
first order by the transported difference of the two infinitesimal generators.
A one-sided local minimum of the terminal cost along every such replacement
therefore implies Eq. (5) at that time. This model uses a pulse and its
reverse-time counterpart, both differentiable at duration zero.

The time-domain statement uses continuity of a switching coefficient: on a
closed interval where it avoids zero, the minimizing control is constant.
Constructing optimal trajectories and analyzing the spacing of the zeros
for the SK model requires additional dynamics.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.PontryaginVQA16.MainResults.NeedleVariation

open ContinuousLinearMap
open Qatlib.Papers.PontryaginVQA16.MainResults.BangBangOptimal
open Set
open scoped BigOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pull the terminal cost differential back through the remaining linear evolution. -/
def costate (terminalGradient : X →L[ℝ] ℝ) (future : X →L[ℝ] X) : X →L[ℝ] ℝ :=
  terminalGradient.comp future

/-- The pullback satisfies the adjoint differential equation whenever the propagator
has derivative minus its composition with the current generator. -/
theorem costate_has_deriv_at (terminalGradient : X →L[ℝ] ℝ)
    (future : ℝ → X →L[ℝ] X) (generator : X →L[ℝ] X) (t : ℝ)
    (hf : HasDerivAt future (-((future t).comp generator)) t) :
    HasDerivAt (fun r => costate terminalGradient (future r))
      (-((costate terminalGradient (future t)).comp generator)) t := by
  have h := ((compL ℝ X X ℝ terminalGradient).hasFDerivAt).comp_hasDerivAt t hf
  have hderivative :
      compL ℝ X X ℝ terminalGradient (-((future t).comp generator)) =
        -((costate terminalGradient (future t)).comp generator) := by
    ext x
    simp [costate, compL_apply]
  rw [hderivative] at h
  exact h

/-- At the terminal time the remaining evolution is the identity, so the
costate is the terminal differential. -/
theorem costate_at_terminal (terminalGradient : X →L[ℝ] ℝ)
    (future : ℝ → X →L[ℝ] X) (T : ℝ) (hf : future T = ContinuousLinearMap.id ℝ X) :
    costate terminalGradient (future T) = terminalGradient := by
  rw [hf]
  ext x
  rfl

/-- A continuous state and remaining propagator give a continuous switching
coefficient for each fixed generator. -/
theorem switching_coefficient_continuous_on (terminalGradient : X →L[ℝ] ℝ)
    (future : ℝ → X →L[ℝ] X) (generator : X →L[ℝ] X) (state : ℝ → X) (s : Set ℝ)
    (hf : ContinuousOn future s) (hx : ContinuousOn state s) :
    ContinuousOn (fun t => costate terminalGradient (future t) (generator (state t))) s := by
  exact terminalGradient.continuous.comp_continuousOn
    (hf.clm_apply (generator.continuous.comp_continuousOn hx))

/-- Replace the incumbent pulse of duration `h` by the alternative pulse in the
endpoint computation. The reverse incumbent pulse cancels the portion of the
original evolution already included in `future`. -/
def needleEndpoint (future : X →L[ℝ] X) (incumbent alternative : ℝ → X →L[ℝ] X)
    (x : X) (h : ℝ) : X :=
  future (incumbent (-h) (alternative h x))

/-- When the remaining propagator factors through the incumbent pulse,
the inverse pulse in the needle formula gives exactly the trajectory that
uses the alternative pulse and then the same suffix. -/
theorem needle_endpoint_eq_replaced (future suffix : X →L[ℝ] X)
    (incumbent alternative : ℝ → X →L[ℝ] X) (x : X) (h : ℝ)
    (hsplit : future = suffix.comp (incumbent h))
    (hinverse : ∀ y, incumbent h (incumbent (-h) y) = y) :
    needleEndpoint future incumbent alternative x h = suffix (alternative h x) := by
  rw [needleEndpoint, hsplit, ContinuousLinearMap.comp_apply, hinverse]

/-- Differentiating the two pulses at zero yields the transported difference
of their infinitesimal generators. -/
theorem needle_endpoint_has_deriv_at (future : X →L[ℝ] X)
    (incumbent alternative : ℝ → X →L[ℝ] X) (B B' : X →L[ℝ] X) (x : X)
    (hi : incumbent 0 = ContinuousLinearMap.id ℝ X)
    (ha : alternative 0 = ContinuousLinearMap.id ℝ X)
    (hi' : HasDerivAt incumbent B 0) (ha' : HasDerivAt alternative B' 0) :
    HasDerivAt (needleEndpoint future incumbent alternative x)
      (future (B' x - B x)) 0 := by
  have hneg : HasDerivAt (fun h : ℝ => -h) (-1) 0 := (hasDerivAt_id 0).neg
  have hi'₀ : HasDerivAt incumbent B (-(0 : ℝ)) := by simpa using hi'
  have hback : HasDerivAt (fun h : ℝ => incumbent (-h)) (-B) 0 := by
    simpa [Function.comp_def] using (hi'₀.scomp 0 hneg)
  have hforward := ha'.clm_apply (hasDerivAt_const (x := (0 : ℝ)) x)
  have hdiff := hback.clm_apply hforward
  have hend := future.hasFDerivAt.comp_hasDerivAt 0 hdiff
  change HasDerivAt (fun h : ℝ => future (incumbent (-h) (alternative h x)))
    (future (B' x - B x)) 0
  simpa [Function.comp_def, hi, ha, sub_eq_add_neg, add_comm] using hend

/-- The control-linear infinitesimal generator as a continuous linear map. -/
def pulseGenerator {ι : Type*} [Fintype ι]
    (B₀ : X →L[ℝ] X) (B : ι → X →L[ℝ] X) (v : ι → ℝ) : X →L[ℝ] X :=
  B₀ + ∑ i, v i • B i

/-- Evaluating the pulse generator gives the vector field in the source
Hamiltonian. -/
theorem pulse_generator_apply {ι : Type*} [Fintype ι]
    (B₀ : X →L[ℝ] X) (B : ι → X →L[ℝ] X) (v : ι → ℝ) (x : X) :
    pulseGenerator B₀ B v x =
      linearControlField B₀.toLinearMap (fun i => (B i).toLinearMap) v x := by
  simp [pulseGenerator, linearControlField]

/-- If the incumbent minimizes the terminal cost under sufficiently short
nonnegative needle replacements, the pullback costate makes its control minimize
the pointwise Hamiltonian over the control box. -/
theorem hamiltonian_min_of_needle_optimal {ι : Type*} [Fintype ι]
    (B₀ : X →L[ℝ] X) (B : ι → X →L[ℝ] X) (lo hi u : ι → ℝ)
    (future : X →L[ℝ] X) (arc : (ι → ℝ) → ℝ → X →L[ℝ] X) (x : X)
    (terminalCost : X → ℝ) (terminalGradient : X →L[ℝ] ℝ)
    (hu : u ∈ controlBox lo hi)
    (hzero : ∀ v ∈ controlBox lo hi, arc v 0 = ContinuousLinearMap.id ℝ X)
    (harc : ∀ v ∈ controlBox lo hi, HasDerivAt (arc v) (pulseGenerator B₀ B v) 0)
    (hgrad : HasFDerivAt terminalCost terminalGradient (future x))
    (hmin : ∀ v ∈ controlBox lo hi,
      IsLocalMinOn (fun h => terminalCost (needleEndpoint future (arc u) (arc v) x h))
        (Ici 0) 0) :
    ∀ v ∈ controlBox lo hi,
      optimalControlHamiltonian B₀.toLinearMap (fun i => (B i).toLinearMap)
        (costate terminalGradient future).toLinearMap u x ≤
      optimalControlHamiltonian B₀.toLinearMap (fun i => (B i).toLinearMap)
        (costate terminalGradient future).toLinearMap v x := by
  intro v hv
  have hend := needle_endpoint_has_deriv_at future (arc u) (arc v)
    (pulseGenerator B₀ B u) (pulseGenerator B₀ B v) x
    (hzero u hu) (hzero v hv) (harc u hu) (harc v hv)
  have hvalue : needleEndpoint future (arc u) (arc v) x 0 = future x := by
    simp [needleEndpoint, hzero u hu, hzero v hv]
  have hcost := hgrad.comp_hasDerivAt_of_eq 0 hend hvalue.symm
  have hdir : (1 : ℝ) ∈ posTangentConeAt (Ici 0) (0 : ℝ) := by
    simpa only [sub_zero] using
      (sub_mem_posTangentConeAt_of_segment_subset
        ((convex_Ici (0 : ℝ)).segment_subset
          (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show (1 : ℝ) ∈ Ici 0 by simp)))
  have hnonneg := (hmin v hv).hasFDerivWithinAt_nonneg
    hcost.hasDerivWithinAt.hasFDerivWithinAt hdir
  simpa [optimalControlHamiltonian, costate, map_sub, pulse_generator_apply,
    sub_nonneg] using hnonneg

/-- On a closed interval where a continuous switching coefficient is
nonzero, both endpoints of the interval have the same sign. -/
theorem switching_sign_eq_on_interval (a : ℝ → ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (ha : ContinuousOn a (Icc t₀ t₁)) (hne : ∀ t ∈ Icc t₀ t₁, a t ≠ 0) :
    (0 < a t₀ ↔ 0 < a t₁) := by
  constructor
  · intro hp
    by_contra! hn
    obtain ⟨t, ht', hzero⟩ := intermediate_value_Icc' ht ha (show (0 : ℝ) ∈
      Icc (a t₁) (a t₀) from ⟨hn, hp.le⟩)
    exact hne t ht' hzero
  · intro hp
    by_contra! hn
    obtain ⟨t, ht', hzero⟩ := intermediate_value_Icc ht ha (show (0 : ℝ) ∈
      Icc (a t₀) (a t₁) from ⟨hn, hp.le⟩)
    exact hne t ht' hzero

/-- A nonzero switching coefficient pins a box minimizer to the endpoint
selected by its sign. -/
theorem minimizer_pinned_by_sign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lo hi a u : ι → ℝ) (c : ℝ) (i : ι) (hn : a i ≠ 0)
    (hu : u ∈ controlBox lo hi)
    (hm : ∀ v ∈ controlBox lo hi, affineCost a c u ≤ affineCost a c v) :
    u i = if 0 < a i then lo i else hi i := by
  classical
  let edge := if 0 < a i then lo i else hi i
  have hinter : edge ∈ Icc (lo i) (hi i) := by
    have hb := le_trans (hu i).1 (hu i).2
    unfold edge
    split_ifs
    · exact ⟨le_rfl, hb⟩
    · exact ⟨hb, le_rfl⟩
  have hv : Function.update u i edge ∈ controlBox lo hi := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa using hinter
    · simpa [Function.update_of_ne hji] using hu j
  have hnonneg := sub_nonneg.mpr (hm _ hv)
  rw [affineCost_update_sub] at hnonneg
  change u i = edge
  by_cases hp : 0 < a i
  · have hle : 0 ≤ edge - u i := nonneg_of_mul_nonneg_right hnonneg hp
    have hedge : edge = lo i := by simp [edge, hp]
    rw [hedge] at hle ⊢
    exact le_antisymm (sub_nonneg.mp hle) (hu i).1
  · have hneg : a i < 0 := lt_of_le_of_ne (le_of_not_gt hp) hn
    have hle : edge - u i ≤ 0 := nonpos_of_mul_nonneg_right hnonneg hneg
    have hedge : edge = hi i := by simp [edge, hp]
    rw [hedge] at hle ⊢
    exact le_antisymm (hu i).2 (sub_nonpos.mp hle)

/-- Along an interval with a nonvanishing continuous coefficient, any
pointwise box minimizer uses the same control value at both ends. -/
theorem minimizing_control_constant_on_arc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lo hi : ι → ℝ) (a u : ℝ → ι → ℝ) (c : ℝ → ℝ) (i : ι) {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hcont : ContinuousOn (fun t => a t i) (Icc t₀ t₁))
    (hne : ∀ t ∈ Icc t₀ t₁, a t i ≠ 0)
    (hu : ∀ t ∈ Icc t₀ t₁, u t ∈ controlBox lo hi)
    (hm : ∀ t ∈ Icc t₀ t₁, ∀ v ∈ controlBox lo hi,
      affineCost (a t) (c t) (u t) ≤ affineCost (a t) (c t) v) :
    u t₀ i = u t₁ i := by
  classical
  have h₀ := left_mem_Icc.mpr ht
  have h₁ := right_mem_Icc.mpr ht
  have hsign := switching_sign_eq_on_interval (fun t => a t i) ht hcont hne
  rw [minimizer_pinned_by_sign lo hi (a t₀) (u t₀) (c t₀) i (hne _ h₀) (hu _ h₀) (hm _ h₀),
    minimizer_pinned_by_sign lo hi (a t₁) (u t₁) (c t₁) i (hne _ h₁) (hu _ h₁) (hm _ h₁)]
  simp only [hsign]

end Qatlib.Papers.PontryaginVQA16.MainResults.NeedleVariation
