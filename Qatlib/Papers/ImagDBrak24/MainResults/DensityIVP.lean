/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.PureFlow
public import Qatlib.Papers.ImagDBrak24.MainResults.SourceModel
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

@[expose] public section

/-!
# Uniqueness of the density trajectory in Proposition 4

For Equations (32)–(38) of arXiv:2412.04554v2 the double-bracket
vector field is polynomial. On each compact time interval the union
of two solution images is compact, providing a common Lipschitz
constant. This identifies the density matrix at every time without
requiring uniqueness of a unitary that prepares its state.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.DensityIVP

open Matrix Set
open scoped Matrix.Norms.Frobenius
open Qatlib.Papers.DoubleBracket22.MainResults.Model (Mat)
open Qatlib.Concepts.ImaginaryFlow.Normalize (State)
open Qatlib.Papers.RiemannQITE25.MainResults.PureState
open Qatlib.Papers.RiemannQITE25.MainResults.PureFlow

variable {d : ℕ} {H : Mat d}

/-- The autonomous double-bracket vector field of Equation (33). -/
def field (H A : Mat d) : Mat d := commutator (commutator A H) A

/-- Multiplication and subtraction make this field continuously differentiable. -/
theorem smooth_field (H : Mat d) : ContDiff ℝ 1 (field H) := by
  unfold field commutator
  fun_prop

/-- Two solutions with the same initial matrix agree throughout any
forward interval. No global Lipschitz assumption on the field is needed. -/
theorem unique_interval {a b : ℝ} {f g : ℝ → Mat d}
    (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ t ∈ Ico a b, HasDerivWithinAt f (field H (f t)) (Ici t) t)
    (hg : ContinuousOn g (Icc a b))
    (hg' : ∀ t ∈ Ico a b, HasDerivWithinAt g (field H (g t)) (Ici t) t)
    (h : f a = g a) : EqOn f g (Icc a b) := by
  let S := f '' Icc a b ∪ g '' Icc a b
  have hc : IsCompact S := (isCompact_Icc.image_of_continuousOn hf).union
    (isCompact_Icc.image_of_continuousOn hg)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    (smooth_field H).locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (K := K) (s := fun _ => S)
    (v := fun _ => field H) (fun _ _ => hK) hf hf'
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    hg hg' (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) h

/-- An arbitrary solution of the source density equation with a normalized
pure initial state must equal the density of the normalized exponential. -/
theorem unique_density (hH : H.IsHermitian) {v : State d} (hv : ‖v‖ = 1)
    {f : ℝ → Mat d} (h0 : f 0 = density v)
    (hf : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (field H (f t)) t) (t : ℝ) (ht : 0 ≤ t) :
    f t = density (trajectory H v t) := by
  have hn : v ≠ 0 := by intro h; simp [h] at hv
  let g := fun u => density (trajectory H v u)
  have hg (u : ℝ) : HasDerivAt g (field H (g u)) u := (ite_density_flow hH hn u).2.2
  have he : f 0 = g 0 := by rw [h0]; simp only [g, ite_zero H hv]
  exact unique_interval (a := 0) (b := t) (H := H)
    (fun u hu => (hf u hu.1).continuousAt.continuousWithinAt)
    (fun u hu => (hf u hu.1).hasDerivWithinAt)
    (fun u _ => (hg u).continuousAt.continuousWithinAt)
    (fun u _ => (hg u).hasDerivWithinAt) he ⟨ht, le_rfl⟩

/-- The normalized exponential solves the initial value problem and
determines the unique forward density, even at a stationary state. -/
theorem proposition4_actual (hH : H.IsHermitian) {v : State d} (hv : ‖v‖ = 1) :
    let g := fun t => density (trajectory H v t)
    g 0 = density v ∧ (∀ t : ℝ, HasDerivAt g (field H (g t)) t) ∧
      ∀ f : ℝ → Mat d, f 0 = density v →
        (∀ t : ℝ, 0 ≤ t → HasDerivAt f (field H (f t)) t) → EqOn f g (Ici 0) := by
  have hn : v ≠ 0 := by intro h; simp [h] at hv
  exact ⟨by simp [ite_zero H hv], fun t => (ite_density_flow hH hn t).2.2,
    fun _ h0 hf t ht => unique_density hH hv h0 hf t ht⟩

/-- With solutions defined for all real times, the initial value at zero
also determines the trajectory for negative times. -/
theorem unique_global {f g : ℝ → Mat d}
    (hf : ∀ t : ℝ, HasDerivAt f (field H (f t)) t)
    (hg : ∀ t : ℝ, HasDerivAt g (field H (g t)) t) (h : f 0 = g 0) : f = g := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun u => (hf u).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun u => (hg u).continuousAt
  funext t
  let R := |t| + 1
  let S := f '' Icc (-R) R ∪ g '' Icc (-R) R
  have hc : IsCompact S := (isCompact_Icc.image cf).union (isCompact_Icc.image cg)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    (smooth_field H).locallyLipschitz.locallyLipschitzOn
  have hr : 0 < R := by unfold R; positivity
  have h0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr hr, hr⟩
  have ht : t ∈ Icc (-R) R := abs_le.mp (by unfold R; linarith)
  exact ODE_solution_unique_of_mem_Icc (K := K) (s := fun _ => S)
    (v := fun _ => field H) (fun _ _ => hK) h0 cf.continuousOn (fun u _ => hf u)
    (fun u hu => Or.inl ⟨u, Ioo_subset_Icc_self hu, rfl⟩)
    cg.continuousOn (fun u _ => hg u) (fun u hu => Or.inr ⟨u, Ioo_subset_Icc_self hu, rfl⟩)
    h ht

/-- Existence and uniqueness of the full real-time solution for normalized
pure initial data. The solution is the density in `proposition4_actual`. -/
theorem density_exists_unique (hH : H.IsHermitian) {v : State d} (hv : ‖v‖ = 1) :
    ∃! f : ℝ → Mat d, f 0 = density v ∧ ∀ t : ℝ, HasDerivAt f (field H (f t)) t := by
  obtain ⟨h0,hf,_⟩ := proposition4_actual hH hv
  exact ⟨_, ⟨h0,hf⟩, fun _ hg => unique_global hg.2 hf (hg.1.trans h0.symm)⟩

end Qatlib.Papers.ImagDBrak24.MainResults.DensityIVP
