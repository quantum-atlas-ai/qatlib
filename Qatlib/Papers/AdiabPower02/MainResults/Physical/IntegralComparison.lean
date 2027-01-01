/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.UnitaryPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lemma 1 for induced unitary paths with almost-everywhere equations

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I] {T t a b δ : ℝ}
variable {H G U V : ℝ → Matrix I I ℂ}


namespace Comparison

open Qatlib.Foundations.OperatorErrors.OperatorError

/-- A unitary change of frame is an exact isometry in operator norm. -/
theorem invariant {A : Matrix I I ℂ} (ha : A ∈ Matrix.unitaryGroup I ℂ)
    (B : Matrix I I ℂ) : ‖star A * B‖ = ‖B‖ :=
  CStarRing.norm_coe_unitary_mul ⟨star A,Unitary.star_mem ha⟩ B

/-- Both endpoint factors preserve the norm of the Hamiltonian difference. -/
theorem sandwich {A B : Matrix I I ℂ} (ha : A ∈ Matrix.unitaryGroup I ℂ)
    (hb : B ∈ Matrix.unitaryGroup I ℂ) (X : Matrix I I ℂ) :
    ‖Complex.I • (star A * X * B)‖ = ‖X‖ := by
  rw [norm_smul,Complex.norm_I,one_mul]
  exact (CStarRing.norm_mul_coe_unitary (star A * X) ⟨B,hb⟩).trans (invariant ha X)

/-- Relative displacement in the rotating frame. -/
theorem displacement {A : Matrix I I ℂ} (ha : A ∈ Matrix.unitaryGroup I ℂ)
    (B : Matrix I I ℂ) : ‖A - B‖ = ‖star A * B - 1‖ := by
  rw [norm_sub_rev,← invariant ha,mul_sub,Matrix.mem_unitaryGroup_iff'.mp ha]

/-- The mixed path has the same instantaneous speed as the generator difference. -/
theorem speed (hu : Solves H U T) (hv : Solves G V T)
    {c : ℝ → ℝ} (hd : ∀ᵐ t : ℝ, t ∈ Ioc 0 T → ‖H t - G t‖ ≤ c t) :
    ∀ᵐ t : ℝ, t ∈ Ioc 0 T →
      ∃ v, HasDerivAt (fun t => star (U t) * V t) v t ∧ ‖v‖ ≤ c t := by
  filter_upwards [differentiate hu hv,hd] with t he hb
  intro hs
  have hi := Ioc_subset_Icc_self hs
  exact ⟨_,he hi,(sandwich (unitary hu hi) (unitary hv hi) _).trans_le (hb hs)⟩

/-- Sharp integral comparison. No assumption outside the experiment is used,
and the two generators need not have the same discontinuities. -/
theorem integral (ht : 0 ≤ T) (hu : Solves H U T) (hv : Solves G V T)
    {c : ℝ → ℝ} (hc : IntervalIntegrable c volume 0 T)
    (hd : ∀ᵐ t : ℝ, t ∈ Ioc 0 T → ‖H t - G t‖ ≤ c t) :
    ‖U T - V T‖ ≤ ∫ t in (0:ℝ)..T, c t := by
  have he : star (U 0) * V 0 = 1 := by rw [hu.initial,hv.initial,star_one,one_mul]
  calc
    _ = ‖star (U T) * V T - 1‖ := displacement (unitary hu (right_mem_Icc.mpr ht)) _
    _ = ‖star (U T) * V T - star (U 0) * V 0‖ := by rw [he]
    _ ≤ _ := variation (E := Matrix I I ℂ) (f := fun t => star (U t) * V t) (c := c)
      ht (mixed hu hv) hc (speed hu hv hd)

/-- The bound linear in elapsed time and generator error, also for a sampled path. -/
theorem linear (ht : 0 ≤ T) (hu : Solves H U T) (hv : Solves G V T)
    (hd : ∀ᵐ t : ℝ, t ∈ Ioc 0 T → ‖H t - G t‖ ≤ δ) :
    ‖U T - V T‖ ≤ T * δ := by
  have h := integral ht hu hv (c := fun _ => δ) intervalIntegrable_const hd
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using h

/-- Page 4, Lemma 1, with the stated operator norm. The scalar estimate
uses the linear bound together with unitarity. -/
theorem lemma_one (ht : 0 ≤ T) (hu : Solves H U T) (hv : Solves G V T) (hδ : 0 ≤ δ)
    (hd : ∀ t ∈ Icc 0 T, ‖H t - G t‖ ≤ δ) :
    ‖U T - V T‖ ≤ Real.sqrt (2*T*δ) := by
  have hs := right_mem_Icc.mpr ht
  have hh : ‖U T - V T‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (l2_norm_unitary_le_one (unitary hu hs))
      (l2_norm_unitary_le_one (unitary hv hs))).trans (by norm_num))
  have ha := linear ht hu hv (δ := δ)
    (Eventually.of_forall fun t h => hd t (Ioc_subset_Icc_self h))
  rw [mul_assoc (2:ℝ)]
  exact (le_min ha hh).trans (Lemma1.min_two_sqrt _ (mul_nonneg ht hδ))

/-- In particular the propagator is unique for the same almost-everywhere generator. -/
theorem unique (ht : 0 ≤ T) (hu : Solves H U T) (hv : Solves G V T)
    (hd : ∀ᵐ t : ℝ, t ∈ Ioc 0 T → H t = G t) : U T = V T := by
  have h := linear ht hu hv (δ := 0) (by
    filter_upwards [hd] with t he
    intro hs
    simp [he hs])
  rw [mul_zero,norm_le_zero_iff,sub_eq_zero] at h
  exact h

end Comparison

end Qatlib.Papers.AdiabPower02.MainResults.Physical
