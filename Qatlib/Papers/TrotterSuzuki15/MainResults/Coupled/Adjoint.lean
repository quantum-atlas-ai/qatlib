/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Algebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite commutator identities for actual unitary shears
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

variable {g : Flow D} {Y : Operator D}

/-- A short nilpotent ad-chain guarantees all required mixed
derivatives by automatic regularity on its finite real span. -/
theorem compatible_three (hy : Skew Y)
    (hz : ad g.gen (ad g.gen (ad g.gen Y)) = 0) : Compatible g Y := by
  let H : Fin 3 → Operator D := ![Y,ad g.gen Y,ad g.gen (ad g.gen Y)]
  have h : Stable g H := by
    constructor
    · intro i
      fin_cases i
      · exact hy
      · exact skew_bracket g.skew hy
      exact skew_bracket g.skew (skew_bracket g.skew hy)
    intro i
    fin_cases i
    · exact hull_mem H 1
    · exact hull_mem H 2
    change ad g.gen (ad g.gen (ad g.gen Y)) ∈ hull H
    rw [hz]
    exact (hull H).zero_mem
  exact h.compatible 0

/-- Equality of derivatives determines a curve up to its value at
the origin, even on an incomplete normed domain. -/
theorem agree {f h d : ℝ → D} (hf : ∀ t, HasDerivAt f (d t) t)
    (hh : ∀ t, HasDerivAt h (d t) t) (h₀ : f 0 = h 0) (s : ℝ) :
    f s = h s := by
  have hz (t) : HasDerivAt (fun x => f x - h x) 0 t := by
    simpa only [sub_self] using! (hf t).sub (hh t)
  have hs := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
    (fun t => (hz t).deriv) s 0
  rw [h₀,sub_self] at hs
  exact sub_eq_zero.mp hs

/-- An algebraic commuting observable commutes with the actual
unitary group on the shared domain. -/
theorem fixed (hy : Skew Y) (hz : ad g.gen Y = 0) (s : ℝ) :
    conjugate g s Y = Y := by
  have he : Compatible g Y := compatible_three hy (by rw [hz,map_zero,map_zero])
  apply LinearMap.ext
  intro v
  have hd (t : ℝ) : HasDerivAt (fun u => conjugate g u Y v) 0 t := by
    simpa only [hz,map_zero,LinearMap.zero_apply] using conjugate_derivative he v t
  exact agree (d := fun _ => 0) hd (fun t => hasDerivAt_const t (Y v))
    (by simp only [conjugate_apply,neg_zero,g.zero]) s

/-- Exact linear transport under a shear. -/
theorem affine (hy : Skew Y) (hz : ad g.gen (ad g.gen Y) = 0) (s : ℝ) :
    conjugate g s Y = Y + s • ad g.gen Y := by
  have he : Compatible g Y := compatible_three hy (by rw [hz,map_zero])
  apply LinearMap.ext
  intro v
  have hd (t : ℝ) : HasDerivAt (fun u => conjugate g u Y v) (ad g.gen Y v) t := by
    have h := conjugate_derivative he v t
    rwa [fixed (skew_bracket g.skew hy) hz t] at h
  have ha (t : ℝ) : HasDerivAt (fun u : ℝ => Y v + u • ad g.gen Y v) (ad g.gen Y v) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (ad g.gen Y v)).const_add (Y v)
  exact agree (d := fun _ => ad g.gen Y v) hd ha
    (by simp only [conjugate_apply,neg_zero,g.zero,zero_smul,add_zero]) s

/-- Exact quadratic transport under a shear, without formally
expanding any unbounded operator into an infinite series. -/
theorem parabolic (hy : Skew Y)
    (hz : ad g.gen (ad g.gen (ad g.gen Y)) = 0) (s : ℝ) :
    conjugate g s Y = Y + s • ad g.gen Y + (s^2/2) • ad g.gen (ad g.gen Y) := by
  have he : Compatible g Y := compatible_three hy hz
  apply LinearMap.ext
  intro v
  let a := ad g.gen Y v
  let b := ad g.gen (ad g.gen Y) v
  have hd (t : ℝ) : HasDerivAt (fun u => conjugate g u Y v) (a + t • b) t := by
    have h := conjugate_derivative he v t
    rw [affine (skew_bracket g.skew hy) hz t] at h
    exact h
  have ha (t : ℝ) : HasDerivAt (fun u : ℝ => Y v + u • a + (u^2/2) • b) (a + t • b) t := by
    have ht : HasDerivAt (fun u : ℝ => u^2/2) t t := by
      convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
      norm_num
    simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const a).const_add (Y v)).add
      (ht.smul_const b)
  exact agree (d := fun t => a + t • b) hd ha
    (by norm_num [conjugate_apply,g.zero]) s

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
