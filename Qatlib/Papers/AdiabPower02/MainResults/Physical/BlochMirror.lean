/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.BlochTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A midpoint crossing implies exact terminal success

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Papers.AdiabPower02.GapExamples
open Set Filter
variable {n : ℕ} {t s T a b ε d M : ℝ} {f : Reg n → ℝ}


namespace Bloch

open Motion

/-- Two exact trajectories agreeing at an intermediate point agree later. -/
theorem determine {u v : Curve} (hu : Flows u T) (hv : Flows v T)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (he : u.x a = v.x a ∧ u.y a = v.y a ∧ u.z a = v.z a) :
    u.x b = v.x b ∧ u.y b = v.y b ∧ u.z b = v.z b := by
  have hd (s : ℝ) (hs : s ∈ Ioo a b) : Fits v T 0 s := by
    obtain ⟨hx,hy,hz⟩ := hv.2 s (Ioo_subset_Ioo ha hb hs)
    exact ⟨0,0,0,by simp,by simp,by simp,by simpa using hx,by simpa using hy,by simpa using hz⟩
  have h := Bloch.compare hu hv.1 ha hb hab le_rfl hd
  have h0 : separation u v a = 0 := by simp [separation,he.1,he.2.1,he.2.2]
  rw [h0,Real.sqrt_zero,mul_zero,mul_zero,add_zero,Real.sqrt_le_iff,separation] at h
  have hd0 := h.2
  have hx := sq_nonneg (u.x b - v.x b)
  have hy := sq_nonneg (u.y b - v.y b)
  have hz := sq_nonneg (u.z b - v.z b)
  refine ⟨?_,?_,?_⟩ <;> nlinarith

/-- The zero-duration solution has not moved. -/
theorem positive : shoot 0 = 1 := by
  let u : Curve := ⟨fun _ => 1,fun _ => 0,fun _ => 0⟩
  have hu : Flows u 0 := by
    refine ⟨⟨continuousOn_const,continuousOn_const,continuousOn_const⟩,?_⟩
    intro s _
    simpa [u] using (show HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 s ∧
        HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 s ∧ HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 s from
      ⟨hasDerivAt_const _ _,hasDerivAt_const _ _,hasDerivAt_const _ _⟩)
  have h := determine (equation 0) hu le_rfl (show (1/2:ℝ) ≤ 1 by norm_num)
    (by norm_num) (start 0)
  rw [shoot,score,h.1,h.2.2]
  norm_num [u]

/-- At a zero of the shooting function the second half is the reflection of
the first. The final Z coordinate is exactly one. -/
theorem endpoint (h : shoot T = 0) : (physical T).z 1 = 1 := by
  have hm : (physical T).x (1/2) = (physical T).z (1/2) := sub_eq_zero.mp h
  have hh := determine (equation T) (reflection (equation T))
    (show (0:ℝ) ≤ 1/2 by norm_num) le_rfl (by norm_num)
    (by simp only [reflected,show (1:ℝ)-1/2 = 1/2 by norm_num,hm,and_self])
  rw [hh.2.2]
  simp [reflected,(start T).1]

/-- One duration works for every register size if the midpoint condition holds. -/
theorem exact_run (ht : 0 < T) (h : shoot T = 0) (n : ℕ) :
    BornProb (IndependentRegister.run n T T) (ZeroStr n) = 1 := by
  have he : ‖bit T 1 false‖^2 - ‖bit T 1 true‖^2 = 1 := endpoint h
  have hz : IndependentRegister.excitation T = 0 := by
    change ‖bit T 1 true‖^2 = 0
    linarith [normalized T (right_mem_Icc.mpr zero_le_one)]
  rw [IndependentRegister.success_product n ht,hz,sub_zero,one_pow]

end Bloch

end Qatlib.Papers.AdiabPower02.MainResults.Physical
