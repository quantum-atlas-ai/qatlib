/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential localization with an inhomogeneous source
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


variable {A B F : Op n} {K : ℝ}

private theorem row_relation (hn : 10000 ≤ n) {i : Fin (n+1)}
    (hi : Interior n i.val 0) (hh : aux n s*A = A*B+F) :
    (onsite 3 n i.val s:ℂ) • row A i =
      (row A i).comp B + row F i +
      (hopping n i.val s:ℂ) • row A ⟨i.val+1,by unfold Interior at hi;omega⟩ +
      (hopping n (i.val-1) s:ℂ) • row A ⟨i.val-1,by omega⟩ := by
  ext v
  change (onsite 3 n i.val s:ℂ)*A v i = A (B v) i + F v i +
    (hopping n i.val s:ℂ)*A v ⟨i.val+1,by unfold Interior at hi;omega⟩ +
    (hopping n (i.val-1) s:ℂ)*A v ⟨i.val-1,by omega⟩
  have he : aux n s (A v) i = A (B v) i + F v i :=
    congrArg (fun u : Sector n => u i) (DFunLike.congr_fun hh v)
  rw [strip_row hn hi] at he
  rw [← he]
  abel

private theorem step (hn : 10000 ≤ n) (hs : s ∈ Icc (0:ℝ) 1)
    {i : Fin (n+1)} (hi : Interior n i.val 0) (hh : aux n s*A = A*B+F)
    (hb : ‖B‖ ≤ s*trial 3 n+1) {r : ℝ} (hr : 0 ≤ r) (hf : ‖row F i‖ ≤ r)
    (hp : ‖row A ⟨i.val+1,by unfold Interior at hi;omega⟩‖ ≤ r)
    (hm : ‖row A ⟨i.val-1,by omega⟩‖ ≤ r) : ‖row A i‖ ≤ r*decayRate := by
  have hx := hopping_nonneg n i.val hs.2
  have hy := hopping_nonneg n (i.val-1) hs.2
  obtain ⟨hg,hc⟩ := strip_margin hn hi hs hb
  have hz : 0 ≤ onsite 3 n i.val s := by linarith [norm_nonneg B]
  have he := congrArg norm (row_relation hn hi hh)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz] at he
  have hl := he.trans_le ((norm_add_le _ _).trans (add_le_add_left
    ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _))
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hx,abs_of_nonneg hy] at hl
  apply le_of_mul_le_mul_left _ hg
  linarith only [hl,(row A i).opNorm_comp_le B,hf,mul_le_mul_of_nonneg_left hp hx,
    mul_le_mul_of_nonneg_left hm hy,mul_le_mul_of_nonneg_right hc hr]

/-- A low-energy operator equation with a localized source forces
exponential row decay. The same argument covers spectral functions
and inhomogeneous equations for the reduced inverse. -/
theorem localize (hn : 10000 ≤ n) (hs : s ∈ Icc (0:ℝ) 1)
    (hh : aux n s*A = A*B+F) (hb : ‖B‖ ≤ s*trial 3 n+1)
    (ha : ‖A‖ ≤ K) (hf : Localized F K) : Localized A K := by
  intro d i hi
  induction d generalizing i with
  | zero => simpa using (row_bound A i).trans ha
  | succ d ih =>
    obtain ⟨_,_,hm,hp,hw⟩ := neighbors hi
    have ht : Interior n i.val d := by unfold Interior at *;omega
    rw [pow_succ,← mul_assoc]
    exact step hn hs hw hh hb
      (mul_nonneg ((norm_nonneg _).trans ha) (pow_nonneg decay_bounds.1.le _))
      (hf d i ht) (ih _ hp) (ih _ hm)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
