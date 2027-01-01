/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapFilter
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapLipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniformly slowly varying spectral window
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


open scoped CStarAlgebra
variable {t : ℝ}

/-- The scalar parameter whose positive part selects the desired window. -/
def ramp (n : ℕ) (x : ℝ) := 1/40-stretch n*x

/-- Hermitian argument for the squared positive part. -/
def shiftedWindow (n : ℕ) (s : ℝ) := cfc (ramp n) (aux n s)

private theorem ramp_bound (hn : 4 ≤ n) (hs : s ∈ Icc (0:ℝ) 1) {x : ℝ}
    (hx : x ∈ spectrum ℝ (aux n s)) : |ramp n x| ≤ 1 := by
  have hh := aux_range hn hs hx
  have hn' : 0 < n := by omega
  have h₀ : 0 ≤ stretch n*x := mul_nonneg (by unfold stretch;positivity) hh.1
  have h₁ : stretch n*x ≤ 1 := by
    rw [stretch,← div_eq_inv_mul,div_le_iff₀ (by positivity)]
    linarith only [hh.2,pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]
  rw [ramp,abs_le]
  constructor <;> linarith only [h₀,h₁]

/-- Bound on the scaled auxiliary operator at every physical time. -/
theorem shifted_bound (hn : 4 ≤ n) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖shiftedWindow n s‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro x hx
  rw [Real.norm_eq_abs]
  exact ramp_bound hn hs hx

/-- The spectral function and the squared positive part agree. -/
theorem window_eq (n : ℕ) (s : ℝ) :
    window n s = (shiftedWindow n s)⁺*(shiftedWindow n s)⁺ := by
  have ha : IsSelfAdjoint (aux n s) := lift_self (well_self _ _)
  let f : ℝ → ℝ := (·⁺ : ℝ → ℝ) ∘ ramp n
  have he : (shiftedWindow n s)⁺ = cfc f (aux n s) := by
    have hf : Continuous (·⁺ : ℝ → ℝ) := by simp only [_root_.posPart_def];fun_prop
    rw [shiftedWindow,CFC.posPart_def,cfcₙ_eq_cfc (hf := hf.continuousOn),
      ← cfc_comp _ _ _ ha hf.continuousOn (spectral_continuous _ _ _)]
  rw [he,← cfc_mul _ _ _ (spectral_continuous _ _ _) (spectral_continuous _ _ _),window]
  apply cfc_congr
  intro x _
  simp only [f,Function.comp_apply,_root_.posPart_def,ramp,scalarWindow,sq]

private theorem shifted_formula (n : ℕ) (s : ℝ) :
    shiftedWindow n s = (1/40:ℝ) • (1 : Op n) - stretch n • aux n s := by
  have ha : IsSelfAdjoint (aux n s) := lift_self (well_self _ _)
  change cfc (fun x : ℝ => 1/40-stretch n • x) (aux n s) = _
  rw [cfc_sub (fun _ : ℝ => (1/40:ℝ)) (fun x => stretch n • x) _ continuousOn_const
      (by fun_prop),cfc_const _ _ ha,Algebra.algebraMap_eq_smul_one,
    cfc_smul (stretch n) (fun x : ℝ => x),cfc_id' ℝ _ ha]

/-- The operator varies at bounded speed on the whole path,
independently of size, including at the degenerate endpoint. -/
theorem window_change (hn : 4 ≤ n) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ‖window n s-window n t‖ ≤ 3*‖s-t‖ := by
  rw [window_eq,window_eq]
  have hh : ∀ r, IsSelfAdjoint (shiftedWindow n r) := fun _ => IsSelfAdjoint.cfc
  refine (window_lipschitz (hh s) (hh t) (shifted_bound hn hs) (shifted_bound hn ht)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hn' : 0 < n := by omega
  have hg : 0 ≤ stretch n := by unfold stretch;positivity
  rw [shifted_formula,shifted_formula,sub_sub_sub_cancel_left,← smul_sub,
    aux_eq,aux_eq,add_sub_add_left_eq_sub,← sub_smul,norm_smul,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hg,norm_sub_rev]
  have h : stretch n*‖velocity n‖ ≤ 1 := by
    rw [stretch,← div_eq_inv_mul,div_le_iff₀ (by positivity)]
    linarith only [velocity_bound hn,pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]
  linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg (s-t))]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
