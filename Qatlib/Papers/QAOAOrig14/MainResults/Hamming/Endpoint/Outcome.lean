/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Terminal
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapBorn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Both Born weights in the full computational basis
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow Trap
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n w : ℕ} {s δ : ℝ}

/-- Total measured probability on strings of exactly weight w. -/
def layer (n w : ℕ) (T : ℝ) :=
  ∑ z : Fin n → Bool with hammingWeight z = w, mass n T 1 z

/-- Total mass outside the two highest Hamming layers. -/
def lowerMass (n : ℕ) (T : ℝ) :=
  ∑ z : Fin n → Bool with hammingWeight z < n-1, mass n T 1 z

/-- Sum over all strings of a fixed weight, with binomial multiplicity. -/
theorem layer_eq (i : Fin (n+1)) (T : ℝ) :
    layer n i.val T = ‖evolved n T 1 i‖^2 := by
  let v := evolved n T 1
  let f (k : Fin (n+1)) := if k=i then
    ‖((√(Nat.choose n k.val:ℝ):ℝ):ℂ)⁻¹*v k‖^2 else 0
  have he (z : Fin n → Bool) :
      (if hammingWeight z=i.val then mass n T 1 z else 0) = f (WeightSector.index z) := by
    have hh : hammingWeight z=i.val ↔ WeightSector.index z=i := by rw [Fin.ext_iff];rfl
    simp only [f,hh,Slow.mass,run_eq,WeightSector.embed_apply,v]
  rw [layer,Finset.sum_filter]
  simp only [he,WeightSector.grouped]
  simp only [f,mul_ite,mul_zero,sum_ite_eq',
    ite_eq_left (Finset.mem_univ _)]
  have hp := Nat.choose_pos (show i.val ≤ n by omega)
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    mul_pow,inv_pow,sq_sqrt (by positivity),← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

/-- The complementary event for the two terminal layers. -/
theorem three_masses (hn : 10000 ≤ n) (T : ℝ) :
    layer n n T + layer n (n-1) T + lowerMass n T = 1 := by
  rw [layer,layer,lowerMass,Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,
    ← sum_add_distrib,← sum_add_distrib]
  refine Eq.trans ?_ (mass_total n T 1)
  refine sum_congr rfl fun z _ => ?_
  have hz : hammingWeight z ≤ n := Nat.le_of_lt_succ (WeightSector.index z).isLt
  split_ifs <;> first | omega | simp

/-- Nonasymptotic probability estimate for either of the terminal weights. -/
theorem born_bound {T : ℝ} (hr : Prepared n) (hd : δ ∈ Ioo (0:ℝ) 1) (ht : 0 < T)
    (hw : paired n w) : |layer n w T-1/2| ≤ 9/2*total n δ T := by
  have hn := hr.large
  have hu : w < n+1 := by unfold paired at hw;omega
  let i : Fin (n+1) := ⟨w,hu⟩
  change |layer n i.val T-1/2| ≤ _
  rw [layer_eq]
  exact half_error hr hd ht i hw

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
