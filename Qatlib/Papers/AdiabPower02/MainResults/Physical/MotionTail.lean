/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.QubitBias
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An upper-tail bound on the evolving unperturbed state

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


namespace Motion

open IndependentRegister

/-- The actual tensor solution gives a product law at every intermediate time. -/
theorem product_law (hT : 0 < T) (hs : s ∈ Icc (0:ℝ) 1) (x : Reg n) :
    BornProb (run n T (s*T)) x =
      Tail.probability (fun b => BornProb (bit T s) b) x := by
  rw [run_product n hT hs]
  simp only [BornProb, productState, Tail.probability, bit, norm_prod, Finset.prod_pow]

/-- The single-bit energy argument controls the actual high-string probability,
with no slowness condition. -/
theorem trajectory_tail (n : ℕ) (hT : 0 < T) (he : 0 ≤ ε)
    (ht : t ∈ Icc (0:ℝ) T) :
    ∑ x ∈ Tail.high n ε, BornProb (run n T t) x ≤ Real.exp (-2 * n * ε^2) := by
  have hs : t/T ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht.1 hT.le,(div_le_one hT).mpr ht.2⟩
  have hx (x : Reg n) : BornProb (run n T t) x =
      Tail.probability (fun b => BornProb (bit T (t/T)) b) x := by
    simpa only [div_mul_cancel₀ t hT.ne'] using product_law hT hs x
  simp_rw [hx]
  exact Tail.concentration n he (fun _ => bornProb_nonneg _ _) (normalized T hs) (bias T hs)

/-- At the far corner the entire unperturbed amplitude is a power of one bit. -/
theorem trajectory_corner (n : ℕ) (hT : 0 < T) (ht : t ∈ Icc (0:ℝ) T) :
    ‖run n T t (allOnes n)‖ ≤ (1 / Real.sqrt 2)^n := by
  have hs : t/T ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht.1 hT.le,(div_le_one hT).mpr ht.2⟩
  have h := run_product n hT hs
  rw [div_mul_cancel₀ t hT.ne'] at h
  rw [h]
  simp only [productState, allOnes, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ n
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), one_pow]
  exact bias T hs

end Motion

end Qatlib.Papers.AdiabPower02.MainResults.Physical
