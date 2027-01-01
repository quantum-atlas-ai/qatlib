/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Distribution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact reduction of total variation to the two terminal masses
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

open Filter
open scoped Topology
variable {T : ℕ → ℝ}

/-- Total variation in the original register, without quotienting the outcome space. -/
def variation (n : ℕ) (T : ℝ) :=
  (∑ z : Fin n → Bool, |Slow.mass n T 1 z-target n z|)/2

private theorem reduce (hn : 1 ≤ n) (T : ℝ) :
    ∑ z : Fin n → Bool, |Slow.mass n T 1 z-target n z| =
      ∑ i : Fin (n+1), discrepancy n i.val T := by
  let f (i : Fin (n+1)) := discrepancy n i.val T/(Nat.choose n i.val:ℝ)
  have hp (i : Fin (n+1)) : (Nat.choose n i.val:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show i.val ≤ n by omega)).ne'
  have he (z : Fin n → Bool) : |Slow.mass n T 1 z-target n z| = f (WeightSector.index z) := by
    apply (eq_div_iff (hp (WeightSector.index z))).mpr
    rw [mul_comm]
    exact string_error hn z T
  simp only [he,WeightSector.grouped]
  exact sum_congr rfl fun i _ => mul_div_cancel₀ _ (hp i)

private theorem grouped_change (hn : 10000 ≤ n) (T : ℝ) (i : Fin (n+1)) :
    discrepancy n i.val T = layer n i.val T+
      (if i=Fin.last n then |layer n n T-1/2|-layer n n T else 0)+
      (if i=penult n then |layer n (n-1) T-1/2|-layer n (n-1) T else 0) := by
  have hi : i.val=n ↔ i=Fin.last n := by rw [Fin.ext_iff];rfl
  have hj : i.val=n-1 ↔ i=penult n := by rw [Fin.ext_iff];rfl
  have ha := ends_ne hn
  simp only [discrepancy,hi,hj]
  by_cases h : i=Fin.last n
  · subst i
    simp [ha.symm]
  by_cases k : i=penult n
  · subst i
    simp [ha,show (penult n).val=n-1 from rfl]
  simp [h,k]

/-- The discrepancy of the full laws is exactly determined by the last two
masses. The n−1 term already accounts for all n one-flip strings. -/
theorem variation_eq (hn : 10000 ≤ n) (T : ℝ) :
    variation n T =
      (|layer n n T-1/2|+|layer n (n-1) T-1/2|+lowerMass n T)/2 := by
  have ht : ∑ i : Fin (n+1), layer n i.val T = 1 := by
    simp only [layer_eq,← EuclideanSpace.norm_sq_eq,evolved_norm,one_pow]
  rw [variation,reduce (by omega : 1 ≤ n)]
  simp only [grouped_change hn,sum_add_distrib,sum_ite_eq',ite_eq_left (Finset.mem_univ _),ht]
  linarith only [three_masses hn T]

/-- Total variation tends to zero, controlling even events that vary
with n, such as any subset of the one-flip layer. -/
theorem Window.variation_zero (h : Window T) :
    Tendsto (fun n => variation n (T n)) atTop (𝓝 0) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.split
  have ht := ((((h₁.sub_const (1/2)).abs).add ((h₂.sub_const (1/2)).abs)).add h₃).div_const 2
  simp only [sub_self,abs_zero,add_zero,zero_div] at ht
  exact ht.congr' ((eventually_ge_atTop 10000).mono fun n hn => (variation_eq hn (T n)).symm)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
