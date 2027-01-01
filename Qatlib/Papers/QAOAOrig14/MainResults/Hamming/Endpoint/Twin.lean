/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Continuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The equal-amplitude terminal line in layer coordinates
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

variable {u : Sector n}

/-- Both minimizing weight layers carry the same complex amplitude. -/
def twin (n : ℕ) (z : ℂ) : Sector n :=
  EuclideanSpace.single (Fin.last n) z + EuclideanSpace.single (penult n) z

/-- The top and penultimate layers are distinct throughout the comparison regime. -/
theorem ends_ne (hn : 10000 ≤ n) : penult n ≠ Fin.last n := by
  rw [Ne,Fin.ext_iff]
  simp only [penult,Fin.val_last]
  omega

/-- Restriction to a layer in the pair. -/
theorem twin_in (hn : 10000 ≤ n) (z : ℂ) (i : Fin (n+1)) (hi : paired n i.val) :
    twin n z i = z := by
  have h := ends_ne hn
  rcases hi with h₁|h₁
  · rw [show i=Fin.last n from Fin.ext h₁]
    simp [twin,EuclideanSpace.single,h.symm]
  rw [show i=penult n from Fin.ext h₁]
  simp [twin,EuclideanSpace.single,h]

/-- Vanishing outside the pair. -/
theorem twin_out (n : ℕ) (z : ℂ) (i : Fin (n+1)) (hi : ¬paired n i.val) :
    twin n z i = 0 := by
  have ha : i ≠ Fin.last n := fun e => hi (Or.inl (congrArg Fin.val e))
  have hb : i ≠ penult n := fun e => hi (Or.inr (congrArg Fin.val e))
  simp [twin,EuclideanSpace.single,ha,hb]

/-- Exact norm identity with both endpoints counted once. -/
theorem twin_norm (hn : 10000 ≤ n) (z : ℂ) : ‖twin n z‖^2 = 2*‖z‖^2 := by
  have he (i : Fin (n+1)) : ‖twin n z i‖^2 =
      (if i=Fin.last n then ‖z‖^2 else 0)+(if i=penult n then ‖z‖^2 else 0) := by
    have h := ends_ne hn
    by_cases hi : i=Fin.last n
    · subst i
      rw [twin_in hn z _ (Or.inl rfl),ite_eq_left rfl,ite_eq_right h.symm,add_zero]
    by_cases hj : i=penult n
    · rw [hj,twin_in hn z _ (Or.inr rfl),ite_eq_right h,ite_eq_left rfl,zero_add]
    have hh : ¬paired n i.val := fun hp => hp.elim
      (fun e => hi (Fin.ext e)) (fun e => hj (Fin.ext e))
    rw [twin_out n z i hh,ite_eq_right hi,ite_eq_right hj,norm_zero]
    norm_num
  rw [EuclideanSpace.norm_sq_eq]
  simp only [he,sum_add_distrib,sum_ite_eq',ite_eq_left (Finset.mem_univ _),two_mul]

/-- A componentwise error bound gives a convenient polynomial bound in norm. -/
theorem uniform_norm {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, ‖u i‖ ≤ r) :
    ‖u‖ ≤ ((n:ℝ)+1)*r := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  refine (sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by simp) (by norm_num)) (sq_nonneg _)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
