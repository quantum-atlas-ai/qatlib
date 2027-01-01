/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapUncertainty
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Identification with the independent-bit energy
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent QuantumSpike
open Finset Real Set Matrix
variable {n w : ℕ} {p : ℝ}

private theorem edge_mass (hp : p ∈ Ioo (0:ℝ) 1) (hw : w ≤ n) :
    √(p*(1-p))*edge (n+1) w*root (n+1) p w*root (n+1) p (w+1) =
      ((n:ℝ)+1)*p*(1-p)*mass n p w := by
  have hp₀ := hp.1
  have hq := sub_pos.mpr hp.2
  have hw₀ : 0 ≤ ((n:ℝ)+1-w) := by
    linarith [show (w:ℝ) ≤ n by exact_mod_cast hw]
  have he := mass_pos hp hw
  apply (sq_eq_sq₀ (by unfold root edge; positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,mul_pow,root_sq hp (by omega : w+1 ≤ n+1),
    root_sq hp (by omega : w ≤ n+1),sq_sqrt (by positivity),edge,Nat.cast_succ,
    sq_sqrt (by positivity)]
  calc
    _ = p*(1-p)*(mass (n+1) p w*((n:ℝ)+1-w))*
        (mass (n+1) p (w+1)*((w:ℝ)+1)) := by ring
    _ = _ := by rw [vacant hw,occupied]; ring

private theorem step_mean (hp : p ∈ Ioo (0:ℝ) 1) (n : ℕ) (f : ℕ → ℝ) :
    √(p*(1-p))*mean (dress (n+1) p f) (spinSx (n+1)) =
      ((n:ℝ)+1)*p*(1-p)*average n p (fun k => f k*f (k+1)) := by
  rw [spin_edges,average,← Fin.sum_univ_eq_sum_range,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [dress,Fin.val_castSucc,Fin.val_succ]
  linarith only [congrArg (fun x => x*f i.val*f (i.val+1))
    (edge_mass hp (Nat.le_of_lt_succ i.isLt))]

private theorem diagonal (hp : p ∈ Ioo (0:ℝ) 1) (n : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin (n+1+1), ((((n+1:ℕ):ℝ)-i.val)*p+i.val*(1-p))*
      (dress (n+1) p f i)^2) =
      ((n:ℝ)+1)*p*(1-p)*(average n p (fun w => f w^2)+average n p (fun w => f (w+1)^2)) := by
  have hd : (∑ i : Fin (n+1+1), ((((n+1:ℕ):ℝ)-i.val)*p+i.val*(1-p))*
      (dress (n+1) p f i)^2) =
      p*average (n+1) p (fun w => ((n:ℝ)+1-w)*f w^2)+
      (1-p)*average (n+1) p (fun w => (w:ℝ)*f w^2) := by
    simp only [average,← Fin.sum_univ_eq_sum_range,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [dress,mul_pow,root_sq hp (by omega : i.val ≤ n+1),Nat.cast_succ]
    ring
  rw [hd,vacant_average,occupied_average]
  ring

/-- Under binomial dressing the spin comparison is precisely the
independent-bit energy, including both boundary layers. -/
theorem kinetic_form (hp : p ∈ Ioo (0:ℝ) 1) (n : ℕ) (f : ℕ → ℝ) :
    kinetic p (dress n p f) = form n p f := by
  cases n with
  | zero => simp [kinetic,spin_edges,form]
  | succ n =>
    rw [kinetic,diagonal hp, mul_assoc 2,step_mean hp]
    simp only [form,average,Nat.add_sub_cancel,Nat.cast_succ,mul_sum,← sum_add_distrib,
      ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring

/-- The orthogonal complement of the product vector pays at least
one unit of comparison energy. -/
theorem kinetic_bound (hp : p ∈ Ioo (0:ℝ) 1) (v : Fin (n+1) → ℝ)
    (hv : base n p ⬝ᵥ v = 0) : (∑ i, v i^2) ≤ kinetic p v := by
  obtain ⟨f,rfl⟩ := represent hp v
  rw [base,QuantumSpike.inner hp] at hv
  simp only [one_mul] at hv
  rw [QuantumSpike.norm hp,kinetic_form hp]
  simpa only [hv,zero_pow (by decide : 2 ≠ 0),sub_zero] using poincare hp n f

/-- The product vector has zero comparison energy. -/
theorem kinetic_zero (hp : p ∈ Ioo (0:ℝ) 1) (n : ℕ) : kinetic p (base n p) = 0 := by
  rw [base,kinetic_form hp]
  simp [form,average]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
