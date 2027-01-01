/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Success
public import Qatlib.Papers.QAOAOrig14.MainResults.Independent.Supremum

@[expose] public section

/-!
# Angle domains of the Boolean-clause circuit

The integer spectrum permits a cost period of 2π. A period of π on a
mixer pulse contributes a common scalar on the entire register, hence
preserves every measured probability.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace Optimization

open Real (pi)
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {p : ℕ}

open Definitions
open Independent (wrap wrap_mem)

variable {J : Type} [Fintype J]

/-- Reduce a mixer pulse modulo π. -/
def short (b : ℝ) := pi * Int.fract (b/pi)

/-- This representative belongs to the mixer interval. -/
theorem short_mem (b : ℝ) : short b ∈ Set.Icc (0 : ℝ) pi := by
  refine ⟨mul_nonneg Real.pi_pos.le (Int.fract_nonneg _),?_⟩
  exact mul_le_of_le_one_right Real.pi_pos.le (Int.fract_lt_one _).le

/-- Remove all unnecessary complete periods in both lists of angles. -/
def reduce (β γ : Fin p → ℝ) : Angles p := (short ∘ β,wrap ∘ γ)

/-- Feasibility of the reduced angle lists. -/
theorem reduce_mem (β γ : Fin p → ℝ) : reduce β γ ∈ box p :=
  ⟨⟨fun i => (short_mem (β i)).1, fun i => (wrap_mem (γ i)).1⟩,
    fun i => (short_mem (β i)).2,fun i => (wrap_mem (γ i)).2⟩

private theorem rotation_sign (b : ℝ) (x y : Bool) :
    q (-(short b)) x y = (-1 : ℂ)^⌊b/pi⌋ * q (-b) x y := by
  have h : -(short b) = -b + (⌊b/pi⌋ : ℝ)*pi := by
    rw [short,Int.fract,mul_sub,mul_div_cancel₀ _ Real.pi_pos.ne']
    ring
  rw [q,q,h,Real.cos_add_int_mul_pi,Real.sin_add_int_mul_pi]
  split <;> push_cast <;> ring

/-- At register level only a global sign survives the mixer reduction. -/
theorem mixer_sign (b : ℝ) :
    evolve (short b) (mixer V) =
      ((-1 : ℂ)^⌊b/pi⌋)^Fintype.card V • evolve b (mixer V) := by
  ext x y
  simp only [evolve,mixer_entry,rotation_sign,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Matrix.smul_apply,smul_eq_mul]

/-- Every Boolean clause contributes an integer to the energy, so each
cost unitary itself is unchanged under reduction. -/
theorem cost_wrap (C : Clauses V J) (t : ℝ) :
    evolve (wrap t) (driver C.cost) = evolve t (driver C.cost) := by
  let k := ⌊t/(2*pi)⌋
  have ht : wrap t = t - k * (2*pi) := by
    unfold wrap Int.fract
    rw [mul_sub,mul_div_cancel₀ _ (by positivity),mul_comm (2*pi)]
  rw [evolve_driver,evolve_driver]
  congr 1
  funext x
  let d := (Finset.univ.filter fun i => C.sat i x).card
  have he : -Complex.I * (wrap t:ℂ) * (C.cost x:ℂ) =
      -Complex.I * (t:ℂ) * (C.cost x:ℂ) +
      ((k * (d:ℤ) : ℤ) : ℂ) * (2 * (pi:ℂ) * Complex.I) := by
    rw [ht,Adiabatic.cost_count]
    dsimp only [d]
    push_cast
    ring
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

/-- The reduced and unreduced words agree up to one scalar of modulus one. -/
theorem reduce_word (C : Clauses V J) (β γ : Fin p → ℝ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      circuit p (reduce β γ).1 (reduce β γ).2 C.cost = u • circuit p β γ C.cost := by
  induction p with
  | zero => exact ⟨1,norm_one,by simp [circuit]⟩
  | succ p ih =>
    obtain ⟨u,hu,he⟩ := ih (fun i => β i.succ) (fun i => γ i.succ)
    let v := ((-1 : ℂ)^⌊β 0/pi⌋)^Fintype.card V
    refine ⟨u*v,by simp [v,hu,norm_pow,norm_zpow],?_⟩
    rw [circuit,circuit]
    let a := reduce (fun i : Fin p => β i.succ) (fun i : Fin p => γ i.succ)
    change circuit p a.1 a.2 C.cost *
      step (short (β 0)) (wrap (γ 0)) C.cost = _
    unfold a
    rw [he,step,step,mixer_sign,cost_wrap,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
      mul_smul]

/-- Every bit string has exactly the same Born weight after reduction.
Consequently the box loses no attainable objective values. -/
theorem reduce_probability (C : Clauses V J) (β γ : Fin p → ℝ) (x : V → Bool) :
    probability (reduce β γ).1 (reduce β γ).2 C.cost x = probability β γ C.cost x := by
  obtain ⟨u,hu,he⟩ := reduce_word C β γ
  rw [probability,probability,state,state,he,Matrix.smul_mulVec,Pi.smul_apply,
    norm_smul,hu,one_mul]

/-- Any pair of angle vectors realizes the same mean inside the box. -/
theorem reduce_objective (C : Clauses V J) (a : Angles p) :
    objective C (reduce a.1 a.2) = objective C a := by
  unfold objective Clauses.mean
  exact Finset.sum_congr rfl fun x _ => congrArg (· * C.cost x)
    (reduce_probability C a.1 a.2 x)

/-- The maximum from Equation (8) is also a maximum over unrestricted real angles. -/
theorem real_maximum (C : Clauses V J) (p : ℕ) :
    IsGreatest (Set.range (objective C (p := p))) (maximum C p) := by
  obtain ⟨a,_,ha⟩ := (maximum_attained C p).1
  refine ⟨⟨a,ha⟩,?_⟩
  rintro _ ⟨b,rfl⟩
  rw [← reduce_objective C b]
  exact le_maximum C (reduce_mem _ _)

end Optimization

end Qatlib.Papers.QAOAOrig14.MainResults
