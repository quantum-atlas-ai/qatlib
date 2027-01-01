/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.StationaryExample
import Mathlib.Tactic.Linarith

/-!
# Why the last QLanczos vector must be retained

For the single-qubit example the energy decreases under positive
imaginary time from an equal superposition. Keeping only time zero
cannot bound the energy of any later state from below by the usual
variational argument. This covers the odd horizon one if only even
labels are kept. It also tests omission of a last even label without
attributing a particular deletion choice to the paper's stabilization.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.OmittedLast

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate
open Trajectory EvenTable Pencil Minimum StationaryExample


/-- Both basis amplitudes are one before normalization. -/
def both : State Bool := WithLp.toLp 2 fun _ => (1:ℂ)

/-- Equal superposition of the two levels. -/
def start : State Bool := normalize both

private theorem both_ne : both ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg (fun z : State Bool => z false) h)

/-- The example starts in a normalized state. -/
theorem unit_start : ‖start‖ = 1 := norm_normalize_eq_one both_ne

private theorem start_ne : start ≠ 0 := norm_ne_zero_iff.mp (unit_start.trans_ne one_ne_zero)

/-- Physical Rayleigh quotient of the one-qubit Hamiltonian. -/
theorem quotient (x : State Bool) :
    (hamCLM levels).rayleighQuotient x =
      ‖x true‖^2 / (‖x true‖^2 + ‖x false‖^2) := by
  have ha : hamCLM levels x = EuclideanSpace.single true (x true) := by
    ext i
    cases i <;> simp [ham_apply,levels,act,mulVec_diagonal]
  rw [ContinuousLinearMap.rayleighQuotient,ContinuousLinearMap.reApplyInnerSelf_apply,
    ha,EuclideanSpace.norm_sq_eq,PiLp.inner_apply]
  simp
  exact congrArg (· / (‖x true‖^2 + ‖x false‖^2)) (Complex.normSq_eq_norm_sq _)

/-- The initial energy is one half. -/
theorem starting_energy : (hamCLM levels).rayleighQuotient start = 1/2 := by
  have hn : (‖both‖:ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr both_ne))
  rw [start,normalize,ContinuousLinearMap.rayleigh_smul _ _ hn,quotient]
  norm_num [both]

/-- The only retained column at horizon zero has energy one half.
Its entire physical subspace has that same energy. -/
theorem retained (τ : ℝ) :
    let v := columns levels τ start 0
    IsLeast {e : ℝ | IsRoot levels v (e : ℂ)} (1/2) ∧
    subspaceGroundEnergy (hamCLM levels) (trialSpace v) = 1/2 := by
  intro v
  have hv : v 0 = start := by
    change normalize (raw levels τ start 0) = start
    rw [raw_zero,normalize,unit_start,Complex.ofReal_one,inv_one,one_smul]
  have hm := least_root hermitian_levels (mem_trial v 0) (hv ▸ start_ne)
  obtain ⟨x,hx,he⟩ := hm.1
  have hs : synthesize v x = (x 0) • start := by
    rw [synthesize,Fin.sum_univ_one,hv]
  have hn : x 0 ≠ 0 := by
    intro hz
    apply (gram_kernel _ _).not.mp hx
    rw [hs,hz,zero_smul]
  have hr := root_energy hx he
  rw [hs,ContinuousLinearMap.rayleigh_smul _ _ hn,starting_energy] at hr
  exact ⟨hr.symm ▸ hm,hr.symm⟩

/-- At any strictly positive later time the omitted state's energy is
strictly less than the minimum on the retained time-zero subspace. -/
theorem omitted {τ : ℝ} (hτ : 0 < τ) {l : ℕ} (hl : 0 < l) :
    let v := columns levels τ start 0
    (hamCLM levels).rayleighQuotient (raw levels τ start l) <
      subspaceGroundEnergy (hamCLM levels) (trialSpace v) := by
  intro v
  have hn : (‖both‖:ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr both_ne))
  rw [(retained τ).2,raw,start,normalize,act_smul,
    ContinuousLinearMap.rayleigh_smul _ _ hn, quotient,action,action]
  have hpos : 0 < (l:ℝ)*τ := mul_pos (Nat.cast_pos.mpr hl) hτ
  have hlt : Real.exp (-(l*τ)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hpos)
  have hex := Real.exp_pos (-(l*τ))
  simp only [both, WithLp.ofLp_toLp, ↓reduceIte, Bool.false_eq_true,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hex,norm_one,one_pow]
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The omitted column is provably outside the retained space. -/
theorem outside {τ : ℝ} (hτ : 0 < τ) {l : ℕ} (hl : 0 < l) :
    raw levels τ start l ∉ trialSpace (columns levels τ start 0) := by
  intro h
  exact (omitted hτ hl).not_ge
    (qlanczos_ground_energy_le_last_vector levels _ h (raw_ne levels τ start_ne l))

end Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.OmittedLast
