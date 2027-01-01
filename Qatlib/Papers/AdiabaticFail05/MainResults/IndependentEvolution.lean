/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabaticFail05.MainResults.IndependentRegister
public import Qatlib.Papers.AdiabaticFail05.MainResults.TransitionBound
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Factorization of the structured adiabatic evolution

Equations (11) and (12) of [FarhiGoldstoneGutmannNagaj2008] specify a
Hamiltonian on all `2^n` labels. Differentiating the product of the
single-site solutions gives the full Schrödinger equation. Uniqueness
then identifies the product with the ordered propagator for that
Hamiltonian, including at both endpoints.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabaticFail05.MainResults.IndependentRegister

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {n : ℕ}

/-- The cost in Eq. (11), equal to Hamming weight. -/
def cost (x : Reg n) : ℝ := ∑ i, if x i then 1 else 0

/-- The all-zero string is the unique minimizing label. -/
theorem cost_minimum (x : Reg n) : 0 ≤ cost x ∧ (cost x = 0 ↔ x = ZeroStr n) := by
  have h : ∀ i ∈ Finset.univ, (0:ℝ) ≤ if x i then 1 else 0 :=
    fun i _ => by split <;> simp
  refine ⟨Finset.sum_nonneg h, ?_⟩
  rw [cost, Finset.sum_eq_zero_iff_of_nonneg h]
  constructor
  · intro hz
    funext i
    have hi := hz i (Finset.mem_univ i)
    cases hi' : x i <;> simp [ZeroStr, hi'] at hi ⊢
  · rintro rfl i _
    simp [ZeroStr]

/-- The linear interpolation between the unit-weight driver and the
diagonal cost matrix, in reduced time. -/
def ham (n : ℕ) (s : ℝ) : Matrix (Reg n) (Reg n) ℂ :=
  ((1-s:ℝ):ℂ) • weightedDriver (n := n) (fun _ => 1) +
    (s:ℂ) • diagonal (fun x => (cost x:ℂ))

private theorem local_cost (n : ℕ) :
    diagonal (fun x : Reg n => (cost x:ℂ)) = ∑ i, wireGate n i IndependentBit.costBit := by
  ext x y
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst y
    simp [cost, wireGate_apply, IndependentBit.costBit]
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [wireGate_apply]
    split
    next he =>
      have hn : x i ≠ y i := by
        intro hi
        exact h (funext fun j => by
          by_cases hj : j = i
          · rwa [hj]
          exact he j hj)
      simp [IndependentBit.costBit, hn]
    next => rfl

/-- The full interpolation is exactly a sum over the one-site Hamiltonian. -/
theorem ham_sites (n : ℕ) (s : ℝ) :
    ham n s = ∑ i, wireGate n i (IndependentBit.ham s) := by
  rw [ham, weightedDriver, local_cost, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext x y
  simp only [wireGate_apply, IndependentBit.ham, Matrix.smul_apply, Matrix.add_apply]
  split <;> simp

/-- Self-adjointness of the full interpolation. -/
theorem ham_hermitian (n : ℕ) (s : ℝ) : (ham n s).IsHermitian := by
  rw [Matrix.IsHermitian, ham_sites, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wireGate_conjTranspose, (IndependentBit.ham_hermitian s).eq]

/-- The physical-time ordered propagator for the register, from the
uniform state up to time `t` of an experiment of duration `T`. -/
def run (n : ℕ) (T : ℝ) : ℝ → QState (Reg n) :=
  evolve (fun t => ham n (t/T)) (Uniform (Reg n))

/-- The register product obeys the scaled Schrödinger equation. -/
theorem product_evolves (n : ℕ) (T : ℝ) :
    Evolves (fun s => (T:ℂ) • ham n s)
      (fun s => productState n (IndependentBit.path.propagated T s)) 1 := by
  let v := IndependentBit.path.propagated T
  have hψ := (IndependentBit.path.propagated_solves IndependentBit.ham_continuous T).1
  constructor
  · apply continuousOn_pi.mpr
    intro x
    exact continuousOn_finsetProd Finset.univ (fun i _ => continuousOn_pi.mp hψ.continuous (x i))
  · intro s hs
    apply hasDerivAt_pi.mpr
    intro x
    have hd := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i u => v u (x i))
      (f' := fun i => ((-Complex.I) • (IndependentBit.path.scaled T s *ᵥ v s)) (x i))
      (fun i _ => hasDerivAt_pi.mp (hψ.equation s hs) (x i))
    convert hd using 1
    · rfl
    change ((-Complex.I) • (((T:ℂ) • ham n s) *ᵥ productState n (v s))) x = _
    rw [ham_sites, smul_mulVec, Matrix.sum_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, wire_product, Finset.mul_sum,
      TwoLevelPath.scaled, smul_mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = _ * (-Complex.I * (T * (IndependentBit.ham s *ᵥ v s) (x i)))
    ring

/-- Exact factorization of the physical ordered evolution at every
reduced time. No assumption of independent output measurements is needed. -/
theorem run_product (n : ℕ) {T s : ℝ} (hT : 0 < T) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    run n T (s*T) = productState n (IndependentBit.path.propagated T s) := by
  have hc : Continuous (fun t => ham n (t/T)) := by unfold ham; fun_prop
  have hr : Evolves (fun t => ham n (t/T)) (run n T) T := evolve_solves hc _ T
  have hres : Evolves (fun u => (T:ℂ) • ham n u) (fun u => run n T (u*T)) 1 := by
    constructor
    · refine hr.continuous.comp (f := fun u => u*T)
        (continuous_id.mul continuous_const).continuousOn ?_
      intro u hu
      exact ⟨mul_nonneg hu.1 hT.le, mul_le_of_le_one_left hT.le hu.2⟩
    · intro u hu
      have h := hr.equation (u*T) ⟨mul_pos hu.1 hT, mul_lt_of_lt_one_left hT hu.2⟩
      rw [mul_div_cancel_right₀ _ hT.ne'] at h
      have hu' := h.scomp (h := fun z => z*T) u ((hasDerivAt_id' u).mul_const T)
      rw [one_mul, ← Complex.coe_smul, smul_comm (T:ℂ), ← smul_mulVec] at hu'
      exact hu'
  refine hres.unique (product_evolves n T)
    (fun u _ => (ham_hermitian n u).smul (by simp [IsSelfAdjoint, RCLike.star_def])) ?_ hs
  rw [zero_mul, run, evolve_zero,
    (IndependentBit.path.propagated_solves IndependentBit.ham_continuous T).2,
    IndependentBit.initial, plus_product]

end Qatlib.Papers.AdiabaticFail05.MainResults.IndependentRegister
