/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.ChainSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Minimizing the reversible quotient with the correct multiplicity

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


open Qatlib.Concepts.GraphSpectral.SpectralCheeger

variable {P : ReversibleFlow V}

namespace Balanced

omit [DecidableEq V] in
/-- Translating an observable does not change its energy. -/
theorem shift_energy (P : ReversibleFlow V) (f : V → ℝ) (a : ℝ) :
    P.energy (fun i => f i-a) = P.energy f := by
  simp only [ReversibleFlow.energy,sub_sub_sub_cancel_right]

omit [DecidableEq V] in
/-- The variance is the least second moment over all translations of f. -/
theorem shift_mass (P : ReversibleFlow V) (f : V → ℝ) (a : ℝ) :
    P.variance f ≤ (root P*(fun i => f i-a)) ⬝ᵥ (root P*(fun i => f i-a)) := by
  have he : (root P*(fun i => f i-a)) ⬝ᵥ (root P*(fun i => f i-a)) =
      ∑ i, P.mass i * (f i-a)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.mul_apply,mass]
    ring
  rw [he,P.sum_sq_sub_eq]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable [Nontrivial V]

/-- The second level bounds the Dirichlet quotient from below, even for a
disconnected chain: translate f perpendicular to the spectral theorem's chosen ground mode. -/
theorem lower (hp : ∀ i, 0 < P.mass i) (f : V → ℝ) :
    second (lap_real P)*P.variance f ≤ P.energy f := by
  let h := lap_real P
  have hs : 0 ≤ second h := (top_eigenvalue hp).1.symm.le.trans (low_le h _)
  by_cases ho : root P ⬝ᵥ ground h = 0
  · have hr := penalty h (root P)
    rw [unit,mul_one,qform,stationary hp,dotProduct_zero,ho] at hr
    have he : second h = 0 := by nlinarith
    rw [he,zero_mul]
    exact P.energy_nonneg f
  let a := ((root P*f) ⬝ᵥ ground h)/(root P ⬝ᵥ ground h)
  let g := fun i => f i - a
  have hg : (root P*g) ⬝ᵥ ground h = 0 := by
    have e : root P*g = root P*f - a • root P := by
      funext i
      simp only [g,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [e,sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ ho,sub_self]
  have ht := penalty h (root P*g)
  rw [hg,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,energy hp,shift_energy] at ht
  exact le_trans (mul_le_mul_of_nonneg_left (shift_mass P f a) hs) ht

/-- The algebraic second level and the infimum over nonconstant observables coincide. -/
theorem second_eq (hp : ∀ i, 0 < P.mass i) :
    second (lap_real P) = P.gap := by
  obtain ⟨u,hu,hm,he⟩ := plane_trial (lap_real P) (root P)
  rw [dotProduct_comm] at hu
  have hv : P.variance (u/root P) = u ⬝ᵥ u := by
    rw [← center_mass (mass P),uncenter (mass P) (positive hp) hu,reweight (positive hp)]
  have hc : IsLeast P.quotients (second (lap_real P)) := by
    constructor
    · refine ⟨u/root P,hm.trans_eq hv.symm,?_⟩
      rw [eq_div_iff (hm.trans_eq hv.symm).ne']
      refine le_antisymm (lower hp _) ?_
      rw [hv,← energy hp,reweight (positive hp)]
      exact he
    · rintro _ ⟨f,hf,rfl⟩
      exact (le_div_iff₀ hf).mpr (lower hp f)
  exact hc.csInf_eq.symm

/-- Proposition 2 with full support: the difference concerns algebraic eigenvalues,
not eigenvalue moduli. Irreducibility and aperiodicity are unnecessary for this bound. -/
theorem proposition_two (hp : ∀ i, 0 < P.mass i) :
    ∃ h : P.cuts.Nonempty, P.conductance h^2/2 ≤
        eigenvalue P (bottomIndex V)-eigenvalue P (nextIndex V) ∧
      eigenvalue P (bottomIndex V)-eigenvalue P (nextIndex V) ≤ 2*P.conductance h := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne V
  let h := P.cuts_nonempty hij (hp i) (hp j)
  have he : eigenvalue P (bottomIndex V)-eigenvalue P (nextIndex V) = P.gap := by
    rw [(top_eigenvalue hp).2,eigenvalue,sub_sub_cancel]
    exact second_eq hp
  rw [he]
  exact ⟨h,P.cheeger_lower h,P.cheeger_upper h⟩

end Balanced

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
