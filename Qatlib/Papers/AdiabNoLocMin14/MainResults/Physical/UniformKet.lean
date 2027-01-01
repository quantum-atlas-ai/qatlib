/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.KineticBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Initialization at the normalized uniform graph ground state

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


namespace Runtime

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
open scoped Matrix.Norms.L2Operator
variable {T ε g M : ℝ}

variable [Nonempty V]

/-- The scalar entry of the uniform real ground direction. -/
def amplitude (V : Type) [Fintype V] := (Real.sqrt (Fintype.card V))⁻¹

/-- The complex Hilbert space state used at time zero. -/
def uniform (V : Type) [Fintype V] :=
  WithLp.toLp 2 (fun _ : V => (amplitude V : ℂ))

omit [DecidableEq V] [Nonempty V] in
/-- Every input vertex initially has probability 1/N. -/
theorem uniform_mass (i : V) : ‖uniform V i‖^2 = 1/(Fintype.card V:ℝ) := by
  change ‖(amplitude V : ℂ)‖^2 = _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,amplitude,inv_pow,Real.sq_sqrt
    (Nat.cast_nonneg _),one_div]

/-- The complex vector is exactly normalized. -/
theorem uniform_norm (V : Type) [Fintype V] [Nonempty V] : ‖uniform V‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq,one_pow]
  change ∑ i, ‖uniform V i‖^2 = _
  simp only [uniform_mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_one_div,div_self (by positivity : (Fintype.card V:ℝ) ≠ 0)]

omit [Nonempty V] in
/-- The complex uniform state is in the exact kernel, with no choice of phase. -/
theorem uniform_kernel (G : SimpleGraph V) [DecidableRel G.Adj] :
    lift (G.lapMatrix ℝ) (uniform V) = 0 := by
  apply WithLp.ofLp_injective
  funext i
  change (Complex.ofRealHom.mapMatrix (G.lapMatrix ℝ) *ᵥ
    (Complex.ofRealHom ∘ (fun _ : V => amplitude V))) i = 0
  rw [RingHom.mapMatrix_apply,← RingHom.map_mulVec,constant]
  simp

/-- Complex ground energy at the driver endpoint. -/
theorem driver_ground (G : SimpleGraph V) [DecidableRel G.Adj] :
    groundEnergy (lift (G.lapMatrix ℝ)) = 0 := by
  obtain ⟨i⟩ := ‹Nonempty V›
  have hv : (fun _ : V => (1 : ℝ)) ≠ 0 := by
    intro he
    have hi := congrFun he i
    simp at hi
  apply energy_zero (kinetic_real G) (b := 2*G.maxDegree) _ hv (constant G _)
  intro u hu
  exact ⟨kinetic_nonneg G u,(kinetic_bound G u).trans_eq (by rw [hu,mul_one])⟩

/-- The translated cost is nonnegative and annihilates the target basis vector. -/
theorem problem_ground (hd : 0 ≤ d) (hx : AtLeast W x d) :
    groundEnergy (lift (diagonal (relative W x))) = 0 := by
  have hv : (Pi.single x 1 : V → ℝ) ≠ 0 := by
    intro he
    simpa using congrFun he x
  refine energy_zero (diagonal_real _) (b := width W) (potential_box hd hx) hv ?_
  funext i
  rw [mulVec_diagonal]
  by_cases hi : i = x
  · subst i
    simp [relative]
  · simp [hi]

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
