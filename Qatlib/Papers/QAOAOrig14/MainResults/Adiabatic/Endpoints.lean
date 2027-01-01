/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Network
public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Tail
public import Qatlib.Papers.QAOAOrig14.MainResults.Optimization.Monotone

@[expose] public section

/-!
# The two endpoints for the Boolean clause algorithm

The product of plus states is a top eigenket of the mixer, including
for the empty register. The other extreme is the best bit-string value.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {p : ℕ}

open Optimization

/-- The normalized initial register in Euclidean coordinates. -/
def uniform (V : Type) [Fintype V] : EuclideanSpace ℂ (V → Bool) :=
  WithLp.toLp 2 (plus V)

/-- Unit norm of the uniform ket. -/
theorem uniform_norm : ‖uniform V‖ = 1 := by
  have hi : ⟪uniform V,uniform V⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    exact plus_unit
  have he := congrArg Complex.re hi
  rw [inner_self_eq_norm_sq_to_K] at he
  norm_cast at he
  change ‖uniform V‖^2 = 1 at he
  nlinarith only [he,norm_nonneg (uniform V)]

/-- The sum of single-qubit flips acts by the number of sites. -/
theorem uniform_eigen :
    op (mixer V) (uniform V) = (Fintype.card V : ℂ) • uniform V := by
  have he (v : V) : bitX v *ᵥ plus V = plus V := by
    ext x
    simp [mulVec,dotProduct,bitX,plus]
  ext x
  change (mixer V *ᵥ plus V) x = (Fintype.card V : ℂ) * plus V x
  simp [mixer,Matrix.sum_mulVec,he]

/-- The variational maximum of the initial mixer is the register size. -/
theorem uniform_top : energy (op (mixer V)) (uniform V) = peak (op (mixer V)) := by
  refine le_antisymm (energy_le _ uniform_norm) ?_
  have hv : energy (op (mixer V)) (uniform V) = Fintype.card V :=
    energy_eq uniform_norm (by simpa using uniform_eigen)
  obtain ⟨x,hx,he⟩ := peak_witness (op (mixer V))
  rw [hv,← he]
  have hb := (abs_le.mp (energy_change (op (mixer V)) 0 hx)).2
  have hn : ‖op (mixer V)‖ ≤ (Fintype.card V : ℝ) := Sensitivity.mixer_bound
  simp only [show energy (0 : EuclideanSpace ℂ (V → Bool) →L[ℂ] _) x = 0 by
    simp [energy],sub_zero] at hb
  exact hb.trans hn

variable (C : Clauses V I)

/-- The final spectral maximum is the best classical clause count. -/
theorem driver_peak : peak (op (driver C.cost)) = best C := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty C.cost
  exact table_peak C.cost (fun x => Finset.le_sup' C.cost (Finset.mem_univ x)) hi.symm

/-- The expectation used for the physical program equals the ket energy. -/
theorem circuit_mean (β γ : Fin p → ℝ) :
    energy (op (driver C.cost)) (op (circuit p β γ C.cost) (uniform V)) = C.mean β γ := by
  rw [← conjugate_energy]
  have hh := congrArg Complex.re (C.mean_eq β γ)
  rw [Complex.ofReal_re] at hh
  rw [hh]
  unfold op energy
  rw [← map_star,← map_mul,← map_mul,Matrix.star_eq_conjTranspose]
  change RCLike.re ⟪_,_⟫_ℂ = _
  rw [inner_re_symm,EuclideanSpace.inner_eq_star_dotProduct,ofLp_toEuclideanCLM]
  simp only [RCLike.re_to_complex,dotProduct_comm]
  rfl

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
