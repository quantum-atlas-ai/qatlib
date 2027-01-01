/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.PolarDistance
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.LocalOverlap
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Choosing the action on the kernel of the domain density

The local gate in Eq. (35) of arXiv:1901.07653v3 only needs to reproduce
the desired action on the input state. A limit of polar factors for
strictly positive inputs gives a close completion. Its action on every
purification of the original domain density is exactly that of `gate`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open scoped ComplexOrder MatrixOrder Topology
open Filter

variable {D : Type} [Fintype D] [DecidableEq D]

private theorem positive_polar {X : Matrix D D ℂ} {U : Matrix.unitaryGroup D ℂ}
    (h : (U.val * X).PosSemidef) :
    CFC.sqrt (Xᴴ * X) = U.val * X := by
  apply CFC.sqrt_unique _ h.nonneg
  have hu : U.valᴴ * U.val = 1 := U.property.1
  calc
    _ = (U.val * X)ᴴ * (U.val * X) := by rw [h.1.eq]
    _ = _ := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ, hu,
        Matrix.one_mul]

private theorem same_input {H ρ : Matrix D D ℂ} {τ : ℝ} {U : Matrix.unitaryGroup D ℂ}
    (hp : (U.val * cross H τ ρ).PosSemidef) :
    U.val * ρ = (gate H τ ρ).val * ρ := by
  have h := (positive_polar (U := U) hp).symm.trans
    (positive_polar (U := gate H τ ρ) (gate_positive H τ ρ))
  have he := congrArg (· * (filterOp H (-τ))ᴴ) h
  simpa only [cross, Matrix.mul_assoc, ← Matrix.conjTranspose_mul, invert,
    Matrix.conjTranspose_one, Matrix.mul_one] using he

omit [DecidableEq D] in
/-- Equality on the range of the domain marginal implies equality of
the output vectors for every compatible global pure state. -/
theorem act_eq_of_density {ι E : Type} [Fintype ι] [Fintype E] [DecidableEq E]
    (e : ι ≃ E × D) (ψ : State ι) {U V : Matrix D D ℂ}
    (h : U * density e ψ = V * density e ψ) :
    act (lift e U) ψ = act (lift e V) ψ := by
  let f := e.trans (Equiv.prodComm E D)
  let X := amplitude f ψ
  have hu : (U - V) * (X * Xᴴ) = 0 := by
    rw [Matrix.sub_mul]
    exact sub_eq_zero.mpr h
  have hx : U * X = V * X := by
    rw [← sub_eq_zero, ← Matrix.sub_mul, ← Matrix.self_mul_conjTranspose_eq_zero,
      Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (U - V), hu,
      Matrix.zero_mul]
  have he := congrArg (state f) ((FilterIdentity.outside_action f U ψ).trans
    (hx.trans (FilterIdentity.outside_action f V ψ).symm))
  rw [state_amplitude, state_amplitude] at he
  exact he

variable [Nonempty D]

/-- A choice of local optimizer that stays close to the identity even
for a singular domain marginal. The two matrices have exactly the same
action on the input support. Only `H`, `τ` and `ρ` enter the construction. -/
theorem exists_near {H ρ : Matrix D D ℂ} (hH : ‖H‖ ≤ 1)
    (τ : ℝ) (hρ : ρ.PosSemidef) :
    ∃ U : Matrix.unitaryGroup D ℂ, U.val * ρ = (gate H τ ρ).val * ρ ∧
      ‖U.val - 1‖ ≤ Real.sqrt (2 * Fintype.card D) * (Real.exp |τ| * |τ|) := by
  let r := fun n : ℕ => (1 / (n+1 : ℝ)) • (1 : Matrix D D ℂ) + ρ
  have hr (n : ℕ) : (r n).PosDef :=
    (Matrix.PosDef.one.smul (by positivity : 0 < 1 / (n+1:ℝ))).add_posSemidef hρ
  have ht : Tendsto r atTop (𝓝 ρ) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul
      (tendsto_const_nhds (x := (1 : Matrix D D ℂ)))
    simpa only [zero_smul, zero_add] using h.add (tendsto_const_nhds (x := ρ))
  let u := fun n => (gate H τ (r n)).val
  have hb (n : ℕ) : u n ∈ Metric.closedBall (0 : Matrix D D ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (CStarRing.norm_of_mem_unitary (gate H τ (r n)).property).le
  obtain ⟨U, -, φ, hφ, hU⟩ := (isCompact_closedBall (0 : Matrix D D ℂ) 1).tendsto_subseq hb
  have hu : U ∈ Matrix.unitaryGroup D ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    apply tendsto_nhds_unique (hU.mul hU.star)
    exact (tendsto_const_nhds (x := (1 : Matrix D D ℂ))).congr'
      (Eventually.of_forall fun n => (gate H τ (r (φ n))).property.2.symm)
  have hx : Tendsto (fun n => cross H τ (r (φ n))) atTop (𝓝 (cross H τ ρ)) :=
    (ht.comp hφ.tendsto_atTop).mul tendsto_const_nhds
  have hp : (U * cross H τ ρ).PosSemidef := by
    exact Matrix.nonneg_iff_posSemidef.mp (ge_of_tendsto (hU.mul hx)
      (Eventually.of_forall fun n => (gate_positive H τ (r (φ n))).nonneg))
  refine ⟨⟨U, hu⟩, same_input (U := ⟨U, hu⟩) hp, ?_⟩
  exact le_of_tendsto (hU.sub (tendsto_const_nhds (x := (1 : Matrix D D ℂ)))).norm
    (Eventually.of_forall fun n => gate_near hH τ (hr (φ n)))

/-- A rank-one qubit input and the zero Hamiltonian admit an optimal
completion at distance two for every step size. Near-identity control
requires a suitable choice of optimizer. -/
theorem singular_completion (τ : ℝ) :
    let ρ := diagonal (fun i : Fin 2 => if i = 0 then (1:ℂ) else 0)
    ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ∃ U : Matrix.unitaryGroup (Fin 2) ℂ, U.val * ρ = ρ ∧
        score 0 τ ρ U = score 0 τ ρ (gate 0 τ ρ) ∧ ‖U.val - 1‖ = 2 := by
  intro ρ
  let u : Fin 2 → ℂ := fun i => if i = 0 then 1 else -1
  have hp : ρ.PosSemidef := Matrix.PosSemidef.diagonal fun i => by
    simp only [Pi.zero_apply]
    split <;> simp
  have hu : diagonal u ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    refine Eq.trans (congrArg diagonal (show (fun i => u i * star u i) = fun _ => 1 from ?_))
      Matrix.diagonal_one
    funext i
    by_cases h : i = 0 <;> simp [u, h]
  have he : diagonal u * ρ = ρ := by
    rw [show ρ = _ from rfl, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : i = 0 <;> simp [u, h]
  let U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨diagonal u, hu⟩
  refine ⟨hp, by simp [ρ], U, he, ?_, ?_⟩
  · have hx : cross 0 τ ρ = ρ := by
      simp [cross, filterOp, NormedSpace.exp_zero]
    have h := same_input (U := U) (H := 0) (τ := τ) (ρ := ρ) (by
      rw [hx, show U.val = diagonal u from rfl, he]
      exact hp)
    rw [score, score, hx, h]
  · apply le_antisymm
    · simpa only [CStarRing.norm_of_mem_unitary hu, norm_one, one_add_one_eq_two] using
        norm_sub_le (diagonal u) 1
    · change 2 ≤ ‖diagonal u - 1‖
      rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
      refine le_trans ?_ (norm_le_pi_norm _ (1 : Fin 2))
      norm_num [u, show (-1:ℂ) - 1 = -(2:ℂ) from by ring]

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
