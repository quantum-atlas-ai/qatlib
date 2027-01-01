/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalJumps
public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalBudget

@[expose] public section

/-!
# Realizing Eq. (15) without a bound on the number of baths

There are two jump operators per collision in the thermal representation.
Compress the completely positive part with the Choi theorem and recover
the anticommutator coefficient by tracing against every matrix unit.
This fits the fixed `D²` slots of `GKSL` even when `2m > D²`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Thermal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Papers.Dissipative15.Truncation

variable {D m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem jump_trace (K : ι → Operator D) (i j : Fin D) :
    (∑ k, K k * Matrix.single j i 1 * (K k)ᴴ).trace = (∑ k, (K k)ᴴ * K k) i j := by
  rw [Matrix.trace_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm, Matrix.trace_single_mul, one_smul]

private theorem dissipator_sum (K : ι → Operator D) (X : Operator D) :
    (∑ k, lindbladTerm (K k) X) =
    (∑ k, K k * X * (K k)ᴴ) - (1 / 2 : ℂ) •
      ((∑ k, (K k)ᴴ * K k) * X + X * ∑ k, (K k)ᴴ * K k) := by
  simp only [lindbladTerm, Finset.sum_sub_distrib, Finset.smul_sum, Matrix.sum_mul,
    Matrix.mul_sum, Finset.sum_add_distrib, smul_add]

theorem same_dissipator (K : ι → Operator D) (J : κ → Operator D)
    (h : ∀ X : Operator D, ∑ k, K k * X * (K k)ᴴ = ∑ j, J j * X * (J j)ᴴ)
    (X : Operator D) :
    ∑ k, lindbladTerm (K k) X = ∑ j, lindbladTerm (J j) X := by
  have he : ∑ k, (K k)ᴴ * K k = ∑ j, (J j)ᴴ * J j := by
    ext i j
    rw [← jump_trace, ← jump_trace, h]
  rw [dissipator_sum, dissipator_sum, h, he]

/-- A completely positive jump part can always be represented in `D²` slots. -/
theorem compress (K : ι → Operator D) :
    ∃ J : Fin (D*D) → Operator D, ∀ X,
      ∑ i, lindbladTerm (K i) X = ∑ j, lindbladTerm (J j) X := by
  obtain ⟨Y,h⟩ := MatrixMap.IsCompletelyPositive.exists_kraus _
    (MatrixMap.of_kraus_CP K)
  let e : Fin (D*D) ≃ (Fin D × Fin D) := finProdFinEquiv.symm
  refine ⟨Y ∘ e, same_dissipator _ _ ?_⟩
  intro X
  have he := DFunLike.congr_fun h X
  simp only [MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk] at he
  exact he.trans (e.sum_comp (fun i => Y i * X * (Y i)ᴴ)).symm

/-- Existence from the physical bath data, without assuming a matching generator. -/
theorem realize {H : Operator D} (hH : H.IsHermitian) (V : Fin m → Operator D)
    {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∃ G : GKSL D, G.ham = H ∧ Matches G V p := by
  let K := fun j : Fin m × Bool => jump (V j.1) (p j.1) j.2
  obtain ⟨J,hJ⟩ := compress K
  refine ⟨⟨H,hH,J⟩,rfl,?_⟩
  intro X
  change drift H X + (∑ j, (J j * X * (J j)ᴴ - (1 / 2 : ℂ) •
    ((J j)ᴴ * J j * X + X * (J j)ᴴ * J j))) = drift H X + _
  have hj : (∑ j, lindbladTerm (J j) X) = ∑ i, noise (V i) (p i) X := by
    rw [← hJ, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Fintype.sum_bool, jump_formula _ _ (hp i).1 (hp i).2, add_comm]
  rw [← hj]
  simp only [lindbladTerm, Matrix.mul_assoc]

/-- Construct the generator and bound the actual ordered word at the same time. -/
theorem realization_schedule {H : Operator D} (hH : H.IsHermitian) (hm : 0 < m)
    (V : Fin m → Operator D) {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ω : Fin m → ℝ) {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    ∃ G : GKSL D, G.ham = H ∧ Matches G V p ∧
      let n := rounds t (cost hm G V ω) ε
      0 < n ∧ correspondenceError G (baths H V ω t n) (fun i => state (p i)) t n ≤ ε ∧
      ((m*n : ℕ) : ℝ) < m * (max t (t ^ 2 * cost hm G V ω / ε) + 1) := by
  obtain ⟨G,rfl,h⟩ := realize hH V hp
  obtain ⟨hn,hc,_,hk⟩ := schedule hm h hp ω ht he
  exact ⟨G,rfl,h,hn,hc,hk⟩

end Qatlib.Papers.RepeatedLind23.MainResults.Thermal
