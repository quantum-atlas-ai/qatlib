/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.CarlemanLin24.MainResults.Source.SourceModel
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tensor dynamics for the quadratic Carleman system

[WuWangLi2024], Eqs. (4)–(7). The product rule inserts the vector field in
each slot. The off-diagonal block matches the untouched slots, leaving
both coordinates consumed by the quadratic map free.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped BigOperators

namespace Qatlib.Papers.CarlemanLin24.MainResults

open Qatlib.Papers.CarlemanLin24.MainResults.Source

/-- The block that applies the quadratic map to adjacent input slots and the identity
to each untouched slot. The output's active slot is determined by the quadratic map. -/
def physicalKronF2 {n : ℕ} (F2 : Matrix (Fin n) (PairIdx n) ℂ) (b : ℕ) :
    Matrix (TensorIdx n b) (TensorIdx n (b + 1)) ℂ :=
  fun u v =>
    ∑ i : Fin b,
      if ∀ k : Fin b, k ≠ i → u k = v (i.castSucc.succAbove k) then
        F2 (u i) (pairAt v i)
      else 0

/-- Insert two free input coordinates in place of the active output coordinate. -/
private def splice {n b : ℕ} (u : TensorIdx n b) (i : Fin b) (p : PairIdx n) :
    TensorIdx n (b + 1) :=
  Fin.insertNth i.castSucc (p 0) (Function.update u i (p 1))

/-- Reading the active pair of a spliced word returns the two input coordinates. -/
private theorem pairAt_splice {n b : ℕ} (u : TensorIdx n b) (i : Fin b) (p : PairIdx n) :
    pairAt (splice u i p) i = p := by
  funext a
  fin_cases a
  · change splice u i p i.castSucc = p 0
    exact Fin.insertNth_apply_same _ _ _
  · change splice u i p i.succ = p 1
    rw [← Fin.succAbove_castSucc_self i]
    simp only [splice, Fin.insertNth_apply_succAbove, Function.update_self]

/-- Splicing preserves every untouched coordinate. -/
private theorem splice_other {n b : ℕ} (u : TensorIdx n b) (i : Fin b) (p : PairIdx n)
    (k : Fin b) (hk : k ≠ i) : splice u i p (i.castSucc.succAbove k) = u k := by
  rw [splice, Fin.insertNth_apply_succAbove, Function.update_of_ne hk]

/-- A word matching the untouched coordinates is reconstructed from its active pair. -/
private theorem splice_pairAt {n b : ℕ} {u : TensorIdx n b} {i : Fin b}
    {v : TensorIdx n (b + 1)} (h : ∀ k, k ≠ i → u k = v (i.castSucc.succAbove k)) :
    splice u i (pairAt v i) = v := by
  have htail : Function.update u i (pairAt v i 1) = Fin.removeNth i.castSucc v := by
    funext k
    by_cases hk : k = i
    · subst k
      simp only [Fin.removeNth, Function.update_self, Fin.succAbove_castSucc_self]
      rfl
    · rw [Function.update_of_ne hk]
      exact h k hk
  rw [splice, htail]
  exact Fin.insertNth_self_removeNth _ _

/-- A sum supported on the range of an injective map can use the domain indices. -/
private theorem sum_supported_on_image {ι κ : Type*} [Fintype ι] [Fintype κ]
    (embed : ι → κ) (hinj : Function.Injective embed) (term : κ → ℂ)
    (zero_off : ∀ v, v ∉ Set.range embed → term v = 0) :
    ∑ v, term v = ∑ p, term (embed p) := by
  classical
  calc
    _ = ∑ v ∈ Finset.univ.image embed, term v := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      exact zero_off v (by simpa using hv)
    _ = _ := Finset.sum_image (fun _ _ _ _ h => hinj h)

/-- For a spliced input word, a tensor power factors into its two active entries
and the product over all untouched slots. -/
private theorem tensorPower_splice {n b : ℕ} (x : Vec n) (u : TensorIdx n b)
    (i : Fin b) (p : PairIdx n) :
    tensorPower x (b + 1) (splice u i p) =
      x (p 0) * x (p 1) * ∏ k ∈ Finset.univ.erase i, x (u k) := by
  unfold tensorPower
  rw [Fin.prod_univ_succAbove _ i.castSucc]
  simp only [splice, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hupdate : (fun k => x (Function.update u i (p 1) k)) =
      Function.update (fun k => x (u k)) i (x (p 1)) := by
    funext k
    by_cases hk : k = i
    · subst k
      simp
    · simp [Function.update_of_ne hk]
  rw [hupdate, Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  ac_rfl

/-- The corrected off-diagonal block contracts a tensor power by applying the
original quadratic map once per slot. This is the off-diagonal action of Eq. (5). -/
theorem physicalKronF2_mul_tensorPower {n b : ℕ} (F2 : Matrix (Fin n) (PairIdx n) ℂ)
    (x : Vec n) (u : TensorIdx n b) :
    (physicalKronF2 F2 b).mulVec (tensorPower x (b + 1)) u =
      ∑ i : Fin b, (F2.mulVec (fun p : PairIdx n => x (p 0) * x (p 1))) (u i) *
        ∏ k ∈ Finset.univ.erase i, x (u k) := by
  classical
  simp only [physicalKronF2, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_supported_on_image (splice u i)]
  · apply Finset.sum_congr rfl
    intro p _
    have hkeep : ∀ k, k ≠ i → u k = splice u i p (i.castSucc.succAbove k) :=
      fun k hk => (splice_other u i p k hk).symm
    simp only [ite_eq_left hkeep, pairAt_splice, tensorPower_splice, mul_assoc]
  · intro p q hpq
    simpa only [pairAt_splice] using congrArg (fun v => pairAt v i) hpq
  · intro v hv
    have hkeep : ¬ ∀ k, k ≠ i → u k = v (i.castSucc.succAbove k) :=
      fun h => hv ⟨pairAt v i, splice_pairAt h⟩
    rw [ite_eq_right hkeep, zero_mul]

/-- The diagonal block applies the original linear map at each slot of a tensor power. -/
theorem kronF1_mul_tensorPower {n b : ℕ} (F1 : Matrix (Fin n) (Fin n) ℂ)
    (x : Vec n) (u : TensorIdx n b) :
    (kronF1 F1 b).mulVec (tensorPower x b) u =
      ∑ i : Fin b, (F1.mulVec x) (u i) * ∏ k ∈ Finset.univ.erase i, x (u k) := by
  classical
  simp only [kronF1, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_supported_on_image (Function.update u i)]
  · apply Finset.sum_congr rfl
    intro p _
    have hkeep : ∀ k, k ≠ i → u k = Function.update u i p k :=
      fun k hk => (Function.update_of_ne hk _ _).symm
    rw [ite_eq_left hkeep, Function.update_self]
    have hupdate : (fun k => x (Function.update u i p k)) =
        Function.update (fun k => x (u k)) i (x p) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp
      · simp [Function.update_of_ne hk]
    unfold tensorPower
    rw [hupdate, Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
    ac_rfl
  · intro p q hpq
    simpa only [Function.update_self] using congrFun hpq i
  · intro v hv
    have hkeep : ¬ ∀ k, k ≠ i → u k = v k := by
      intro h
      refine hv ⟨v i, ?_⟩
      funext k
      by_cases hk : k = i
      · subst k
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne hk]
        exact h k hk
    rw [ite_eq_right hkeep, zero_mul]

/-- At every order, the quadratic ODE differentiates to the sum of its diagonal
and corrected off-diagonal Carleman block actions, as in Eq. (5). -/
theorem tensorPower_hasDerivAt {n b : ℕ} (F1 : Matrix (Fin n) (Fin n) ℂ)
    (F2 : Matrix (Fin n) (PairIdx n) ℂ) (x : ℝ → Vec n) (t : ℝ)
    (hx : HasDerivAt x (quadraticField F1 F2 (x t)) t) :
    HasDerivAt (fun s => tensorPower (x s) b)
      ((kronF1 F1 b).mulVec (tensorPower (x t) b) +
        (physicalKronF2 F2 b).mulVec (tensorPower (x t) (b + 1))) t := by
  apply hasDerivAt_pi.mpr
  intro u
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun i (_ : i ∈ Finset.univ) => hasDerivAt_pi.mp hx (u i))
  simpa only [tensorPower, Pi.add_apply, kronF1_mul_tensorPower,
    physicalKronF2_mul_tensorPower, quadraticField, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, mul_comm] using h

/-- The finite corrected block action uses diagonal blocks and the available
superdiagonal blocks of the Carleman matrix. -/
def physicalCarlemanLin {n N : ℕ} (F1 : Matrix (Fin n) (Fin n) ℂ)
    (F2 : Matrix (Fin n) (PairIdx n) ℂ) :
    (CarlemanIdx n N → ℂ) →ₗ[ℂ] (CarlemanIdx n N → ℂ) where
  toFun y
    | ⟨j, u⟩ =>
      ((kronF1 F1 (j.val + 1)).mulVec (carlemanBlockVec y j)) u +
        if h : j.val + 1 < N then
          (physicalKronF2 F2 (j.val + 1)).mulVec
            (carlemanBlockVec y ⟨j.val + 1, h⟩) u
        else 0
  map_add' y z := by
    have hblock (k : Fin N) : carlemanBlockVec (y + z) k =
        carlemanBlockVec y k + carlemanBlockVec z k := rfl
    funext a
    rcases a with ⟨j, u⟩
    by_cases hj : j.val + 1 < N <;>
      simp [hj, hblock, Matrix.mulVec_add, add_add_add_comm]
  map_smul' c y := by
    have hblock (k : Fin N) : carlemanBlockVec (c • y) k =
        c • carlemanBlockVec y k := rfl
    funext a
    rcases a with ⟨j, u⟩
    by_cases hj : j.val + 1 < N
    · simp [hj, hblock, Matrix.mulVec_smul, mul_add]
    · simp [hj, hblock, Matrix.mulVec_smul]

/-- The corrected finite Carleman matrix of Eq. (6), with both block rows of
Eq. (7) summed over every slot and with the active pair unconstrained. -/
def physicalCarlemanMat {n N : ℕ} (F1 : Matrix (Fin n) (Fin n) ℂ)
    (F2 : Matrix (Fin n) (PairIdx n) ℂ) :
    Matrix (CarlemanIdx n N) (CarlemanIdx n N) ℂ :=
  LinearMap.toMatrix' (physicalCarlemanLin F1 F2)

/-- The omitted off-diagonal action on the top tensor power is the forcing
of Eq. (5). Coordinates at every lower order have zero forcing. -/
def physicalForcing {n N : ℕ} (F2 : Matrix (Fin n) (PairIdx n) ℂ) (x : Vec n) :
    CarlemanIdx n N → ℂ
  | ⟨j, u⟩ => if j.val + 1 < N then 0 else
      (physicalKronF2 F2 (j.val + 1)).mulVec (tensorPower x (j.val + 2)) u

/-- The exact lift of the original quadratic trajectory satisfies the finite
corrected matrix ODE with precisely the top-order forcing, as in Eq. (5). -/
theorem carlemanLift_hasDerivAt {n N : ℕ} (F1 : Matrix (Fin n) (Fin n) ℂ)
    (F2 : Matrix (Fin n) (PairIdx n) ℂ) (x : ℝ → Vec n) (t : ℝ)
    (hx : HasDerivAt x (quadraticField F1 F2 (x t)) t) :
    HasDerivAt (fun s => carlemanInit (N := N) (x s))
      ((physicalCarlemanMat F1 F2).mulVec (carlemanInit (x t)) +
        physicalForcing F2 (x t)) t := by
  rw [physicalCarlemanMat, LinearMap.toMatrix'_mulVec]
  apply hasDerivAt_pi.mpr
  rintro ⟨j, u⟩
  have h := hasDerivAt_pi.mp (tensorPower_hasDerivAt (b := j.val + 1) F1 F2 x t hx) u
  have hblock (k : Fin N) :
      carlemanBlockVec (carlemanInit (x t)) k = tensorPower (x t) (k.val + 1) := rfl
  by_cases hj : j.val + 1 < N <;>
    simpa [physicalCarlemanLin, physicalForcing, hblock, carlemanInit, hj] using h

/-- Subtracting a truncated solution gives the forced error equation (18),
using the corrected matrix on the actual tensor lift. -/
theorem carlemanError_hasDerivAt {n N : ℕ} (F1 : Matrix (Fin n) (Fin n) ℂ)
    (F2 : Matrix (Fin n) (PairIdx n) ℂ) (x : ℝ → Vec n)
    (y : ℝ → CarlemanIdx n N → ℂ) (t : ℝ)
    (hx : HasDerivAt x (quadraticField F1 F2 (x t)) t)
    (hy : HasDerivAt y ((physicalCarlemanMat F1 F2).mulVec (y t)) t) :
    HasDerivAt (fun s => carlemanInit (x s) - y s)
      ((physicalCarlemanMat F1 F2).mulVec (carlemanInit (x t) - y t) +
        physicalForcing F2 (x t)) t := by
  apply hasDerivAt_pi.mpr
  intro a
  have h := HasDerivAt.sub (hasDerivAt_pi.mp (carlemanLift_hasDerivAt F1 F2 x t hx) a)
    (hasDerivAt_pi.mp hy a)
  have hfun : (fun s : ℝ => carlemanInit (x s) a) - (fun s => y s a) =
      (fun s => carlemanInit (x s) a - y s a) := rfl
  rw [hfun] at h
  simpa only [Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, add_sub_right_comm] using h

/-- The printed bounds in Eq. (7) omit the only slot at order one.
For the scalar field `x' = -x` at `x = 1`, the printed diagonal action
is zero and the original field in Eq. (4) is negative one. -/
theorem printedEqSeven_order_one :
    (∑ _i ∈ Finset.Icc (1 : ℕ) (1 - 1), (-1 : ℂ)) ≠
      quadraticField (fun (_ _ : Fin 1) => -1) 0 (fun _ => 1) 0 := by
  have hempty : Finset.Icc (1 : ℕ) (1 - 1) = ∅ :=
    Finset.Icc_eq_empty_of_lt (by decide)
  norm_num [hempty, quadraticField, Matrix.mulVec, dotProduct]

end Qatlib.Papers.CarlemanLin24.MainResults
