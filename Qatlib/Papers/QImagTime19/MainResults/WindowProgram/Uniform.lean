/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.WindowProgram.Costs

@[expose] public section

/-!
# Prefix tables and locality bounds for the physical pulse program
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.WindowProgram

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep (Clustering)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence colors)
open Qatlib.Papers.QImagTime19.MainResults.LayerGrowth (width)
open Qatlib.Papers.QImagTime19.MainResults.LayerGeometry
open Qatlib.Papers.QImagTime19.MainResults.ReadoutCone
open Qatlib.Papers.QImagTime19.MainResults.ReadoutStep (factor factor_pos)
open Qatlib.Papers.QImagTime19.MainResults.LatticeKernel (mass mass_pos)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)

variable {N d m n k r w s b L : ℕ} {C v ε τ : ℝ}
  {p : Fin N ↪ (Fin d → ℤ)} {ψ : State (Bits N)}

variable [NeZero m] {F : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ}

open Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination (Run)
open Qatlib.Papers.QImagTime19.MainResults.Resource.AssembleFit (product product_value product_work)
open Qatlib.Papers.QImagTime19.MainResults.WindowData (Space transition)
open Qatlib.Papers.QImagTime19.MainResults.WindowWork (domain matrixCost)
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (Filters embedded filterTable tensor_unit embedded_support embedded_norm)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor)

variable {S T : Finset (Fin N)} {a : Fin N → State Bool} {A : Filters F}
    {q l : ℕ} {β : ℝ}

omit [NeZero m] in
theorem permuted (hF : Incidence F r) (π : Equiv.Perm (Fin m)) : Incidence (F ∘ π) r := by
  intro x
  refine le_trans ?_ (hF x)
  apply card_le_card_of_injOn π
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  exact π.injective.injOn

omit [NeZero m] in
theorem time_step (hn : 0 < n) (hk : 0 < k) (hr : 0 < r) (ht : 192*k*r*|β| ≤ 1) :
    |β/n| ≤ 1/2 := by
  have h : 1 ≤ ((k*(n*r):ℕ):ℝ) := by exact_mod_cast (show 0 < k*(n*r) by positivity)
  linarith only [FilterWindow.physical_time hn ht,mul_le_mul_of_nonneg_right h (abs_nonneg (β/n))]

/-- The finite-window input algorithm supplies the guarantee required
by the perturbation theorem at each chronological position. -/
theorem table_bound (hn : 0 < n) (hk : 0 < k) (hr : 0 < r) (ht : 192*k*r*|β| ≤ 1)
    (hF : Incidence F r) (he : ∀ i, (F i).Nonempty)
    (hf : ∀ i, (F i).card ≤ k) (hd : ∀ i, Diameter p (F i) w)
    (hA : ∀ i, ‖A i‖ ≤ 1) (ha : ∀ i, ‖a i‖ = 1)
    (hq : ∀ t < n*m, (gates p F v t).card ≤ q) (l : ℕ) :
    let T := gates p F v
    let K := filterTable A (β/n)
    ∀ t < n*m, traceDist (data p T q w l a K t)
      (marginal (T t) (trotterSeq (embedded A) (β/n) (tensor a) t)) ≤ 1 / 2 ^ l := by
  intro T K t h
  exact (WindowWork.accuracy hn hk hr ht hF h.le he hf hd hA ha (hq t h) l).2.2

theorem local_pulse (hv : 0 ≤ v) (A : Filters F) (τ : ℝ) (a : Fin N → State Bool)
    (p : Fin N ↪ (Fin d → ℤ)) (q w l t : ℕ) :
    LocalUnitary (splitSites (gates p F v t)) (controller p v q w l a (filterTable A τ) t) := by
  rw [controller_eq hv]
  exact (LocalSolver.update_local _ _ _ _).1

theorem gate_size (hf : ∀ i, (F i).card ≤ k)
    (p : Fin N ↪ (Fin d → ℤ)) (v : ℝ) (t : ℕ) :
    (gates p F v t).card ≤ k*(2*⌊v⌋₊+1)^d :=
  (neighborhood_card _ _ _).trans (Nat.mul_le_mul_right _ (hf _))

end Qatlib.Papers.QImagTime19.MainResults.WindowProgram
