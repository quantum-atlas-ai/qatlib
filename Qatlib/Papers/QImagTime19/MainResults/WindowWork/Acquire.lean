/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.WindowWork.Matrix
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Trace-norm and operation counts for input-only local tomography
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.WindowWork

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.FilterSupport (Op)
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (Filters endpoint endpoint_zero endpoint_succ pairSum pairSum_eq
   embedded filterTable embedded_filter sequence normalized_readout tensor_unit)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor tensor_amp)
open Qatlib.Papers.QImagTime19.MainResults.Resource.PauliTable
  (Label test moments on_state)

open Resource.DenseElimination
open Qatlib.Papers.QImagTime19.MainResults.Resource
open Qatlib.Papers.QImagTime19.MainResults.WindowData (Space place seed transitions)

variable {N d m n k r w L v : ℕ} {S T : Finset (Fin N)}
    {F : Fin m → Finset (Fin N)} {a : Fin N → State Bool} {τ β : ℝ}
    {p : Fin N ↪ (Fin d → ℤ)}

variable [NeZero m]

open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.Resource.PauliTable (entries recovery)
open Qatlib.Papers.QImagTime19.MainResults.LayerGeometry (Diameter)
open Qatlib.Papers.QImagTime19.MainResults.CutContraction (embedded_norm embedded_support)

variable {q l t : ℕ}

/-- A finite bound on the number of physical qubits retained while
computing a q-site test to l binary digits of trace error. -/
def domain (q w d l : ℕ) := q*(2*((q+1+l)*w)+1)^d

def region (p : Fin N ↪ (Fin d → ℤ)) (S : Finset (Fin N)) (q w l : ℕ) :=
  FilterWindow.block p S (q+1+l) w

omit [NeZero m] in
theorem region_contains (p : Fin N ↪ (Fin d → ℤ)) (S : Finset (Fin N)) (q w l : ℕ) :
    S ⊆ region p S q w l :=
  subset_neighborhood p S (Nat.cast_nonneg _)

omit [NeZero m] in
theorem region_size (hq : S.card ≤ q) (p : Fin N ↪ (Fin d → ℤ)) (w l : ℕ) :
    (region p S q w l).card ≤ domain q w d l :=
  (FilterWindow.volume p S _ _).trans (Nat.mul_le_mul_right _ hq)

/-- No full-register states or intermediate moment tables occur in
the input. The same original local filter blocks are used at every
prefix and in every choice of the observed set S. -/
def acquire (p : Fin N ↪ (Fin d → ℤ)) (S : Finset (Fin N)) (q w l : ℕ)
    (a : Fin N → State Bool) (A : Filters F) (τ : ℝ) (L : ℕ) :=
  matrix a (filterTable A τ) L (region_contains p S q w l)

theorem acquire_work (he : ∀ i, (F i).Nonempty) (hr : Incidence F r) (hL : L ≤ n*m)
    (p : Fin N ↪ (Fin d → ℤ)) (A : Filters F) (a : Fin N → State Bool) (τ : ℝ)
    (hq : S.card ≤ q) (w l : ℕ) :
    (acquire p S q w l a A τ L).work ≤ matrixCost (domain q w d l) q n r :=
  (matrix_work he hr hL a _ (region_contains p S q w l)).trans
    (matrix_mono (region_size hq p w l) hq n r)

omit [NeZero m] in
theorem reverse (X Y : Matrix (Space S) (Space S) ℂ) : traceDist X Y = traceDist Y X := by
  rw [traceDist,traceDist,RegisterAlignment.same_norm,RegisterAlignment.same_norm,
    ←neg_sub,←neg_one_smul ℂ,Matrix.traceNorm_smul]
  simp

/-- A simultaneous arithmetic and physical certificate. The estimated
matrix is a genuine density matrix obtained by evolving the truncated
Hamiltonian. No spatial cut-width bound occurs in the work estimate. -/
theorem accuracy (hn : 0 < n) (hk : 0 < k) (hr : 0 < r) (ht : 192*k*r*|β| ≤ 1)
    (hF : Incidence F r) (hL : L ≤ n*m) (he : ∀ i, (F i).Nonempty)
    (hf : ∀ i, (F i).card ≤ k) (hd : ∀ i, Diameter p (F i) w)
    {A : Filters F} (hA : ∀ i, ‖A i‖ ≤ 1) (ha : ∀ i, ‖a i‖ = 1)
    (hq : S.card ≤ q) (l : ℕ) :
    let out := acquire p S q w l a A (β/n) L
    let H := embedded A
    let ψ := tensor a
    out.work ≤ matrixCost (domain q w d l) q n r ∧
    out.value = marginal S (trotterSeq (FilterWindow.restrict F (region p S q w l) H)
      (β/n) ψ L) ∧
    traceDist out.value (marginal S (trotterSeq H (β/n) ψ L)) ≤ 1/2^l := by
  intro out H ψ
  have hv := matrix_value ha A (β/n) L (region_contains p S q w l)
  have hp : ProductClustering.Product ψ := ⟨fun i => amp (a i),fun _ => rfl⟩
  refine ⟨acquire_work he hF hL p A a (β/n) hq w l,hv,?_⟩
  unfold out acquire
  rw [hv,reverse]
  exact (FilterWindow.window hn hk hr ht hF hL hf hd (embedded_support A) (embedded_norm hA)
    (tensor_unit ha) hp hq l).2.2

end Qatlib.Papers.QImagTime19.MainResults.WindowWork
