/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Networks.MpsAdaptation.MpsTransfer.TensorNetwork
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

/-!
# Boundary conventions for matrix product states and rectangular PEPS

The open and periodic MPS use the fixed-boundary and cyclic amplitudes of
`Qatlib.Concepts.MpsAdaptation.MpsTransfer.mpsAmplitude` and
`Qatlib.Concepts.MpsAdaptation.MpsTransfer.periodicMpsAmplitude`.
The rectangular PEPS sums only over actual nearest-neighbor edges. A missing neighbor pins
its port to the zeroth virtual basis vector. In particular there are no unused summation
variables on the last row or column that could contribute an extra power of the bond dimension.
-/

@[expose] public noncomputable section

namespace Qatlib.Concepts.TensorNetwork.TensorNetDefs

open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open scoped BigOperators Matrix.Norms.L2Operator

/-- For an open MPS with one site, both virtual ports are pinned to zero. -/
theorem open_mps_one_site {d D : ℕ} [NeZero D]
    (A : Fin 1 → Fin d → Matrix (Fin D) (Fin D) ℂ) (x : Fin 1 → Fin d) :
    mpsAmplitude A x = A 0 (x 0) 0 0 := by
  have : Unique (Fin (1 - 1) → Fin D) := inferInstanceAs (Unique (Fin 0 → Fin D))
  rw [mpsAmplitude, Fintype.sum_unique]
  simp [mpsLeftIdx, mpsRightIdx]

/-- A one-site periodic MPS is a single self-loop, so its contraction is the matrix trace. -/
theorem periodic_mps_one_site_trace {d D : ℕ} [NeZero D]
    (A : Fin 1 → Fin d → Matrix (Fin D) (Fin D) ℂ) (x : Fin 1 → Fin d) :
    periodicMpsAmplitude A x = Matrix.trace (A 0 (x 0)) := by
  rw [Qatlib.Concepts.MpsAdaptation.MpsTransfer.TensorNetwork.periodicMpsAmplitude_eq_trace]
  simp [Qatlib.Concepts.MpsAdaptation.MpsTransfer.TensorNetwork.perTransferProd,
    Qatlib.Concepts.MpsAdaptation.MpsTransfer.TensorNetwork.chainProd]

/-- Closing a product of two virtual matrices on one site gives an amplitude uniformly bounded
by an operator-norm bound for the first family times a trace-norm bound for the second. -/
theorem norm_periodic_mps_one_site_mul_le {d D : ℕ} [NeZero D]
    (A B : Fin d → Matrix (Fin D) (Fin D) ℂ) (a b : ℝ)
    (hA : ∀ y, ‖A y‖ ≤ a) (hB : ∀ y, (B y).traceNorm ≤ b) (x : Fin 1 → Fin d) :
    ‖periodicMpsAmplitude (fun _ y => A y * B y) x‖ ≤ a * b := by
  rw [periodic_mps_one_site_trace]
  have ha : 0 ≤ a := (norm_nonneg (A (x 0))).trans (hA (x 0))
  exact (Matrix.abs_trace_le_traceNorm _).trans
    ((Matrix.traceNorm_mul_le_opNorm_traceNorm _ _).trans
      (mul_le_mul (hA (x 0)) (hB (x 0)) (Matrix.traceNorm_nonneg _) ha))

/-- Local tensors on a rectangular lattice, with ports ordered up, down, right and left. -/
abbrev RectangularPEPS (rows cols d D : ℕ) :=
  Fin rows → Fin cols → Fin d → Fin D → Fin D → Fin D → Fin D → ℂ

/-- Virtual assignments to the vertical and horizontal edges of a rectangular lattice.
Each edge is indexed by its upper or left endpoint, respectively. -/
abbrev LatticeBonds (rows cols D : ℕ) :=
  ((Fin (rows - 1) → Fin cols → Fin D) × (Fin rows → Fin (cols - 1) → Fin D))

/-- The number of assignments is one factor of `D` for each actual lattice edge. -/
theorem card_lattice_bonds (rows cols D : ℕ) :
    Fintype.card (LatticeBonds rows cols D) =
      D ^ ((rows - 1) * cols + rows * (cols - 1)) := by
  simp only [LatticeBonds, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_mul,
    ← pow_add, Nat.mul_comm cols (rows - 1), Nat.mul_comm (cols - 1) rows]

/-- Evaluate one PEPS coefficient by contracting actual lattice bonds and pinning the four
outward-facing boundary ports to zero wherever the corresponding neighbor is missing. -/
def latticePepsAmplitude {rows cols d D : ℕ} [NeZero D]
    (T : RectangularPEPS rows cols d D) (x : Fin rows → Fin cols → Fin d) : ℂ :=
  ∑ bonds : LatticeBonds rows cols D, ∏ p : Fin rows × Fin cols,
    T p.1 p.2 (x p.1 p.2)
      (if h : 0 < (p.1 : ℕ) then bonds.1 ⟨(p.1 : ℕ) - 1, by
        have := p.1.isLt
        omega⟩ p.2 else 0)
      (if h : (p.1 : ℕ) < rows - 1 then bonds.1 ⟨p.1, h⟩ p.2 else 0)
      (if h : (p.2 : ℕ) < cols - 1 then bonds.2 p.1 ⟨p.2, h⟩ else 0)
      (if h : 0 < (p.2 : ℕ) then bonds.2 p.1 ⟨(p.2 : ℕ) - 1, by
        have := p.2.isLt
        omega⟩ else 0)

/-- With bond dimension one, the PEPS coefficients factor as a product of site coefficients. -/
theorem lattice_peps_product {rows cols d : ℕ}
    (T : RectangularPEPS rows cols d 1) (x : Fin rows → Fin cols → Fin d) :
    latticePepsAmplitude T x = ∏ p : Fin rows × Fin cols, T p.1 p.2 (x p.1 p.2) 0 0 0 0 := by
  have : Unique (LatticeBonds rows cols 1) :=
    ⟨⟨(fun _ _ => 0), (fun _ _ => 0)⟩, fun _ => Subsingleton.elim _ _⟩
  rw [latticePepsAmplitude, Fintype.sum_unique]
  refine Finset.prod_congr rfl fun p _ => ?_
  congr 1 <;> exact Subsingleton.elim _ _

/-- An empty rectangle has a unique configuration and the corresponding amplitude is one. -/
theorem lattice_peps_empty_rows {cols d D : ℕ} [NeZero D]
    (T : RectangularPEPS 0 cols d D) (x : Fin 0 → Fin cols → Fin d) :
    latticePepsAmplitude T x = 1 := by
  have : Unique (LatticeBonds 0 cols D) :=
    ⟨⟨(fun i => Fin.elim0 i), (fun i => Fin.elim0 i)⟩, fun _ =>
      Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)⟩
  rw [latticePepsAmplitude, Fintype.sum_unique]
  simp

/-- A single lattice edge gives exactly one bond sum, without a factor from unused
boundary indices. -/
theorem lattice_peps_one_by_two {d D : ℕ} [NeZero D]
    (T : RectangularPEPS 1 2 d D) (x : Fin 1 → Fin 2 → Fin d) :
    latticePepsAmplitude T x =
      ∑ b : Fin D, T 0 0 (x 0 0) 0 0 b 0 * T 0 1 (x 0 1) 0 0 0 b := by
  let e : LatticeBonds 1 2 D ≃ Fin D :=
    ⟨fun b => b.2 0 0, fun j => (fun i => Fin.elim0 i, fun _ _ => j),
      fun b => Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => funext fun j =>
        congrArg₂ b.2 (Fin.eq_zero i).symm (Fin.eq_zero (show Fin 1 from j)).symm), fun _ => rfl⟩
  unfold latticePepsAmplitude
  refine Fintype.sum_equiv e _ _ fun b => ?_
  rw [Fintype.prod_prod_type]
  simp [Fin.prod_univ_two, e]

/-- Split a padded PEPS bond table into actual edges and the unused final row and column. -/
private def splitPaddedBonds (r c D : ℕ) :
    (Fin (r + 1) × Fin (c + 1) → Fin D × Fin D) ≃
      LatticeBonds (r + 1) (c + 1) D × ((Fin (c + 1) → Fin D) × (Fin (r + 1) → Fin D)) where
  toFun f :=
    ((fun i j => (f (i.castSucc, j)).1, fun i j => (f (i, j.castSucc)).2),
      (fun j => (f (Fin.last r, j)).1, fun i => (f (i, Fin.last c)).2))
  invFun p x :=
    (Fin.lastCases (p.2.1 x.2) (fun i => p.1.1 i x.2) x.1,
      Fin.lastCases (p.2.2 x.1) (fun j => p.1.2 x.1 j) x.2)
  left_inv f := by
    funext x
    rcases x with ⟨i, j⟩
    apply Prod.ext
    · induction i using Fin.lastCases <;> simp
    · induction j using Fin.lastCases <;> simp
  right_inv p := by
    obtain ⟨⟨v, h⟩, ⟨vr, hc⟩⟩ := p
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last]

/-- The padded Public PEPS convention sums over one additional unused index per site in the
final row and column. Removing these indices divides out the displayed power of `D`.
The remaining amplitude contracts each actual lattice edge once. -/
theorem padded_peps_amplitude_eq {r c d D : ℕ} [NeZero D]
    (T : RectangularPEPS (r + 1) (c + 1) d D) (x : Fin (r + 1) → Fin (c + 1) → Fin d) :
    pepsAmplitude T x =
      (D : ℂ) ^ (r + 1 + (c + 1)) * latticePepsAmplitude T x := by
  classical
  let e := splitPaddedBonds r c D
  let f (bonds : LatticeBonds (r + 1) (c + 1) D) (p : Fin (r + 1) × Fin (c + 1)) :=
    T p.1 p.2 (x p.1 p.2)
      (if h : 0 < (p.1 : ℕ) then bonds.1 ⟨(p.1 : ℕ) - 1, by omega⟩ p.2 else 0)
      (if h : (p.1 : ℕ) < r then bonds.1 ⟨p.1, h⟩ p.2 else 0)
      (if h : (p.2 : ℕ) < c then bonds.2 p.1 ⟨p.2, h⟩ else 0)
      (if h : 0 < (p.2 : ℕ) then bonds.2 p.1 ⟨(p.2 : ℕ) - 1, by omega⟩ else 0)
  unfold pepsAmplitude
  rw [Fintype.sum_equiv e _ (fun b => ∏ p, f b.1 p)]
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    rw [← Finset.mul_sum]
    simp only [← pow_add, add_comm (c + 1) (r + 1)]
    rfl
  · intro a
    refine Finset.prod_congr rfl fun p _ => ?_
    dsimp [f, e, splitPaddedBonds]
    have hr : (p.1 : ℕ) < r + 1 := p.1.isLt
    have hc : (p.2 : ℕ) < c + 1 := p.2.isLt
    have hu : ¬(p.1 : ℕ) = 0 ↔ 0 < (p.1 : ℕ) := by omega
    have hl : ¬(p.2 : ℕ) = 0 ↔ 0 < (p.2 : ℕ) := by omega
    have hd : ¬(p.1 : ℕ) + 1 = r + 1 ↔ (p.1 : ℕ) < r := by omega
    have hq : ¬(p.2 : ℕ) + 1 = c + 1 ↔ (p.2 : ℕ) < c := by omega
    congr 1
    · by_cases h : (p.1 : ℕ) = 0
      · simp [h]
      · rw [ite_eq_right h, dite_eq_left (hu.mp h)]
    · by_cases h : (p.1 : ℕ) + 1 = r + 1
      · rw [ite_eq_left h, ite_eq_right (fun hlt => hd.mpr hlt h)]
      · rw [ite_eq_right h, ite_eq_left (hd.mp h)]
    · by_cases h : (p.2 : ℕ) + 1 = c + 1
      · rw [ite_eq_left h, ite_eq_right (fun hlt => hq.mpr hlt h)]
      · rw [ite_eq_right h, ite_eq_left (hq.mp h)]
    · by_cases h : (p.2 : ℕ) = 0
      · simp [h]
      · rw [ite_eq_right h, dite_eq_left (hl.mp h)]

/-- The exact lattice amplitude is the finite graph contraction divided by the factor
introduced by padding the final row and column in the graph representation. -/
theorem lattice_peps_eq_graph_contract {r c d D : ℕ} [NeZero D]
    (T : RectangularPEPS (r + 1) (c + 1) d D) (x : Fin (r + 1) → Fin (c + 1) → Fin d) :
    let N := Qatlib.Concepts.TensorNetwork.GaugeInvariance.pepsNet (r + 1) (c + 1) d D T
    latticePepsAmplitude T x =
      netContract N (Qatlib.Concepts.TensorNetwork.GaugeInvariance.pepsEnc (r + 1) (c + 1) d D T x) /
        (D : ℂ) ^ (r + 1 + (c + 1)) := by
  dsimp only
  apply (eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne D)))).2
  rw [Qatlib.Concepts.TensorNetwork.GaugeInvariance.netContract_pepsNet_eq,
    padded_peps_amplitude_eq, mul_comm]

end Qatlib.Concepts.TensorNetwork.TensorNetDefs
