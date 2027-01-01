/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Commuting
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Compression
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Columns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Leakage with a phase gap and an actual one-step approximation
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped InnerProductSpace
variable {u v w z : EuclideanSpace ℂ ι} {a b c : ℂ}
variable {e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)} {i j : ι} {J K : Finset ι}


/-- Separation of one set of spectral labels from every
other label, including labels on both sides. -/
def Separated (d : ι → ℂ) (J : Finset ι) (gap : ℝ) :=
  ∀ j ∈ J, ∀ i ∉ J, gap ≤ ‖d i-d j‖

/-- The full off-diagonal transition block remains small
for all repetitions of the same unitary approximant. -/
theorem Diagonalizes.transition {d : ι → ℂ} (h : Diagonalizes U e d)
    (hg : 0 < gap) (hs : Separated d J gap)
    (hw : W ∈ unitaryGroup ι ℂ) (L : ℕ) :
    ‖(1-region e J) * W^L * region e J‖^2 ≤
      (J.card:ℝ)*(2*‖U-W‖/gap)^2 := by
  refine columns_sq (by positivity) (fun i hi => ?_)
  rw [← region_complement,act_mul]
  exact h.evolved hg (fun j hj => hs i hi j (Finset.mem_compl.mp hj)) hw
    (e.orthonormal.1 i) (h i) L

/-- Theorem 1 for any finite normal reference and any unitary
approximation to one step. The estimate uses the actual mixed
state and the one-step phase separation. No effective Hamiltonian
or effective spectral projection is assumed. -/
theorem Diagonalizes.leakage {d : ι → ℂ} (h : Diagonalizes U e d)
    (hg : 0 < gap) (hs : Separated d J gap)
    (hw : W ∈ unitaryGroup ι ℂ) (hρ : Density ρ)
    (hP : trace (ρ*region e J) = 1) (L : ℕ) :
    1 - (trace (W^L*ρ*(W^L)ᴴ*region e J)).re ≤
      (J.card:ℝ)*(2*‖U-W‖/gap)^2 :=
  (transition_bound hρ (region_projector _ _) hP (step_power hw L).1).trans
    (h.transition hg hs hw L)

/-- The energy perturbation of each vector in a separated region
controls the norm of the corresponding block of a perturbed
spectral projection. -/
theorem region_transfer {d r : ι → ℂ} (ha : Diagonalizes A e d)
    (hb : Diagonalizes B f r) (hg : 0 < gap)
    (hs : ∀ j ∈ J, ∀ i ∉ K, gap ≤ ‖r i-d j‖) :
    ‖(1-region f K) * region e J‖^2 ≤ (J.card:ℝ)*(‖A-B‖/gap)^2 := by
  refine columns_sq (by positivity) (fun i hi => ?_)
  rw [← region_complement,norm_sub_rev A]
  exact hb.transfer hg (fun j hj => hs i hi j (Finset.mem_compl.mp hj))
    (e.orthonormal.1 i) (ha i)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
