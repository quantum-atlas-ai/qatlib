/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.EndpointVariation
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SmoothTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The full relative, spectral and smoothness conditions at a specified mesh
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Set Filter
open scoped Topology
variable {K K₁ K₂ P₁ R₁ A₁ U₁ : ℝ → Matrix (Fin D) (Fin D) ℂ} {η : ℝ → ℝ}


/-- The physical hypotheses for the projector comparison at a given
duration and mesh. Both propagation equations, the two relative
conditions, the matching of the endpoint levels and both smooth
gaps refer to the actual ordered sweeps. The unsplit continuous
propagator is an argument independent of the mesh. -/
def AdiabaticConditions (hf : F.IsHermitian) (hg : G.IsHermitian)
    (U : ℝ → Matrix (Fin D) (Fin D) ℂ) (t : ℝ) (M : ℕ) (i : Fin D) (gap : ℝ) :=
  0 < t ∧ 0 < M ∧ 0 < gap ∧ gap ≤ ‖F-G‖ ∧
  (‖F‖+3*‖F-G‖/2)*t < (M:ℝ)/4 ∧
  SmoothGap (drive_hermitian hf hg) i (fun _ => G-F) (fun _ => 0) (fun _ => gap) ∧
  Propagates (drive F G) U t ∧
  RelativeControl (U 1) (idealSweep F G t M) (level hf i) (level hg i) M ∧
  ∃ (K V : ℝ → Matrix (Fin D) (Fin D) ℂ) (hk : ∀ s, (K s).IsHermitian),
    EffectivePath F G (t/M) K ∧
    SmoothGap hk i (deriv K) (deriv (deriv K)) (fun _ => gap) ∧
    line hk i 0 = level hf i ∧ line hk i 1 = level hg i ∧
    Propagates K V t ∧ sampled K t M = splitSweep F G t M ∧
    RelativeControl (V 1) (splitSweep F G t M) (level hf i) (level hg i) M

/-- The sample-duration cutoff follows from the norm budget
for both endpoints and the short fixed physical time. -/
theorem contraction_cutoff (ha : ‖F‖ ≤ 1) (hb : ‖G‖ ≤ 1)
    (ht : 0 < t) (h' : t ≤ 1/256) (hm : 0 < M) :
    (‖F‖+3*‖F-G‖/2)*t < (M:ℝ)/4 := by
  have hh : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hd := (norm_sub_le F G).trans (add_le_add ha hb)
  linarith only [hh,h',mul_le_mul_of_nonneg_right hd ht.le,
    mul_le_mul_of_nonneg_right ha ht.le]

/-- If the actual affine path has a gap at least twice the
chosen lower bound, the principal path has the requested gap
as soon as the sample step is sufficiently short. -/
theorem transfer_drive_gap (hf : F.IsHermitian) (hg : G.IsHermitian)
    (ha : ‖F‖ ≤ 1) (hb : ‖G‖ ≤ 1) (hδ : 0 < δ)
    (h' : δ ≤ 1/256) (hs : s ∈ Icc (0:ℝ) 1) (hd : 12*δ ≤ gap)
    (he : Effective (pulse F G δ (δ*s)) H δ)
    (hx : EnergyGap (drive_hermitian hf hg s).eigenvalues {i} (2*gap)) :
    EnergyGap he.1.eigenvalues {i} gap := by
  have h₀ := (short_effective hf hg ha hb hδ h' hs.1 hs.2 he).2
  let h := drive_hermitian hf hg s
  intro j hj k hk
  have hh := hx j hj k hk
  have hu := ordered_label he.1 h j
  have hv := ordered_label he.1 h k
  have hw := abs_sub_le (h.eigenvalues k) (he.1.eigenvalues k) (h.eigenvalues j)
  rw [abs_sub_comm (h.eigenvalues k) (he.1.eigenvalues k)] at hw
  linarith only [h₀,hd,hu,hv,hw,hh,abs_sub_le (he.1.eigenvalues k)
    (he.1.eigenvalues j) (h.eigenvalues j)]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
