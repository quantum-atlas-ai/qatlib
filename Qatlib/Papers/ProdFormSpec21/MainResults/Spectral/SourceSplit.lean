/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Output
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Constructing the physical orthogonal state in Corollary 1
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
open Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.QueryWordCore.Circuit

/-- An exact decomposition in the same notation as (2).
The extra vector comes with a separate normalization test. -/
def Split (v w z : QState (Fin D)) :=
  Inner v z = 0 ∧ w =
    (Real.sqrt (1 - fidelityDefect v w):ℂ) • (phase (phaseDefect v w) • v) +
    (Real.sqrt (fidelityDefect v w):ℂ) • z

/-- The physical decomposition is constructed from the actual
overlap. Any available orthogonal vector resolves the zero-loss
case and a positive loss automatically gives a unit direction. -/
theorem split_of_normalized {v w : QState (Fin D)}
    (hv : Normalized v) (hw : Normalized w) (ho : ⟪toEuclidean_fromVec v,z⟫_ℂ = 0) :
    ∃ p : QState (Fin D), Split v w p ∧
      ((0 < fidelityDefect v w ∨ ‖z‖ = 1) → Normalized p) := by
  have hu := (normalized_iff_norm_toEuclidean_fromVec _).mp hv
  have ht := (normalized_iff_norm_toEuclidean_fromVec _).mp hw
  let p := direction (toEuclidean_fromVec v) (toEuclidean_fromVec w) z
  refine ⟨p.ofLp,⟨?_,?_⟩,?_⟩
  · rw [← inner_euclidean_fromVec]
    exact direction_orthogonal hu ho _
  · rw [fidelityDefect,phaseDefect,← inner_euclidean_fromVec]
    exact congrArg WithLp.ofLp (decompose hu ht z)
  intro h
  apply (normalized_iff_norm_toEuclidean_fromVec _).mpr
  rcases h with h|h
  · rw [fidelityDefect,← inner_euclidean_fromVec] at h
    exact positive_direction hu ht h z
  exact direction_norm h _ _

/-- The decomposition for any finite dimension. A unit
orthogonal direction is required whenever its coefficient
is nonzero, including full loss of the initial component. -/
theorem physical_split (hl : ∀ i, (layers i).IsHermitian)
    (he : Energies (∑ i, layers i) e u) (ht : 0 < t) (hb : t*‖∑ i, layers i‖ ≤ 1)
    (hg : 0 < gap) (hs : EnergyGap u {i} gap) (L : ℕ) :
    let v := reference layers t L (e i)
    let w := digital layers t L (e i)
    ∃ p : QState (Fin D), Split v w p ∧ (0 < fidelityDefect v w → Normalized p) := by
  obtain ⟨hv,hw,_⟩ := physical_defects hl he ht hb hg hs L
  obtain ⟨p,hp,hn⟩ := split_of_normalized hv hw (z := 0) (inner_zero_right _)
  exact ⟨p,hp,fun hh => hn (.inl hh)⟩

/-- In dimension at least two a second basis direction gives
a normalized fallback. The decomposition then has a normalized
orthogonal state even at zero loss, exactly as in Corollary 1. -/
theorem unit_split [Nontrivial (Fin D)] (hl : ∀ i, (layers i).IsHermitian)
    (he : Energies (∑ i, layers i) e u) (ht : 0 < t) (hb : t*‖∑ i, layers i‖ ≤ 1)
    (hg : 0 < gap) (hs : EnergyGap u {i} gap) (L : ℕ) :
    let v := reference layers t L (e i)
    let w := digital layers t L (e i)
    ∃ p : QState (Fin D), Split v w p ∧ Normalized p := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨hv,hw,_⟩ := physical_defects hl he ht hb hg hs L
  have ho : ⟪toEuclidean_fromVec (reference layers t L (e i)),e j⟫_ℂ = 0 := by
    rw [reference_eq,eigenphase (he i),inner_smul_left,e.inner_eq_zero hj.symm,mul_zero]
  obtain ⟨p,hp,hn⟩ := split_of_normalized hv hw ho
  exact ⟨p,hp,hn (.inr (e.orthonormal.1 j))⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
