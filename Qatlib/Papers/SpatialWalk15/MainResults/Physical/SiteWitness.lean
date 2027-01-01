/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.HeavyInterval
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SliceBounds
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.LightSites
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A local spectral witness at a successful target

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k : V} {n m : ℕ}
variable {H A B : Matrix V V ℂ} {x y z s w u v : EuclideanSpace ℂ V}
variable {a b c d t r p q T C K L M R ε δ η σ Δ : ℝ}
open intervalIntegral
variable {E f : V → ℝ} {S D : Finset V}


/-- Unit-bounded approximate eigenvector at a specified energy. -/
def Mode (H : Matrix V V ℂ) (a σ : ℝ) (y : EuclideanSpace ℂ V) :=
  ‖y‖ ≤ 1 ∧ ‖op (shifted H a) y‖ ≤ σ

/-- The marked Hamiltonian has an approximate eigenvector with a
large real coordinate at the marked site itself. -/
def Localized (H : Matrix V V ℂ) (i : V) (a σ q : ℝ) :=
  ∃ z : EuclideanSpace ℂ V, Mode (H-mark i) a σ z ∧ q ≤ (z i).re

/-- The same energy also supports a vector overlapping either the
common input or the free terminal state. -/
def Coherent (H : Matrix V V ℂ) (s : EuclideanSpace ℂ V) (i : V) (T a σ q : ℝ) :=
  ∃ y : EuclideanSpace ℂ V, Mode (H-mark i) a σ y ∧
    (q ≤ ‖⟪y,s⟫_ℂ‖ ∨ q ≤ ‖⟪y,walk H T s⟫_ℂ‖)

/-- Marked evolution preserves the weight and the energy residual.
Both signs of time are allowed. -/
theorem Mode.evolve (h : Mode H a σ y) (hh : H.IsHermitian) (t : ℝ) :
    Mode H a σ (walk H t y) :=
  ⟨(walk_norm hh t y).trans_le h.1,(conserved hh a t y).trans_le h.2⟩

/-- A spectral slice concentrated in a small interval and producing
measurable amplitude change supplies both witnesses. -/
theorem slice_witness (hh : H.IsHermitian) (hs : ‖s‖ = 1) (i : V)
    (hσ : 0 < σ) (hq : 0 < q)
    (he : ∀ j ∈ S, |a-(hh.sub (mark_hermitian i)).eigenvalues j| ≤ σ)
    (hc : 2*q ≤ ‖changeAt H i s (slice (hh.sub (mark_hermitian i)) (ket i) S) T‖) :
    Localized H i a σ (q^2) ∧ Coherent H s i T a σ q := by
  let ha := hh.sub (mark_hermitian i)
  let z := slice ha (ket i) S
  have hz : Mode (H-mark i) a σ z :=
    ⟨slice_le _ (ket_norm i) S,(slice_residual ha _ hσ.le he).trans
      (mul_le_of_le_one_right hσ.le (slice_le _ (ket_norm i) S))⟩
  have ht : 2*q ≤ ‖⟪z,walk (H-mark i) T s⟫_ℂ‖ + ‖⟪z,walk H T s⟫_ℂ‖ := by
    rw [changeAt,inner_sub_right] at hc
    exact hc.trans (norm_sub_le _ _)
  constructor
  · have h₁ := norm_inner_le_norm (𝕜 := ℂ) z (walk (H-mark i) T s)
    have h₂ := norm_inner_le_norm (𝕜 := ℂ) z (walk H T s)
    rw [walk_norm ha,hs,mul_one] at h₁
    rw [walk_norm hh,hs,mul_one] at h₂
    have hv : q ≤ ‖z‖ := by linarith
    refine ⟨z,hz,?_⟩
    have hr : z i = ((‖z‖^2:ℝ):ℂ) := by rw [← read_ket]; exact slice_source ha _ _
    rw [hr,Complex.ofReal_re]
    exact pow_le_pow_left₀ hq.le hv _
  by_cases hu : q ≤ ‖⟪z,walk H T s⟫_ℂ‖
  · exact ⟨z,hz,Or.inr hu⟩
  refine ⟨walk (H-mark i) (-T) z,hz.evolve ha _,Or.inl ?_⟩
  rw [← backwards ha]
  linarith

/-- A large amplitude change on a site of low free occupation forces
a common energy for the two local tests. -/
theorem site_witness (hh : H.IsHermitian) (hs : ‖s‖ = 1) (ht : 0 ≤ T) (he : 0 < ε)
    (hp : 0 < p) (hσ : 0 < σ) (hr : 0 < r)
    (hd : p^2*L + (T*r+2/σ) ≤ 2*p*(ε/4))
    (hl : occupation H s i T ≤ L) (hc : ε/2 ≤ ‖changeAt H i s (ket i) T‖) :
    ∃ a, Localized H i a σ ((ε/16*r)^2) ∧ Coherent H s i T a σ (ε/16*r) := by
  let ha := hh.sub (mark_hermitian i)
  let J := fun S => changeAt H i s (slice ha (ket i) S) T
  have hu (S) (hf : Diffuse ha.eigenvalues (weights ha (ket i)) S σ r) :
      ‖J S‖ ≤ ε/4 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*p)
    exact (diffuse_change hh i ht hp.le hσ hr.le hf).trans
      ((add_le_add (mul_le_mul_of_nonneg_left hl (sq_nonneg p)) le_rfl).trans hd)
  have hj : ε/2 ≤ ‖J Finset.univ‖ := by unfold J; rwa [slice_all]
  obtain ⟨a,D,hD,hv⟩ := extract_interval _ _ J
    (fun _ _ h => change_add ha h H i (ket i) s T) (fun _ => sq_nonneg _)
    (weights_le ha (ket_norm i) _) he hj hu
  exact ⟨a,slice_witness hh hs i hσ (by positivity) hD
    ((le_of_eq (by ring : 2*(ε/16*r) = ε/8*r)).trans hv.le)⟩

end Common

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
