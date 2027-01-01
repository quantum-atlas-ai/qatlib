/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.TopCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The principal profile for any choice of marked vertex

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
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A single eigenvector meeting all the level, input, and entry
estimates on one graph. -/
def UniformTop (p : unitInterval) (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : EuclideanSpace ℂ V) (a t : ℝ) :=
  Aligned (free p G) (initial V) v a t (radius (Fintype.card V) p) ∧
    ∀ i, ‖v i - (ρ (Fintype.card V):ℂ)‖ ≤ 20*radius (Fintype.card V) p*ρ (Fintype.card V)

/-- The simultaneous profile holds with high probability without any
conditioning on a target. -/
theorem HighDegree.profile {f : ℕ → unitInterval} (h : HighDegree f) :
    Whp f (fun n G => ∃ v a t, UniformTop (f n) G v a t) := by
  apply (h.aligned.both h.typical).mono
  filter_upwards [depth_eventually,h.1,h.vanish.eventually_le_const
    (by norm_num : (0:ℝ)<1/8)] with n hk hd hl
  rintro G ⟨⟨v,a,t,hv⟩,hg⟩
  have he : Aligned (free (f n) G) (initial (Fin n)) v a t
      (radius (Fintype.card (Fin n)) (f n)) := by simpa using hv
  exact ⟨v,a,t,he,he.pointwise (by simpa) (by simpa) (by simpa) (by simpa using hl)⟩

/-- Relative error for every marked input to the spectral search lemma. -/
theorem UniformTop.entry (h : UniformTop p G v a t) (i : V) :
    |‖⟪v,ket i⟫_ℂ‖ - ρ (Fintype.card V)| ≤ 20*radius (Fintype.card V) p*ρ (Fintype.card V) := by
  have hh := (abs_norm_sub_norm_le _ _).trans (h.2 i)
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos hn)] at hh
  rw [← inner_conj_symm,read_ket,Complex.norm_conj]
  exact hh

/-- A quantified high probability estimate uniform in the vertex label.
It gives relative error after multiplication by √n. -/
theorem top_profile {f : ℕ → unitInterval} (h : PaperRange f) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      Whp f (fun n G => ∃ v a, Principal (free (f n) G) v a ∧
        ∀ i, ‖v i - (ρ n:ℂ)‖ ≤ δ n * ρ n) := by
  refine ⟨fun n => 20*radius n (f n),?_,?_⟩
  · simpa using h.high.radius_limit.const_mul 20
  apply h.high.profile.mono
  refine Eventually.of_forall fun n G hg => ?_
  obtain ⟨v,a,t,hv⟩ := hg
  exact ⟨v,a,hv.1.2.1,by simpa using hv.2⟩

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
