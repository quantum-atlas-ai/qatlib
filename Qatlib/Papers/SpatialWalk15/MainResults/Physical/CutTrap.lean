/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CutTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Evolution with a residual adjacency in equation 5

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

variable {l i j : V} {D : Finset V}

variable {q r₁ : ℝ}

/-- For the primed walk the sender remains within the stated distance
of a phase multiple of itself. -/
theorem Aligned.trapped (h : Aligned H (initial V) v a q b) (hb : b ≤ c)
    (hr : ρ (Fintype.card V) ≤ c) (hi : i ≠ j) (hn : 2 < Fintype.card V)
    (hz : H i i = 0) (he : H j i = 0) (ht : 0 ≤ t) :
    ‖walk (primedWalk H v a i j) t (ket i) - phase (-1) t • ket i‖ ≤
      20*c+280*t*c^2 := by
  have hu := trial_close h.cut (ket_norm i)
  have hv := h.cut_test hb hr hi hn hz he
  have hh := primed_hermitian h.1.1 v a i j
  have hd := approximate hh ht hv
  have hm := norm_sub_le_norm_sub_add_norm_sub
    (walk (primedWalk H v a i j) t (trial (cutTop H v a) (ket i)))
    (phase (-1) t • trial (cutTop H v a) (ket i)) (phase (-1) t • ket i)
  rw [← smul_sub,phase_action] at hm
  have hn' := hm.trans (add_le_add hd hu)
  rw [norm_sub_rev] at hu
  exact (propagate hh t hu hn').trans (by linarith)

/-- Failure of transfer through the primed walk applies on every
bounded square-root window in the dense regime, including the proposed
peak time. The eigenprojector in equation 50 is that of the sampled graph. -/
theorem equation_five {f : ℕ → unitInterval} (h : DenseRange f) (T : ℝ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      Whp f (fun n G => ∃ v a, Principal (free (f n) G) v a ∧
        ∀ i j, i ≠ j → ¬ G.Adj i j → ∀ t : ℝ, 0 ≤ t → t ≤ T*Real.sqrt n →
          ‖walk (primedWalk (free (f n) G) v a i j) t (ket i) j‖^2 ≤ e n) := by
  refine ⟨fun n => communicationError n (f n) T ^ 2,?_,h.high.aligned.mono ?_⟩
  · simpa using (h.communication T).pow 2
  filter_upwards [eventually_gt_atTop 2] with n hn
  rintro G ⟨v,a,q,hg⟩
  refine ⟨v,a,hg.2.1,?_⟩
  intro i j hi he t ht hu
  have hp : 0 < n := by omega
  have hz : free (f n) G i i = 0 := (graph_support G _).diagonal _
  have hf : free (f n) G j i = 0 := graph_support G _ _ _ (fun e => he e.symm)
  have hm := hg.trapped (radius_le hp (f n)) (by rw [Fintype.card_fin]; exact rho_le_size _ _)
    hi (by rwa [Fintype.card_fin]) hz hf ht
  have hx := (vertex_error _ _ j).trans hm
  rw [PiLp.smul_apply,ket_at,ite_eq_right hi.symm,smul_zero,sub_zero] at hx
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine hx.trans (le_trans ?_ (communication_window hp (f n) ht hu).2)
  unfold allowance
  linarith [size_pos hp (f n),mul_nonneg ht (sq_nonneg (sizeError n (f n)))]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
