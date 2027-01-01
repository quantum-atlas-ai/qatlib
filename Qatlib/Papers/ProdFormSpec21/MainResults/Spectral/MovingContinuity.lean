/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.MovingLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Continuity of the moving projector and resolvent at an isolated level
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


/-- A simple energy level remains separated in a
neighborhood, with at least half the original gap. -/
theorem nearby_line (hk : ∀ s, (K s).IsHermitian)
    (_hg : 0 < g) (hs : EnergyGap (hk s).eigenvalues {i} g)
    (hd : ‖K t-K s‖ < g/4) : EnergyGap (hk t).eigenvalues {i} (g/2) := by
  intro j hj k hkj
  have h := hs j hj k hkj
  have h₁ := ordered_label (hk t) (hk s) k
  have h₂ := ordered_label (hk t) (hk s) j
  have hw := abs_sub_le ((hk s).eigenvalues k) ((hk t).eigenvalues k) ((hk s).eigenvalues j)
  rw [abs_sub_comm ((hk s).eigenvalues k) ((hk t).eigenvalues k)] at hw
  linarith only [hd,h₁,h₂,h,hw,
    abs_sub_le ((hk t).eigenvalues k) ((hk t).eigenvalues j) ((hk s).eigenvalues j)]

/-- The projection and resolvent have pointwise variation
bounds in terms of the Hamiltonian increment. -/
theorem nearby_data (hk : ∀ s, (K s).IsHermitian)
    (hg : 0 < g) (hs : EnergyGap (hk s).eigenvalues {i} g)
    (hd : ‖K t-K s‖ < g/4) :
    ‖line hk i t-line hk i s‖ ≤ 4*(‖K t-K s‖/(g/2)) ∧
    ‖resolvent hk i t-resolvent hk i s‖ ≤ 10*(‖K t-K s‖/(g/2))/(g/2) := by
  have h₁ := line_data hk (half_pos hg) (nearby_line hk hg hs hd)
  have h₂ := line_data hk (half_pos hg)
    (nearby_line hk hg hs (t := s) (by rw [sub_self,norm_zero];positivity))
  have h₃ := (shifted_difference hk i s t).trans_eq
    (show 2*‖K t-K s‖ = 2*(g/2)*(‖K t-K s‖/(g/2)) by field_simp)
  exact ⟨projection_step h₁ h₂ (half_pos hg) h₃,resolvent_step h₁ h₂ (half_pos hg) h₃⟩

/-- Both spectral objects are continuous wherever the
Hamiltonian is continuous and the level is isolated. -/
theorem line_continuity (hk : ∀ s, (K s).IsHermitian)
    (hg : 0 < g) (hs : EnergyGap (hk s).eigenvalues {i} g)
    (hc : ContinuousAt K s) :
    ContinuousAt (line hk i) s ∧ ContinuousAt (resolvent hk i) s := by
  have hd : Tendsto (fun t => ‖K t-K s‖) (𝓝 s) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hc
  have he := hd.eventually (gt_mem_nhds (by positivity : 0 < g/4))
  have h := he.mono (fun t ht => nearby_data hk hg hs (t := t) ht)
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      (h.mono (fun _ hh => hh.1)) ?_
    simpa using (hd.div_const (g/2)).const_mul 4
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    (h.mono (fun _ hh => hh.2)) ?_
  simpa using ((hd.div_const (g/2)).const_mul 10).div_const (g/2)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
