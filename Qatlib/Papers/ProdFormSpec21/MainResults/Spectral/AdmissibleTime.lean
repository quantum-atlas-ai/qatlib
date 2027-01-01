/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Proposition
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.FeasibleBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An admissible replacement schedule for actual digital adiabatic evolution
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
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError


/-- The duration-to-segment ratio of the replacement
schedule is independent of the available segment count. -/
theorem safe_ratio (F G : Matrix (Fin D) (Fin D) ℂ) (hm : 0 < M) :
    safeTime F G M / M = safeTime F G 1 := by
  unfold safeTime
  rw [div_right_comm,div_self (by positivity)]

/-- Positivity of the replacement duration in the physical
large-distance regime. -/
theorem safe_positive (hm : 0 < M) (hl : 0 < gap) (hx : gap ≤ ‖F-G‖) :
    0 < safeTime F G M := by
  have hd := hl.trans_le hx
  unfold safeTime
  positivity

/-- For a fixed integer budget the replacement time controls
the actual digital error in (31), conditional only on the
ordered gap at the split samples. The dependence on the
initial norm replaces the infeasible commutator optimum. -/
theorem safe_error (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hm : 0 < M) (hl : 0 < gap) (hx : gap ≤ ‖F-G‖)
    (hd : SplitGap hf hg (div_pos (safe_positive hm hl hx)
      (by positivity : 0 < (M:ℝ))) M i gap) :
    trotterErr (splitSweep F G (safeTime F G M) M) (level hf i) (level hg i) ≤
      998400*(‖F‖+3*‖F-G‖/2)*‖F-G‖^2/(M*gap^3) := by
  have he := sub_ne_zero.mp (norm_pos_iff.mp (hl.trans_le hx))
  have hs := (feasible_shape (by exact_mod_cast hm : 0 < (M:ℝ)) hl he).2.1
  refine (split_bound hf hg hm (safe_positive hm hl hx) hl hx (short_pulse hm hs) hd).trans_eq ?_
  unfold safeTime
  have h₀ := hl.trans_le hx
  field_simp
  ring

/-- Integer segments sufficient for a positive target on the
actual split evolution. The hypothesis supplies a common gap
at the selected rank over the indicated sequence of meshes. -/
theorem safe_segments (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hl : 0 < gap) (hx : gap ≤ ‖F-G‖) (hε : 0 < ε)
    (hd : ∀ (M : ℕ) (hm : 0 < M), SplitGap hf hg (div_pos (safe_positive hm hl hx)
      (by positivity : 0 < (M:ℝ))) M i gap) :
    ∃ M : ℕ, 0 < M ∧
      (M:ℝ) < 998400*(‖F‖+3*‖F-G‖/2)*‖F-G‖^2/(gap^3*ε) + 1 ∧
      safeTime F G M / M = safeTime F G 1 ∧
      trotterErr (splitSweep F G (safeTime F G M) M) (level hf i) (level hg i) ≤ ε := by
  let x := 998400*(‖F‖+3*‖F-G‖/2)*‖F-G‖^2/(gap^3*ε)
  have hp := hl.trans_le hx
  have h₀ : 0 < x := by unfold x; positivity
  have hm := Nat.ceil_pos.mpr h₀
  refine ⟨⌈x⌉₊,hm,Nat.ceil_lt_add_one h₀.le,safe_ratio F G hm,
    (safe_error hf hg hm hl hx (hd _ hm)).trans ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have he := Nat.le_ceil x
  unfold x at he
  rw [div_le_iff₀ (by positivity)] at he
  linarith only [he]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
