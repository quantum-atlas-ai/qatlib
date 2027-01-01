/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.StrengthShift
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Cancellation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted real local formulas under the unit site-strength convention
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
variable {τ : Type*} {N : ℕ} {J₀ : ℝ}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs : List (List τ)} {a₀ b₀ : τ}


/-- Grouping a family of real Hermitian terms preserves symmetry
in the common real basis. -/
theorem labelled_symmetry (h : ∀ a ∈ gs.flatten, (op a).IsSymm) :
    ∀ F ∈ labelledLayers op gs, F.IsSymm := by
  intro F hf
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hf
  obtain ⟨us,hu,rfl⟩ := List.mem_map.mp hxs
  apply symmetric_sum
  intro G hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact h a (List.mem_flatten.mpr ⟨us,hu,ha⟩)

/-- For real Hermitian terms, cancellation on a separated line
holds for all groupings and every phase choice of its eigenvector. -/
theorem labelled_real_cancels (hl : ∀ a ∈ gs.flatten, (op a).IsHermitian)
    (hr : ∀ a ∈ gs.flatten, (op a).IsSymm)
    (he : Energies (gs.flatten.map op).sum e u) (hg : 0 < gap) (hs : EnergyGap u {i} gap) :
    Cancels (labelledLayers op gs) (e i) := by
  rw [← labelled_sum] at he
  exact real_cancels (labelled_hermitian hl) (labelled_symmetry hr) he hg hs

/-- Under unit total incident norm per site, an isolated level of
the real local Hamiltonian has a quadratic diagonal correction
and a uniquely matched effective level with single inverse-gap
error. No interaction count, arity or layer count enters the bound. -/
theorem real_unit_shift (h : Supported op sites gs.flatten)
    (hu : ∀ j, strength op sites j gs.flatten ≤ 1)
    (hl : ∀ a ∈ gs.flatten, (op a).IsHermitian)
    (hr : ∀ a ∈ gs.flatten, (op a).IsSymm)
    (ht : 0 < t) (ha : t*N ≤ 1/10) (hb : t*N ≤ gap/4)
    (he : Energies (gs.flatten.map op).sum e u) (hg : 0 < gap) (hs : EnergyGap u {i} gap) :
    let xs := labelledLayers op gs
    ∃ F, Effective (productStep t xs) F t ∧
      (∀ G, Effective (productStep t xs) G t → G = F) ∧
      ‖⟪e i,act (F-(gs.flatten.map op).sum) (e i)⟫_ℂ‖ ≤ 8*N^2*t^2 ∧
      ∀ (f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (r : Fin D → ℝ),
        Energies F f r →
        ∃ j, |r j-u i| ≤ gap/2 ∧
          (∀ j', |r j'-u i| ≤ gap/2 → j' = j) ∧
          |r j-u i| ≤ (8 + 4/gap)*N^2*t^2 := by
  have hc := labelled_real_cancels hl hr he hg hs
  simpa using strength_shift zero_le_one h (strength_uniform hu) hl ht
    (by simpa using ha) (by simpa using hb) he hg hs hc

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
