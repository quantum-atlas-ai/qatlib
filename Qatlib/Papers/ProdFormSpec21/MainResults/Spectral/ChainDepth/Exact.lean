/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Quadratic
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule.Depth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact-order reading and the measured-accuracy reading on the same chain

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D n w m r L : ℕ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)}
variable {i k : Fin n} {j q : Fin (n+1)} {x y : Fin D}
variable {us vs : List (Fin n)} {gs : List (List (Fin n))}
variable {v u : Fin D → ℂ} {A B : Matrix (Fin D) (Fin D) ℂ}
variable {t a E : ℝ}

/-- The precise ordered-readout contract requires exact step equality and a
permutation of the original pulses. Even equality at the chosen 1/L alone rules
this out for all sufficiently long chains at the printed depth scale. -/
theorem exact_impossible (R : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ D : ℕ, ∀ σ : Fin D ≃ (Fin (n+1) → Bool),
      ∀ E : ℝ, ∀ v : EuclideanSpace ℂ (Fin D),
      ¬ OrderedReadout σ (bond σ) ends (sweep n) 64 1 R 1 (1/4) 1 E 2 v := by
  filter_upwards [cost_obstruction ((2+(10*64+1)*(R+4))*1)] with n hn
  rintro D σ E v ⟨ws, L, _, hd, he, hL, _, hδ, hc, hx, _⟩
  have hh := hn D σ (slotCount (n+1)) L hL hδ ws hd (he _)
  rw [hc.2.1] at hx
  exact hh.not_ge hx

/-- The exact obstruction is attained by actual admissible data on n+1 qubits.
All local and spectral hypotheses use constants common to every chain length. -/
theorem exact_family (R : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let D := 2^(n+1)
      let σ : Fin D ≃ (Fin (n+1) → Bool) := register n
      ∃ (e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (p : Fin D → ℝ) (i : Fin D),
        Energies (total σ) e p ∧ p i = 1 ∧ EnergyGap p {i} 1 ∧
        Cancels (labelledLayers (bond σ) (sweep n)) (e i) ∧
        (∀ j, incidence ends j (sweep n).flatten ≤ 2) ∧
        (∀ j, strength (bond σ) ends j (sweep n).flatten ≤ 8) ∧
        (∀ b : Fin n, (bond σ b).IsHermitian ∧ LocalOn σ (ends b) (bond σ b)) ∧
        ¬ OrderedReadout σ (bond σ) ends (sweep n) 64 1 R 1 (1/4) 1 (p i) 2 (e i) := by
  filter_upwards [exact_impossible R, Filter.eventually_ge_atTop 1] with n hn hp
  obtain ⟨e, p, i, h, he, _, hg, hc⟩ := eligible (register n) hp
  exact ⟨e, p, i, h, he, hg, hc, degree, site_bound (register n),
    fun b => ⟨bond_hermitian _ b, bond_local _ b⟩, hn _ (register n) _ _⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
