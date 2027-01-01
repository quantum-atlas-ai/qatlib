/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simultaneous variational characterizations of the two auxiliary levels

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

open Coherent Tunneling

/-- Testing against the same eigenfunction gives its energy. -/
theorem State.energy (h : State n a E g) : bench n a g = E := by
  rw [← mix_self,h.2,dot_self,h.1,mul_one]

/-- The two lowest levels, with both eigenvalue equations and the ordered tests. -/
structure Doublet (n : ℕ) (a : ℝ) where
  /-- Energies in increasing order starting at the ground level. -/
  val : Bool → ℝ
  /-- Unit real eigenfunctions indexed by the site. -/
  vec : Bool → ℕ → ℝ
  /-- Ordering, allowing ties. -/
  ordered : val false ≤ val true
  /-- Both columns solve the eigenvalue equations. -/
  state : ∀ q, State n a (val q) (vec q)
  /-- The two columns are orthogonal. -/
  orth : dot n (vec false) (vec true) = 0
  /-- The second minimization requires orthogonality to the ground state. -/
  lower : ∀ q f, mass₁ n f = 1 → (q = true → dot n (vec false) f = 0) → val q ≤ bench n a f

/-- Ordered eigenstates exist at every nontrivial spin size. -/
theorem has_doublet (hn : 1 ≤ n) (a : ℝ) : Nonempty (Doublet n a) := by
  have ha := operator_symm n a
  have hc : 2 ≤ Fintype.card (Fin (n+1)) := by rw [Fintype.card_fin]; omega
  obtain ⟨u,v,hu,hv,ho,he,hf⟩ := ground_pair ha hc
  obtain ⟨f,rfl⟩ := StrongField.extend_clip u
  obtain ⟨g,rfl⟩ := StrongField.extend_clip v
  let E := mean (StrongField.clip n f) (operator n a)
  let D := lowTwoGapD _ ha
  have h₀ : State n a E f := to_state hu.1 he
  have h₁ : State n a (E+D) g := to_state hv hf
  refine ⟨⟨fun q => if q then E+D else E,fun q => if q then g else f,
    le_add_of_nonneg_right (lowTwoGapD_nonneg _ ha),?_,?_,?_⟩⟩
  · intro q
    cases q
    · exact h₀
    exact h₁
  · exact (clip_dot _ _ _).symm.trans ho
  intro q F hF h
  have hi : (∑ i, StrongField.clip n F i^2) = 1 := by
    rw [← dot_self,← clip_dot] at hF
    simpa only [sq,dotProduct] using hF
  rw [← mean_operator]
  cases q with
  | false => exact hu.2 _ hi
  | true =>
    have hx : StrongField.clip n f ⬝ᵥ StrongField.clip n F = 0 := (clip_dot _ _ _).trans (h rfl)
    have h₂ := pair_bound ha hc hu hu.1 hi hx
    change E+D ≤ _
    unfold E D
    linarith only [h₂]

/-- A fixed choice, used only for sizes with at least two sites. -/
def states (n : ℕ) (hn : 1 ≤ n) (a : ℝ) := Classical.choice (has_doublet hn a)

variable (P : Doublet n a)

/-- Nodal normalization of the selected pair. -/
theorem Doublet.unit (q : Bool) : mass₁ n (P.vec q) = 1 := (P.state q).1

/-- Both energy identities with the level in the first slot. -/
theorem Doublet.eval (q : Bool) (f : ℕ → ℝ) :
    mix n a (P.vec q) f = P.val q * dot n (P.vec q) f := by
  rw [mix_comm,(P.state q).2,exchange]

/-- Either ordering of the pair has zero inner product. -/
theorem Doublet.flip (q : Bool) : dot n (P.vec q) (P.vec (!q)) = 0 := by
  cases q
  · exact P.orth
  exact (exchange _ _ _).trans P.orth

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
