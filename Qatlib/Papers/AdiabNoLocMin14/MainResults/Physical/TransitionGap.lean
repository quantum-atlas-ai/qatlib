/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.ChainQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From the actual transition kernel to the two conductance inequalities

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


open Qatlib.Concepts.GraphSpectral.SpectralCheeger

variable {P : ReversibleFlow V}

namespace Balanced

open Polynomial

omit [DecidableEq V] in
/-- Any full-support representation by a stochastic kernel agrees with the canonical one. -/
theorem identify {K : Matrix V V ℝ} (hp : ∀ i, 0 < P.mass i)
    (h : ∀ i j, P.mass i*K i j = P.weight i j) : kernel P = K := by
  ext i j
  rw [kernel,of_apply,← h,mul_div_cancel_left₀ _ (hp i).ne']

variable [Nontrivial V]

/-- A reversible transition matrix has the displayed ordered gap, with multiplicity.
The matrix K is the source matrix, while P is its stationary joint law. -/
theorem reversible_gap {K : Matrix V V ℝ} (hp : ∀ i, 0 < P.mass i)
    (h : ∀ i j, P.mass i*K i j = P.weight i j) :
    K.charpoly = ∏ i, (X - C (eigenvalue P i)) ∧ eigenvalue P (bottomIndex V) = 1 ∧
      (∀ i, i ≠ bottomIndex V → eigenvalue P i ≤ eigenvalue P (nextIndex V)) ∧
      eigenvalue P (nextIndex V) ≤ 1 ∧ 1-eigenvalue P (nextIndex V) = P.gap := by
  have ht := (top_eigenvalue hp).2
  have ho : eigenvalue P (nextIndex V) ≤ eigenvalue P (bottomIndex V) :=
    sub_le_sub_left (low_le (lap_real P) _) _
  refine ⟨?_,ht,fun m hm => (order P m hm).1,ho.trans_eq ht,?_⟩
  · rw [← identify hp h,characteristic hp]
  · rw [eigenvalue,sub_sub_cancel]
    exact second_eq hp

/-- On the Hamiltonian walk, the Markov and physical gaps differ by precisely −E. -/
theorem ground_transition (hc : G.Connected) (he : IsEigenstate G W ψ E) (hp : ∀ i, 0 < ψ i)
    (hE : E < 0) (hd : ∀ x, (G.degree x:ℝ)+W x ≤ 0) (hn : ∑ i, ψ i^2 = 1) :
    let P := groundStateFlow G he hp hE hd hn
    (walkMatrix G W ψ E).charpoly = ∏ i, (X - C (eigenvalue P i)) ∧
    eigenvalue P (bottomIndex V) = 1 ∧
    (∀ i, i ≠ bottomIndex V → eigenvalue P i ≤ eigenvalue P (nextIndex V)) ∧
    eigenvalue P (nextIndex V) ≤ 1 ∧
    separation G W = -E*(1-eigenvalue P (nextIndex V)) := by
  let P := groundStateFlow G he hp hE hd hn
  have hmass : ∀ i, 0 < P.mass i := fun i => pow_pos (hp i) _
  obtain ⟨hk,hr,ho,hb,hg⟩ := reversible_gap hmass (K := walkMatrix G W ψ E)
    (sq_mul_walkMatrix G hp hE.ne)
  exact ⟨hk,hr,ho,hb,by rw [hg,energy_gap hc he hp hE hd hn]⟩

/-- Equation (30) in terms of Φ(P), also when some diagonal entries vanish. -/
theorem ground_cheeger (hc : G.Connected) (he : IsEigenstate G W ψ E) (hp : ∀ i, 0 < ψ i)
    (hE : E < 0) (hd : ∀ x, (G.degree x:ℝ)+W x ≤ 0) (hn : ∑ i, ψ i^2 = 1) :
    let P := groundStateFlow G he hp hE hd hn
    ∃ h : P.cuts.Nonempty, (-E/2)*(P.conductance h)^2 ≤ separation G W ∧
      separation G W ≤ -2*E*P.conductance h := by
  obtain ⟨hc',hl,hu⟩ := ground_flow_cheeger G he hp hE hd hn
  refine ⟨hc',?_⟩
  rw [energy_gap hc he hp hE hd hn]
  have ha := mul_le_mul_of_nonneg_left hl (neg_pos.mpr hE).le
  have hb := mul_le_mul_of_nonneg_left hu (neg_pos.mpr hE).le
  constructor <;> linarith

end Balanced

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
