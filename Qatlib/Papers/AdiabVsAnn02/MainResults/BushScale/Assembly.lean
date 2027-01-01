/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common finite allowance for root and ordinary edges
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {K P Q : ℕ → ℕ} {C R T : ℕ → Fin 2} {X Y : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- A bounded ratio yields a single positive comparison constant. -/
theorem factor_bound (h : Limited U (fun n => F n/G n)) (hg : ∀ᶠ n in U, 0 < G n) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ᶠ n in U, F n ≤ a*G n := by
  obtain ⟨r,hr⟩ := h
  refine ⟨max r 1,le_max_right _ _,?_⟩
  filter_upwards [hr,hg] with n hn he
  exact (div_le_iff₀ he).mp ((le_abs_self _).trans (hn.trans (le_max_left _ _)))

/-- A uniform transfer bound and positive kinetic coefficients on the
segment up to the pin prove the moving spectral estimate. -/
theorem Packet.assemble (e : Packet U S D X Y P I J C)
    (he : Limited U (fun n => (site n (I n) (S n) (C n)-energy n (S n) (X n))/D n))
    (hr : 1 ≤ r) (hx : ∀ᶠ n in U, ∀ k, I n ≤ k → k ≤ J n →
      X n (C n) (I n) ≤ r*X n 1 k)
    (hM : 0 ≤ M)
    (ht : ∀ᶠ n in U, D n*length (P n) (J n)^2 ≤ M*rootHop n (S n))
    (hf : ∀ᶠ n in U, ∀ k, I n ≤ k → k < J n →
      D n*length (P n) (J n)^2 ≤ M*(drive (S n)*edge n k)) :
    Sharp U S D := by
  apply e.lower he (mul_nonneg hM (sq_nonneg r))
  filter_upwards [hx,ht,hf,e.data] with n h₁ h₂ h₃ hh
  exact path_charges hh.pin.band hh.right hr hM h₁ h₂ h₃

/-- It suffices to compare both kinds of kinetic coefficient with one
reference sequence. This sequence can be smaller than the physical root field. -/
theorem Packet.kinetic (e : Packet U S D X Y P I J C)
    (he : Limited U (fun n => (site n (I n) (S n) (C n)-energy n (S n) (X n))/D n))
    (hr : 1 ≤ r) (hx : ∀ᶠ n in U, ∀ k, I n ≤ k → k ≤ J n →
      X n (C n) (I n) ≤ r*X n 1 k)
    (hg : ∀ᶠ n in U, 0 < G n)
    (hb : Limited U (fun n => D n*length (P n) (J n)^2/G n))
    (ha : 0 < a) (ht : ∀ᶠ n in U, a*G n ≤ rootHop n (S n))
    (hf : ∀ᶠ n in U, ∀ k, I n ≤ k → k < J n → a*G n ≤ drive (S n)*edge n k) :
    Sharp U S D := by
  obtain ⟨M,hM,h₁⟩ := factor_bound hb hg
  have hp := zero_lt_one.trans_le hM
  have hu (n : ℕ) (u : ℝ) (hh : D n*length (P n) (J n)^2 ≤ M*G n)
      (hv : a*G n ≤ u) : D n*length (P n) (J n)^2 ≤ M/a*u := by
    exact hh.trans ((show M*G n = M/a*(a*G n) by rw [← mul_assoc,div_mul_cancel₀ _ ha.ne']).trans_le
      (mul_le_mul_of_nonneg_left hv (div_pos hp ha).le))
  exact e.assemble he hr hx (div_pos hp ha).le
    ((h₁.and ht).mono fun n h => hu n _ h.1 h.2)
    ((h₁.and hf).mono fun n h k hl hj => hu n _ h.1 (h.2 k hl hj))

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
