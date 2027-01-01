/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Tracking error and total variation for the actual weight measurement
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open BushGap (ket ket_unit ket_prob measurement)
variable {T ε a t : ℝ}

/-- Uniform tracking of the instantaneous ground-state weight law in ℓ¹. -/
def TracksLaw (q n : ℕ) (T ε : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ x, Ground (symH q n s) x ∧
    ∑ i, |‖run q n T s i‖^2-(x i)^2| ≤ ε

/-- Sector state tracking allows a different scalar phase at each time. -/
def Tracks (q n : ℕ) (T ε : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ x, Ground (symH q n s) x ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧ ‖run q n T s-c • ket x‖ ≤ ε

/-- State tracking implies tracking of the weight probabilities. -/
theorem tracks_law (ht : Tracks q n T ε) : TracksLaw q n T (2*ε) := by
  intro s hs
  obtain ⟨x,hx,c,hc,he⟩ := ht s hs
  have hn : ‖c • ket x‖ = 1 := by rw [norm_smul,hc,ket_unit hx.1,one_mul]
  have hh := (measurement (run_unit q n T s) hn).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))
  have hp (i : Fin (n+1)) : ‖(c • ket x) i‖^2 = (x i)^2 := by
    change ‖c * ket x i‖^2 = _
    rw [norm_mul,hc,one_mul,ket_prob]
  exact ⟨x,hx,by simpa only [hp] using hh⟩

/-- A change in expected scaled cost forces a corresponding change
in the weight laws, with denominator 4q+6. -/
theorem law_change (hq : 3 ≤ q) (hn : 1000000 ≤ n)
    {x y : Fin (n+1) → ℝ} (ha : a ≤ P q x-P q y) :
    a/bound q ≤ ∑ i, |(x i)^2-(y i)^2| := by
  have hp : 0 < bound q := by unfold bound; positivity
  rw [P_eq,P_eq,← sum_sub_distrib] at ha
  apply (div_le_iff₀ hp).mpr
  rw [sum_mul]
  refine ha.trans (sum_le_sum fun i _ => ?_)
  rw [← sub_mul]
  have h := cost_range hq hn (Nat.le_of_lt_succ i.isLt)
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) h.1).trans
    (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))

private theorem chain (a b u v : ℝ) : |a-b| ≤ |u-a|+|v-b|+|v-u| := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self (u-a),neg_le_abs (u-a),
    le_abs_self (v-b),neg_le_abs (v-b),le_abs_self (v-u),neg_le_abs (v-u)]

/-- Finite physical duration bound across any supplied rapid-change
window of the original Hamiltonian. -/
theorem required (hq : 3 ≤ q) (hn : 1000000 ≤ n) (hT : 0 < T)
    (hw : Window q n a) (hc : TracksLaw q n T (a/bound q/4)) :
    a/bound q ≤ 8*sizeBound q n*T*Tracking.width n := by
  obtain ⟨s,t,hs,ht,he,h⟩ := hw
  obtain ⟨x,hx,h₁⟩ := hc s hs
  obtain ⟨y,hy,h₂⟩ := hc t ht
  have hm := motion hq (by omega : 4 ≤ n) hT hs ht
  have hp := (Tracking.width_bounds (by omega : 10000 ≤ n)).1
  rw [he,abs_of_pos (by positivity)] at hm
  have hz := (measurement (run_unit q n T t) (run_unit q n T s)).trans
    (mul_le_mul_of_nonneg_left hm (by norm_num))
  have hg := sum_le_sum (s := univ) fun i _ =>
    chain ((x i)^2) ((y i)^2) (‖run q n T s i‖^2) (‖run q n T t i‖^2)
  rw [sum_add_distrib,sum_add_distrib] at hg
  linarith only [hg,law_change hq hn (h _ _ hx hy),h₁,h₂,hz]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
