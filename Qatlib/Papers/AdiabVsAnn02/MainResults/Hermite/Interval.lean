/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Lower
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Whole intervals from two lower tests with a shared constraint
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}
variable {A B : Sheet}
variable {H : (ℕ → ℝ) → ℝ}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)
variable {F G : ℕ → ℕ → ℝ}

/-- Exact interpolation in the quadratic coefficient of the unshifted
potential. The auxiliary spin width is the same at both endpoints. -/
theorem cost_affine (n : ℕ) (σ a b r : ℝ) (g : ℕ → ℝ) :
    cost n σ (chord r a b) g = chord r (cost n σ a g) (cost n σ b g) := by
  have ht : weighted n (field n σ (chord r a b)) g =
      chord r (weighted n (field n σ a) g) (weighted n (field n σ b) g) := by
    simp only [weighted,chord,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [field,field,field,quartic,quartic,quartic]
    ring
  rw [cost,ht,cost,cost]
  unfold chord
  ring

/-- Two endpoint tests act on exactly the same physical combination
because their constraint is shared, including the second-level case. -/
theorem interval_barrier (hr : r ∈ Set.Icc (0:ℝ) 1) (ht : RowTest H)
    (hw : B.width = A.width) (hp : 0 < A.width) (ha : A.Below a) (hb : B.Below b)
    (h₀ : ∀ f, (q = true → H f = 0) → E*mass₁ n f ≤ A.form n f)
    (h₁ : ∀ f, (q = true → H f = 0) → L*mass₁ n f ≤ B.form n f) :
    Barrier q n A.width (chord r a b) (chord r E L) := by
  intro f g
  obtain ⟨u,hu⟩ := dual_exists n f
  obtain ⟨v,hv⟩ := dual_exists n g
  obtain ⟨x,y,hm,hz⟩ := ht.linear.select q u v
  have h := hu.symm.combo hv.symm x y
  have l₀ := (h₀ _ hz).trans (ha.le hp h)
  have l₁ := (h₁ _ hz).trans (hb.le (hw.symm ▸ hp) h)
  rw [hw] at l₁
  refine ⟨x,y,hm,?_⟩
  rw [h.mass,cost_affine,chord,chord,add_mul,mul_assoc,mul_assoc r]
  exact add_le_add (mul_le_mul_of_nonneg_left l₀ (sub_nonneg.mpr hr.2))
    (mul_le_mul_of_nonneg_left l₁ hr.1)

/-- A single linear lower bound on either exact level throughout a real
interval, inferred from just two finite-section certificates. -/
theorem interval_lower (hr : r ∈ Set.Icc (0:ℝ) 1) (ht : RowTest H)
    (hw : B.width = A.width) (hA : A.Valid) (hB : B.Valid) (ha : A.Below a) (hb : B.Below b)
    (h₀ : A.Certifies m q H E) (h₁ : B.Certifies p q H L) :
    chord r E L ≤ energy q (chord r a b) := by
  apply le_of_forall_lt_imp_le_of_dense
  intro y hy
  let δ := chord r E L-y
  have hd : 0 < δ := sub_pos.mpr hy
  have hu := Ultrafilter.of_le (atTop : Filter ℕ)
  have hh : y = chord r (E-δ) (L-δ) := by unfold δ chord;ring
  rw [hh]
  apply barrier_bound hu hA.width
  filter_upwards [h₀.eventual hA ht hu (sub_lt_self E hd),
    h₁.eventual hB ht hu (sub_lt_self L hd)] with n hl hv
  exact interval_barrier hr ht hw hA.width ha hb hl hv

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
