/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Normalize
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Certified lower levels from finitely many harmonic rows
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

/-- A finite matrix test, with all discarded rows handled by the tail threshold. -/
def Sheet.Certifies (A : Sheet) (m : ℕ) (q : Bool) (H : (ℕ → ℝ) → ℝ) (E : ℝ) : Prop :=
  E ≤ A.diag (m+2) ∧ ∀ f, (q = true → H f = 0) → E*normSq (m+2) f ≤ A.lo m f

/-- Passing to the limit in only the retained coordinates suffices.
Any missing squared mass is charged at the same lower threshold. -/
theorem Sheet.Certifies.eventual (hc : A.Certifies m q H E)
    (hA : A.Valid) (ht : RowTest H) (hU : (U : Filter ℕ) ≤ atTop) (he : L < E) :
    ∀ᶠ n in U, ∀ f, (q = true → H f = 0) → L*mass₁ n f ≤ A.form n f := by
  by_contra hh
  have hv : ∀ᶠ n in U, ∃ f, (q = true → H f = 0) ∧ mass₁ n f = 1 ∧ A.form n f < L := by
    filter_upwards [Ultrafilter.eventually_not.mpr hh] with n hn
    obtain ⟨f,hf⟩ := not_forall.mp hn
    obtain ⟨ho,hw⟩ := not_imp.mp hf
    exact hA.normalize ht.linear ho (lt_of_not_ge hw)
  obtain ⟨F,hF⟩ := select hv
  obtain ⟨f,hf⟩ := coefficient_limit hU (hF.mono fun _ h => h.2.1)
  have ho (hq : q = true) : H f = 0 := tendsto_nhds_unique (ht.continuous hf)
    (tendsto_const_nhds.congr' (hF.mono fun _ h => (h.1 hq).symm))
  have hs := (hf.section_limit hU A (m+2) (m+1) m).sub
    ((hf.norm (m+2)).const_mul E)
  have hl : A.lo m f-E*normSq (m+2) f ≤ L-E := by
    apply le_of_tendsto hs
    filter_upwards [hF,(eventually_ge_atTop (m+2)).filter_mono hU] with n hn hm
    have hx := hA.lower (Nat.le_succ_of_le hm) hc.1 (F n)
    rw [hn.2.1,mul_one] at hx
    exact hx.trans (sub_le_sub_right hn.2.2.le E)
  linarith only [hl,hc.2 f ho,he]

/-- A finite lower certificate gives a rigorous lower bound on the exact
quartic variational level. All finite spin sizes have been eliminated. -/
theorem Sheet.Certifies.lower (hc : A.Certifies m q H E) (hA : A.Valid)
    (ht : RowTest H) (ha : A.Below a) : E ≤ energy q a := by
  apply le_of_forall_lt_imp_le_of_dense
  intro L hL
  have hu := Ultrafilter.of_le (atTop : Filter ℕ)
  exact barrier_bound hu hA.width ((hc.eventual hA ht hu hL).mono
    fun _ h => ha.barrier hA.width ht.linear h)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
