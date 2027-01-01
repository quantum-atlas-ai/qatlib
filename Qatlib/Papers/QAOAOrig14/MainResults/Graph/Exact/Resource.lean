/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Compile

@[expose] public section

/-!
# Work and bit widths of the entire exact arithmetic stage
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open scoped Classical
variable {K ι : Type} [Fintype ι] {t : ι → Record (Counts K)}

/-- The total number of arithmetic instructions after classification. -/
def instructions (m : Machine t) : ℕ := ∑ s, Arithmetic.work (m s).1

/-- The largest coefficient factor or denominator determines a
uniform bit-width factor for the whole arithmetic computation. -/
def widthFactor (m : Machine t) : ℕ :=
  Finset.univ.sup fun s => max (Arithmetic.factor (m s).1) (m s).2

/-- Exact operation count for the integer stage, independent of
the values of the supplied weights. -/
theorem produced_work (m : Machine t) (w : K → ℕ) :
    (produce m w).2 = instructions m := by
  simp only [produce,instructions,Arithmetic.work_eq]

/-- Every intermediate numerator and each fixed denominator fits
in a linear multiple of the supplied magnitude bit width. -/
theorem produced_width (m : Machine t) {w : K → ℕ} {L : ℕ}
    (hw : ∀ k, w k < 2^L) (s : Slot t) :
    Arithmetic.peak w (m s).1 < 2^(widthFactor m * (L+1)) ∧
    (m s).2 < 2^(widthFactor m * (L+1)) := by
  have hf : max (Arithmetic.factor (m s).1) (m s).2 ≤ widthFactor m :=
    Finset.le_sup (f := fun s => max (Arithmetic.factor (m s).1) (m s).2)
      (Finset.mem_univ s)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hf
  refine ⟨(Arithmetic.peak_lt _ hw).trans_le ?_,Nat.lt_two_pow_self.trans_le ?_⟩
  · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h₁)
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_succ]
  omega

/-- Joint guarantee on the array returned in this very run. The two
components of every pair encode a rational number without a target
precision, integer division or a numerical root search. -/
theorem data_bound {m : Machine t} (h : Compiles t m) {w : K → ℕ} {L : ℕ}
    (hw : ∀ k, w k < 2^L) :
    let result := produce m w
    result.2 = instructions m ∧ ∀ s,
      0 < (result.1 s).2 ∧ (result.1 s).2 < 2^(widthFactor m * (L+1)) ∧
      (result.1 s).1.natAbs < 2^(widthFactor m * (L+1)) := by
  exact ⟨produced_work m w,fun s => ⟨(h s).1,(produced_width m hw s).2,
    (Arithmetic.result_le_peak w (m s).1).trans_lt (produced_width m hw s).1⟩⟩

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
