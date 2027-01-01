/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Scan
public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Transport

@[expose] public section

/-!
# Consistency of the reverse pass

Each unmarked prefix defines a real linear functional times i. Its
four coefficients suffice to recover a mark at the next site without
a second traversal.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

/-- Restore a complex output from the two real coordinates. -/
def unpack (x : ℝ × ℝ) : ℂ := ⟨x.1,x.2⟩

namespace Four

/-- The contraction with an unmarked boundary. -/
def apply (x v : Four ℝ) : ℂ := ⟨0,x.a*v.a+x.z*v.z+x.u*v.u+x.d*v.d⟩

theorem apply_empty (v : Four ℝ) :
    ∑ x, v.source x = (Drive.start (A := ℝ)).dual.apply v := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  apply Complex.ext <;> simp [source,apply,Drive.start] <;> ring

end Four

namespace Drive

variable (c s : ℝ) (f : Field ℝ) (l r : ℝ) (x y z : Four ℝ)

/-- Transposing the three forward maps gives the claimed four coefficients. -/
theorem back_eq (v : Four ℝ) :
    let w := v.rotate c s
    (back c s f l r x y z).apply v = x.apply (w.aligned f) +
      y.apply (w.pos l) + z.apply (w.neg r) := by
  apply Complex.ext <;>
    simp [back,Four.apply,Four.rotate,Four.aligned,Four.pos,Four.neg,Four.plus,Four.minus]
  ring

/-- The mark reads against the signed aligned and unaligned boundaries. -/
theorem here_eq (w : Four ℝ) :
    unpack (here w f l r x y z) = -Complex.I * x.apply (w.aligned f).exchange +
      y.apply (w.pos l) - z.apply (w.neg r) := by
  apply Complex.ext <;>
    simp [unpack,here,Four.apply,Four.aligned,Four.exchange,Four.pos,Four.neg,Four.plus,Four.minus,
      Complex.mul_re,Complex.mul_im] <;> ring

theorem earlier_eq (a b d : Frame ℝ) (j : ℕ) :
    unpack (earlier a b d j) = unpack (a.entry j) + unpack (b.entry j) + unpack (d.entry j) := by
  rfl

end Drive

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
