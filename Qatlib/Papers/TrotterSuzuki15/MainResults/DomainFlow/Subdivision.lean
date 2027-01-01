/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform error for the repeated physical list along the exact orbit
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- Repeat a physical instruction block exactly r times. -/
def repeatBlock (xs : List (Flow D)) (r : ℕ) := (List.replicate r xs).flatten

/-- Combining one more copy of the same block adds no auxiliary gate. -/
theorem repeat_succ (xs : List (Flow D)) (r : ℕ) :
    repeatBlock xs (r+1) = xs ++ repeatBlock xs r := by
  rw [repeatBlock,List.replicate_succ,List.flatten_cons]
  rfl

/-- The count of individual exponentials in a repeated block. -/
theorem repeat_length (xs : List (Flow D)) (r : ℕ) :
    (repeatBlock xs r).length = r*xs.length := by
  induction r with
  | zero => simp [repeatBlock]
  | succ r ih => rw [repeat_succ,List.length_append,ih,Nat.succ_mul,add_comm]

/-- At the exact evolved input, differentiating the inverse word
yields precisely the difference of the two infinitesimal generators. -/
theorem variation (xs : List (Flow D)) (X : Flow D) (v : D) (t : ℝ) :
    HasDerivAt (fun u => (run xs u).symm (X.act u v))
      ((run xs t).symm ((X.gen - left xs t) (X.act t v))) t := by
  rw [LinearMap.sub_apply,X.commutes]
  exact inverse_derivative xs (X.velocity v t)

/-- One step from an arbitrary exact starting time is controlled
by a uniform bound on the defect along that exact subarc. -/
theorem shifted (xs : List (Flow D)) (X : Flow D) (v : D) {s d t C : ℝ}
    (hd : 0 ≤ d) (hs : 0 ≤ s) (he : s+d ≤ t)
    (hb : ∀ a ∈ Icc 0 t, ∀ u ∈ Icc 0 d, ‖(left xs u - X.gen) (X.act a v)‖ ≤ C) :
    ‖run xs d (X.act s v) - X.act (s+d) v‖ ≤ C*d := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := d) (C := C)
    (fun u _ => (variation xs X (X.act s v) u).hasDerivWithinAt) (by
      intro u hu
      rw [LinearIsometryEquiv.norm_map,← X.add,LinearMap.sub_apply,norm_sub_rev]
      have hu0 := hu.1
      exact hb _ ⟨by positivity,by linarith [hu.2]⟩ u (Ico_subset_Icc_self hu)) d ⟨hd,le_rfl⟩
  have hz (w : D) : (run xs 0).symm w = w :=
    (run xs 0).injective (by rw [LinearIsometryEquiv.apply_symm_apply,run_zero])
  rw [← X.add,add_comm d,X.zero,hz,sub_zero] at h
  rw [← dist_eq_norm,← (run xs d).symm.dist_map,LinearIsometryEquiv.symm_apply_apply,
    dist_comm,dist_eq_norm]
  exact h

/-- The exact shifted estimates telescope by the isometry of each
physical block. The input is never projected back onto a cutoff. -/
theorem telescope (xs : List (Flow D)) (X : Flow D) (v : D) {d t C : ℝ}
    (hd : 0 ≤ d)
    (hb : ∀ a ∈ Icc 0 t, ∀ u ∈ Icc 0 d, ‖(left xs u - X.gen) (X.act a v)‖ ≤ C)
    (n : ℕ) (hn : (n:ℝ)*d ≤ t) :
    ‖run (repeatBlock xs n) d v - X.act (n*d) v‖ ≤ C*(n*d) := by
  induction n with
  | zero => simp [repeatBlock,run,X.zero]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    have h := shifted xs X v hd (by positivity) hn hb
    rw [repeat_succ,run_append,Nat.cast_succ,add_mul,one_mul,mul_add C,
      ← sub_add_sub_cancel _ (run xs d (X.act (n*d) v))]
    refine (norm_add_le _ _).trans (add_le_add ?_ h)
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact ih (by linarith)

/-- A uniform local generator error C gives total state error
at most Ct for the actual r-fold product. -/
theorem segmented (xs : List (Flow D)) (X : Flow D) (v : D) {t C : ℝ} {r : ℕ}
    (ht : 0 ≤ t) (hr : 0 < r)
    (hb : ∀ a ∈ Icc 0 t, ∀ u ∈ Icc 0 (t/r), ‖(left xs u - X.gen) (X.act a v)‖ ≤ C) :
    ‖run (repeatBlock xs r) (t/r) v - X.act t v‖ ≤ C*t := by
  have he : (r:ℝ)*(t/r) = t := mul_div_cancel₀ _ (by positivity)
  simpa only [he] using telescope xs X v (by positivity) hb r he.le

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
