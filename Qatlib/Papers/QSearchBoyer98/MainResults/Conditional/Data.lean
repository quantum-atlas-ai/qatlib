/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Conditional.Aggregate
public import Qatlib.Papers.QSearchBoyer98.MainResults.Critical.Prefix
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Instantiating the conditional bounds on a physical search instance
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Conditional

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}



open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.SearchStopping.UnknownCount
open Real (sin cos)
variable {I : Type*} [Fintype I] {A : Finset I} {p : Parameters}

/-- The angle is doubled relative to the initial Grover amplitude.
The cap is expressed in units of the critical width. -/
def Models (p : Parameters) (A : Finset I) : Prop :=
  sin (p.angle/2)^2 = (A.card:ℝ)/Fintype.card I ∧
  p.cap = sqrt (Fintype.card I)*scale p

private theorem wide {θ a m : ℝ} (ha : 1 ≤ a) (hm : 0 < m)
    (hd : sin θ^2 = a/m) (h : 4*a ≤ 3*m)
    (hs : 0 < sin (2*θ)) (hu : sin (2*θ) ≤ 0.41) :
    1.9 ≤ sqrt m * sin (2*θ) := by
  have hx : sin θ^2*m = a := (eq_div_iff hm.ne').mp hd
  have hl : sin θ^2 ≤ 3/4 := by
    exact (le_of_mul_le_mul_right (by linarith only [h,hx]) hm)
  have hz : sin (2*θ)^2 = 4*sin θ^2*(1-sin θ^2) := by
    rw [Real.sin_two_mul]
    have he := Real.sin_sq_add_cos_sq θ
    rw [show 1-sin θ^2 = cos θ^2 by linarith]
    ring
  have hg : sin θ^2 ≤ 0.05 := by
    by_contra! hb
    nlinarith only [hz,mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hl),
      hb,pow_le_pow_left₀ hs.le hu 2]
  have he : (sqrt m * sin (2*θ))^2 = 4*a*(1-sin θ^2) := by
    rw [mul_pow,Real.sq_sqrt hm.le,hz,← hx]
    ring
  have hr := mul_le_mul_of_nonneg_right ha (show 0 ≤ 1-sin θ^2 by linarith)
  nlinarith only [he,hg,hr,mul_pos (Real.sqrt_pos.mpr hm) hs]

/-- All cap and angle hypotheses follow from the original working range
of Theorem 3, without requiring a sparse asymptotic promise. -/
theorem physical (ha : 0 < A.card) (hb : 4*A.card ≤ 3*Fintype.card I) :
    ∃ p : Parameters, Models p A := by
  have he : A.card < Fintype.card I := by omega
  obtain ⟨θ,hθ,hu,hd,hs⟩ := search_principal_angle A ha he
  have hn : (0:ℝ) < Fintype.card I := by exact_mod_cast (ha.trans he)
  have ht : (1:ℝ) ≤ A.card := by exact_mod_cast ha
  have hw : (4:ℝ)*A.card ≤ 3*Fintype.card I := by exact_mod_cast hb
  have hh : θ ≤ pi/3 := by
    by_contra! hl
    have hsin := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hu.le hl
    rw [Real.sin_pi_div_three] at hsin
    have h' : sin θ^2 ≤ 3/4 := by
      rw [hd,div_le_iff₀ hn]
      linarith
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]
  have hc := (search_integer_cap _ _ ha he θ hθ hu hd).2
  let p : Parameters := ⟨2*θ,sqrt (Fintype.card I)*sin (2*θ),
    by positivity,by linarith,(div_le_iff₀ hs).mp hc,wide ht hn hd hw hs⟩
  exact ⟨p,by simpa [p] using hd,rfl⟩

theorem principal (p : Parameters) :
    0 < p.angle/2 ∧ p.angle/2 < pi/2 :=
  ⟨by linarith [p.pos],by linarith [p.upper,Real.pi_pos]⟩

/-- The actual sequence of integer window sizes for this table. -/
def samples (I : Type*) [Fintype I] := SourceSizes (Fintype.card I) (6/5)

theorem samples_pos (hn : 0 < Fintype.card I) : ∀ i, 0 < samples I i :=
  (search_source_schedule_laws _ hn (6/5) (by norm_num)).2.1

/-- The normalized width used on the physical schedule. -/
def actual (I : Type*) [Fintype I] (p : Parameters) (i : ℕ) :=
  SourceWidths (Fintype.card I) (6/5) i * scale p

theorem actual_eq (hn : 0 < Fintype.card I) (hp : Models p A) (i : ℕ) :
    actual I p i = min (nominal p i) p.cap := by
  rw [actual,(search_source_schedule_laws _ hn (6/5) (by norm_num)).1,
    min_mul_of_nonneg _ _ (scale_pos p).le,nominal,hp.2]

theorem actual_size (I : Type*) [Fintype I] (p : Parameters) (i : ℕ) :
    size p (actual I p i) = samples I i := by
  rw [size,actual,mul_div_cancel_right₀ _ (scale_pos p).ne']
  rfl

theorem actual_step (hp : Models p A) (i : ℕ) :
    actual I p (i+1) = advance p (actual I p i) := by
  rw [actual,SourceWidths,min_mul_of_nonneg _ _ (scale_pos p).le,
    mul_assoc,advance,actual,hp.2]

end Qatlib.Papers.QSearchBoyer98.MainResults.Conditional
