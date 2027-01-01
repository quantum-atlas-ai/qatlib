/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.FullGround
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Equal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All-time tracking on the entire computational basis

The comparison ground vector may belong to the full Hilbert space, with
an arbitrary phase at each parameter. Its compression recovers a sector
comparison. The lower bound uses a single physical duration with the
linear schedule s = t/T.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

open Filter LinearEvolution
open Qatlib.Papers.SwitchAdiab12.MainResults
open scoped Matrix.Norms.L2Operator

/-- Whole-space trajectory parameterized by actual elapsed time. -/
def elapsed (n : ℕ) (d T t : ℝ) := wholeRun n d T (t/T)

/-- Full Schrödinger trajectory from a physical ground state of the
initial Hamiltonian, with norm one at every time. -/
theorem physical_run (n : ℕ) (hd : 0 ≤ d) {T : ℝ} (hT : 0 < T) :
    (∃ v, Ground (fullMatrix n d 0) v ∧ elapsed n d T 0 = ket v) ∧
      (∀ t, HasDerivAt (elapsed n d T)
        ((-Complex.I) • whole n d (t/T) (elapsed n d T t)) t) ∧
      ∀ t, ‖elapsed n d T t‖ = 1 := by
  obtain ⟨v,hv,hg⟩ := starts n hd
  refine ⟨⟨v,hg,?_⟩,fun t => ?_,fun t => ?_⟩
  · rw [elapsed,zero_div,wholeRun,Evolution.state_initial (whole_continuous _ _),hv]
  · have h := (Evolution.state_derivative (whole_continuous n d) T (flat n) (t/T)).scomp t
      ((hasDerivAt_id' t).div_const T)
    have he : ((1/T:ℝ):ℂ)*(-Complex.I*(T:ℂ)) = -Complex.I := by
      push_cast
      have hn : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
      field_simp
    rw [← Complex.coe_smul,smul_smul,he] at h
    exact h
  · rw [elapsed,evolution_full,expand_norm,run_unit]

/-- At every physical time compare with a normalized real ground vector
of the full matrix, allowing an arbitrary complex global phase. -/
def Follows (n : ℕ) (d T ε : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) T, ∃ v, Ground (fullMatrix n d (t/T)) v ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧ ‖elapsed n d T t - c • ket v‖ ≤ ε

/-- The tracking condition on the original bit Hamiltonian controls
the symmetric sector as long as the allowed distance is below one. -/
theorem restrict_tracking {T ε : ℝ} (hT : 0 < T) (hε : ε < 1)
    (h : Follows n d T ε) : Tracks n d T (2*ε) := by
  intro s hs
  have ht : s*T ∈ Set.Icc (0:ℝ) T :=
    ⟨mul_nonneg hs.1 hT.le,mul_le_of_le_one_left hT.le hs.2⟩
  obtain ⟨v,hv,c,hc,he⟩ := h _ ht
  rw [elapsed,mul_div_cancel_right₀ _ hT.ne',evolution_full] at he
  rw [mul_div_cancel_right₀ _ hT.ne'] at hv
  obtain ⟨y,hy,hh⟩ := projected hv (run_unit n d T s) hc hε he
  exact ⟨y,hy,c,hc,hh⟩

/-- Uniform exponential time lower bound on the physical bit space
for every positive multiplier bounded away from one on the weak side. -/
theorem whole_time {D : ℝ} (hD : D ∈ Set.Ioo (0:ℝ) 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ B : ℝ, 1 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ d ∈ Set.Ioc (0:ℝ) D, ∀ T : ℝ, 0 < T → Follows n d T ε → B^n ≤ T := by
  obtain ⟨ε,hε,B,hB,h⟩ := state_time hD
  let η := min (ε/2) (1/2)
  have hp : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hl : η ≤ ε/2 := min_le_left _ _
  have hu : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨η,hp,B,hB,?_⟩
  filter_upwards [h] with n hn
  intro d hd T hT ht
  apply hn d hd T hT
  intro s hs
  obtain ⟨x,hx,c,hc,he⟩ := restrict_tracking hT hu ht s hs
  exact ⟨x,hx,c,hc,he.trans (by linarith)⟩

/-- Equal fields in the original computational basis have the same
exponential obstruction to tracking the instantaneous ground state. -/
theorem whole_equal_time :
    ∃ ε : ℝ, 0 < ε ∧ ∃ B : ℝ, 1 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ T : ℝ, 0 < T → Follows n (1/((n:ℝ)+1)) T ε → B^n ≤ T := by
  obtain ⟨ε,hε,B,hB,h⟩ := whole_time (D := 1/2) (by constructor <;> norm_num)
  refine ⟨ε,hε,B,hB,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n hh hn
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact hh _ ⟨by positivity,(one_div_le_one_div (by positivity) (by norm_num)).mpr
    (by linarith)⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
