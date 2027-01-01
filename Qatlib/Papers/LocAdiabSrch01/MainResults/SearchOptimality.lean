/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LocAdiabSrch01.MainResults.MarkedAction
public import Qatlib.Papers.LocAdiabSrch01.MainResults.ReadoutLowerBound
public import Qatlib.Papers.LocAdiabSrch01.MainResults.SearchWorkload
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The source optimality argument on the physical interval

The pair condition of Eq. (20) of [RolandCerf2002] yields the
finite-size runtime lower bound in Eq. (38). An ordinary measurement
guarantee implies a pair condition via the library's readout comparison.
The distinguishability parameter here is distinct from the speed
parameter of the chosen clock.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LocAdiabSrch01.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open GapSchedule
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Foundations.PureStateMath.Reflection
open Set

variable {σ : ℝ → ℝ} {T η δ : ℝ} {ψ : Fin N → ℝ → QState (Fin N)}

private theorem normalized_state
    (hψ : ∀ m, Evolves (fun r => hamiltonian m (σ r)) (ψ m) T)
    (hinit : ∀ m, ψ m 0 = Uniform (Fin N)) (hT : 0 ≤ T) (m : Fin N) :
    Normalized (ψ m T) := by
  apply (hψ m).normalized (fun r _ => hermitian m (σ r)) _ (right_mem_Icc.mpr hT)
  rw [hinit]
  exact normalized_uniform (by simp; exact Nat.zero_lt_of_lt m.isLt)

private theorem pair_sum (hN : 1 < N) {v : Fin N → QState (Fin N)}
    (hn : ∀ m, Normalized (v m))
    (hp : ∀ m n, m ≠ n → η ≤ 1 - ‖QInner (v m) (v n)‖^2) :
    η * (N * ((N:ℝ)-1)) ≤ separation v := by
  have h (m : Fin N) : ((N:ℝ)-1) * η ≤ ∑ n, (1 - ‖QInner (v m) (v n)‖^2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m),
      show QInner (v m) (v m) = 1 from inner_self_eq_one (hn m)]
    rw [norm_one, one_pow, sub_self, zero_add]
    have hs := Finset.sum_le_sum (s := Finset.univ.erase m)
      (fun n hn => hp m n (Finset.mem_erase.mp hn).1.symm)
    rwa [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN.le, Nat.cast_one] at hs
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) fun m _ => h m)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

private theorem budget_lower (hN : 1 < N) {a : ℝ}
    (h : η * (N * ((N:ℝ)-1)) ≤ 4 * N * Real.sqrt N * a) :
    η * ((N:ℝ)-1) / (4 * Real.sqrt N) ≤ a := by
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hN
  apply (div_le_iff₀ (by positivity : 0 < 4 * Real.sqrt N)).mpr
  apply le_of_mul_le_mul_left _ hn
  linarith only [h]

/-- Eq. (38) from the source initial value problem and Eq. (20).
The interval solutions may have any common clock of values in `[0,1]`.
No global derivative, normalization or integral assumption is imposed. -/
theorem time_lower_bound (hN : 1 < N) (hT : 0 ≤ T)
    (hσ : ∀ u ∈ Ioo 0 T, σ u ∈ Icc (0:ℝ) 1)
    (hψ : ∀ m, Evolves (fun r => hamiltonian m (σ r)) (ψ m) T)
    (hinit : ∀ m, ψ m 0 = Uniform (Fin N))
    (hp : ∀ m n, m ≠ n → η ≤ 1 - ‖QInner (ψ m T) (ψ n T)‖^2) :
    η * ((N:ℝ)-1) / (4 * Real.sqrt N) ≤ T := by
  have h := pair_sum hN (v := fun m => ψ m T) (normalized_state hψ hinit hT) hp
  exact budget_lower hN (h.trans (separation_time hT hσ hψ hinit))

/-- Eq. (37) retains the integrated action of the marked term. It need
only have a continuous nonnegative coefficient during the experiment. -/
theorem action_lower_bound (hN : 1 < N) (hT : 0 ≤ T) (hc : ContinuousOn σ (Icc 0 T))
    (hσ : ∀ u ∈ Icc 0 T, 0 ≤ σ u)
    (hψ : ∀ m, Evolves (fun r => hamiltonian m (σ r)) (ψ m) T)
    (hinit : ∀ m, ψ m 0 = Uniform (Fin N))
    (hp : ∀ m n, m ≠ n → η ≤ 1 - ‖QInner (ψ m T) (ψ n T)‖^2) :
    η * ((N:ℝ)-1) / (4 * Real.sqrt N) ≤ ∫ u in (0:ℝ)..T, σ u := by
  have h := pair_sum hN (v := fun m => ψ m T) (normalized_state hψ hinit hT) hp
  exact budget_lower hN (h.trans (separation_action hT hc hσ hψ hinit))

/-- Per-instance readout implies the source's pairwise distinguishability
test with `η=1-4δ`, independently of the timing law. -/
theorem readout_separates {v : Fin N → QState (Fin N)}
    (hn : ∀ m, Normalized (v m)) (hδ : 0 ≤ δ)
    (hr : ∀ m, 1-δ ≤ BornProb (v m) m) (m n : Fin N) (hmn : m ≠ n) :
    1-4*δ ≤ 1 - ‖QInner (v m) (v n)‖^2 := by
  let w := fun m => (EuclideanSpace.equiv (Fin N) ℂ).symm (v m)
  let b := EuclideanSpace.basisFun (Fin N) ℂ
  have hw (j : Fin N) : ‖w j‖ = 1 := by
    rw [EuclideanSpace.norm_eq, show ∑ i, ‖(w j).ofLp i‖^2 = 1 from hn j, Real.sqrt_one]
  have hb (j : Fin N) : 1-δ ≤ markedReadout b j (w j) := by
    rw [markedReadout, show b = EuclideanSpace.basisFun (Fin N) ℂ from rfl,
      EuclideanSpace.basisFun_inner]
    exact hr j
  have h := overlap_norm_le_of_readout b hmn _ _ δ (hw m) (hw n) (hb m) (hb n)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  have he := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt hδ] at he
  exact sub_le_sub_left (he.trans_eq (by norm_num)) _

/-- Any timing law achieving a specified success for every marked item
pays the corresponding Eq. (38) lower bound. Only interval trajectories
and the physical coefficient range are needed. -/
theorem readout_time (hN : 1 < N) (hT : 0 ≤ T)
    (hσ : ∀ u ∈ Ioo 0 T, σ u ∈ Icc (0:ℝ) 1)
    (hψ : ∀ m, Evolves (fun r => hamiltonian m (σ r)) (ψ m) T)
    (hinit : ∀ m, ψ m 0 = Uniform (Fin N)) (hδ : 0 ≤ δ)
    (hr : ∀ m, 1-δ ≤ BornProb (ψ m T) m) :
    (1-4*δ) * ((N:ℝ)-1) / (4 * Real.sqrt N) ≤ T :=
  time_lower_bound hN hT hσ hψ hinit (readout_separates (v := fun m => ψ m T)
    (normalized_state hψ hinit hT) hδ hr)

/-- Success, positive distinguishability and the marked-action lower
bound for the very same local schedule. Any desired amplitude tolerance
below one half gives positive separation between all distinct answers. -/
theorem local_optimality (hN : 1 < N) {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1/2) :
    let T := localAdiabaticTime (ε/2) N
    let σ := clock (ε/2) N
    let η := 1 - 4*ε^2
    (∀ m : Fin N, 1-ε^2 ≤ BornProb (run m σ T) m) ∧ 0 < η ∧
      (∀ m n : Fin N, m ≠ n → η ≤ 1 - ‖QInner (run m σ T) (run n σ T)‖^2) ∧
      η * ((N:ℝ)-1) / (4 * Real.sqrt N) ≤ ∫ u in (0:ℝ)..T, σ u ∧
      (∫ u in (0:ℝ)..T, σ u) = T/2 := by
  intro T σ η
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have he : 0 < ε/2 := by positivity
  have ht := (local_elapsed_time_pos he hn).le
  have hc : Continuous σ := clock_continuous he hn
  have hh (m : Fin N) := (run_solves m hc T).1
  have hi (m : Fin N) := (run_solves m hc T).2
  have h (m : Fin N) : 1-ε^2 ≤ BornProb (run m σ T) m := (accurate_search hN m hε).2.2
  have hs := readout_separates (v := fun m => run m σ T)
    (normalized_state (ψ := fun m => run m σ) hh hi ht) (sq_nonneg ε) h
  exact ⟨h, by unfold η; nlinarith, hs,
    action_lower_bound (ψ := fun m => run m σ) hN ht hc.continuousOn
      (fun u _ => (clock_range he hn u).1) hh hi hs,
    clock_action he hn⟩

end Qatlib.Papers.LocAdiabSrch01.MainResults.Search
