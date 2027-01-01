/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.LeftSign
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeAmplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A transverse spin formula at an arbitrary interior binomial bias
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

open QuantumSpike (average generator root root_pos root_sq mass_pos occupied vacant
  occupied_average vacant_average dress)
variable {f : ℕ → ℝ}

/-- A binomial edge product reduces exactly to the mass on one fewer spin. -/
theorem weighted_edge (hp : p ∈ Set.Ioo (0:ℝ) 1) (hi : i ≤ n) :
    edge (n+1) i*root (n+1) p i*root (n+1) p (i+1) =
      ((n:ℝ)+1)*spread p*mass n p i := by
  have h₀ := root_pos hp (by omega : i ≤ n+1)
  have h₁ := root_pos hp (by omega : i+1 ≤ n+1)
  have h₂ := spread_pos hp
  have h₃ := mass_pos hp hi
  have h₄ : 0 ≤ (n:ℝ)+1-i := sub_nonneg.mpr (by exact_mod_cast (show i ≤ n+1 by omega))
  apply (sq_eq_sq₀ (by unfold edge; positivity) (by positivity)).mp
  simp only [mul_pow,root_sq hp (by omega : i ≤ n+1),root_sq hp (by omega : i+1 ≤ n+1),
    edge,Nat.cast_succ,sq_sqrt (mul_nonneg (by positivity : 0 ≤ (i:ℝ)+1) h₄),spread_sq hp]
  have he := congrArg₂ (· * ·) (occupied n i p) (vacant hi p)
  linarith only [he]

/-- Exact transverse expectation of the dressed vector, without normalization. -/
theorem dressed_spin (hp : p ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) (f : ℕ → ℝ) :
    mean (dress (n+1) p f) (spinSx (n+1)) =
      ((n:ℝ)+1)*spread p * average n p (fun i => f i*f (i+1)) := by
  rw [Inertia.transverse,average,← Fin.sum_univ_eq_sum_range,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [dress,Fin.val_castSucc,Fin.val_succ]
  rw [← mul_assoc _ _ (f _*f _),← weighted_edge hp (Nat.le_of_lt_succ i.isLt)]
  ring

private theorem cross_term (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    average (n+1) p (fun i => (((n:ℝ)+1-i)*p+i*(1-p))*f i^2)-
      average (n+1) p (fun i => f i*generator (n+1) p f i) =
    2*((n:ℝ)+1)*(p*(1-p))*average n p (fun i => f i*f (i+1)) := by
  have he := vacant_average n p (fun i => p*(f i*f (i+1)))
  have hf := occupied_average n p (fun i => (1-p)*(f (i-1)*f i))
  simp only [Nat.add_sub_cancel] at hf
  have hh : average (n+1) p (fun i => (((n:ℝ)+1-i)*p+i*(1-p))*f i^2)-
      average (n+1) p (fun i => f i*generator (n+1) p f i) =
    average (n+1) p (fun i => ((n:ℝ)+1-i)*(p*(f i*f (i+1))))+
    average (n+1) p (fun i => i*((1-p)*(f (i-1)*f i))) := by
    simp only [average,← sum_sub_distrib,← sum_add_distrib,generator,Nat.cast_succ]
    exact sum_congr rfl fun i _ => by ring
  rw [hh,he,hf]
  simp only [average,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- The transverse expectation is the diagonal tangent minus the
positive Dirichlet part, in the one-bit fluctuation units. -/
theorem spin_transform (hp : p ∈ Set.Ioo (0:ℝ) 1) (hn : 0 < n) (f : ℕ → ℝ) :
    2*spread p*mean (dress n p f) (spinSx n) =
    average n p (fun i => (((n:ℝ)-i)*p+i*(1-p))*f i^2)-
      average n p (fun i => f i*generator n p f i) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [dressed_spin hp,Nat.cast_succ,cross_term]
    linarith only [congrArg (fun z => 2*((n:ℝ)+1)*average n p (fun i => f i*f (i+1))*z)
      (spread_sq hp)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
