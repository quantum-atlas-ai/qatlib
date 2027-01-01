/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushObservables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The first-order scalar correction assembled on the entire comparison spin

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- Unweighted kinetic charge on a single auxiliary edge. -/
def bondCost (m : ℕ) (g : ℕ → ℝ) (i : ℕ) :=
  stiffness m i*(g (i+1)-g i)^2

/-- First spatial moment of the kinetic energy, measured at the lower index. -/
def flux (m : ℕ) (g : ℕ → ℝ) := ∑ i ∈ range m, site m i*bondCost m g i

/-- All contributions to the first correction in a single finite-spin column. -/
def correction (m : ℕ) (α : ℝ) (g : ℕ → ℝ) :=
  weighted m (fun i => adjust α (site m i)) g+kineticSlope*flux m g

/-- Finite comparison form before replacing its level and correction by limits. -/
def packet (S : ℕ → ℝ) (n : ℕ) (g : ℕ → ℝ) :=
  bench (long n) (parameter S n) g+referenceLevel S reserveAt n*mass₁ (long n) g+
    core n*correction (long n) (detune S n) g

/-- Exact coefficientwise decomposition over the full finite spin. -/
theorem packet_eq (S : ℕ → ℝ) (n : ℕ) (g : ℕ → ℝ) :
    packet S n g =
      (∑ i ∈ range (long n+1), fullWeight S n i*g i^2) +
      ∑ i ∈ range (long n), fullFactor n i*bondCost (long n) g i := by
  have hh : (∑ i ∈ range (long n+1), fullWeight S n i*g i^2) =
      weighted (long n) (diagonal (long n) (parameter S n)) g+
        referenceLevel S reserveAt n*mass₁ (long n) g+
          core n*weighted (long n) (fun i => adjust (detune S n) (site (long n) i)) g := by
    simp only [weighted,mass₁,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [fullWeight,coord];ring
  have ht : (∑ i ∈ range (long n), fullFactor n i*bondCost (long n) g i) =
      Hermite.kinetic (long n) width g+core n*kineticSlope*flux (long n) g := by
    rw [flux,Hermite.kinetic,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [fullFactor,bondCost,stiffness,coord];ring
  rw [packet,bench,correction,hh,ht]
  ring

/-- Restriction of the corrected long form to exactly the physical vertices
and the bonds whose endpoints both lie in the physical interval. -/
def innerPacket (S : ℕ → ℝ) (n : ℕ) (g : ℕ → ℝ) :=
  (∑ i ∈ range (n+1), fullWeight S n (anchor n+i)*g (anchor n+i)^2)+
    ∑ i ∈ range n, fullFactor n (anchor n+i)*bondCost (long n) g (anchor n+i)

/-- Uniform error of removing *all* exterior contributions, valid at higher
orders too since the test columns have every polynomial moment. -/
theorem SmoothSpin.remove (h : SmoothSpin long V) (hs : NearTime S) (p : ℕ) :
    Rate p (fun n => packet S n (V n)-innerPacket S n (V n)) := by
  have hi := h.mass.trim (J := fun n => n+1) (fun _ => le_rfl) (fun n => Nat.le_succ n)
    (aligned_fits.mono fun _ hn => by omega) (full_growth hs) p
  have he := h.edges.trim (J := id) (fun n => Nat.le_succ _) (fun _ => le_rfl)
    (aligned_fits.mono fun _ hn => hn.le) factor_growth p
  refine (hi.add he).congr ?_
  filter_upwards with n
  rw [packet_eq,innerPacket,add_sub_add_comm]
  rfl

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
