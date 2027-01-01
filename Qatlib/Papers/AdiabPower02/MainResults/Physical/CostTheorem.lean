/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CostPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The simulation guarantee from ordinary approximations to h and f

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator
variable {n m r k b : ℕ} {T δ ε a s t : ℝ}


namespace Gates

namespace Cost

open Real
variable {w : Fin b → ℝ} {p : Network n m b} {f h : Reg n → ℝ} {c d L : ℕ}

variable {J K B : ℝ} {q : Network n m d} {u : Fin d → ℝ}

/-- The program length and the number of cost output bits both count. -/
def Within (p : Network n m b) (B : ℝ) :=
  (b:ℝ) ≤ B ∧ (p.program.length:ℝ) ≤ B

/-- Simulating an affine adiabatic computation with a fixed local alphabet.
For a fixed tolerance and fixed scale constants, any polynomial bound B in nT on
the two ordinary cost circuits yields a polynomial bound on the elementary gates.
The conclusion exhibits the actual data block and keeps every work wire clean. -/
theorem simulation (hn : 1 ≤ n) (ht : 1 ≤ T) (he : 0 < ε)
    (hj : 0 ≤ J) (hk : 0 ≤ K) (hh : ∀ x, |h x| ≤ J*n) (hf : ∀ x, |f x| ≤ K*(n:ℝ)^k)
    (hp : Evaluates p w h (tolerance T ε)) (hq : Evaluates q u f (tolerance T ε))
    (hb : Within p B) (hd : Within q B) :
    ∃ (r : ℕ) (gs : List (Gate n m)) (A : Matrix (Reg n) (Reg n) ℂ),
      0 < r ∧ (r:ℝ) ≤ steps J K T ε n k ∧
      (adiabaticGateWord h f T r r).length = 4*r ∧
      gs.length ≤ r * perStep p q r ε ∧
      (gs.length:ℝ) ≤ operations ε (n*T) (gridPolynomial J K ε (n*T) k) B ∧
      execute gs ∈ unitaryGroup (Basis n m) ℂ ∧ Clean gs A ∧ A ∈ unitaryGroup (Reg n) ℂ ∧
      ‖execute gs * embed n m - embed n m * target h f T‖ ≤ ε := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨r,hr,hs,hl,hi⟩ := grid hn' ht hj hk he hh hf
  obtain ⟨gs,A,hg,hu,hc,ha,hw⟩ := compile hp hq (by linarith) hr he hi
  refine ⟨r,gs,A,hr,hs,hl,hg,?_,hu,hc,ha,hw⟩
  have h1 := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n) ht
  have h2 := hs.trans (steps_le k hn' ht hj hk he)
  exact (Nat.cast_le.mpr hg).trans (total p q he h1 h2 hb.1 hd.1 hb.2 hd.2)

/-- The fixed-point version has an ordinary signed binary interface on each
cost. The only cost accuracy required is independent of the number of slices. -/
theorem fixed_point {a b c d : ℕ} {p : Network n m (b+b)} {q : Network n m (d+d)}
    (hn : 1 ≤ n) (ht : 1 ≤ T) (he : 0 < ε) (hj : 0 ≤ J) (hk : 0 ≤ K)
    (hh : ∀ x, |h x| ≤ J*n) (hf : ∀ x, |f x| ≤ K*(n:ℝ)^k)
    (hp : Evaluates p (binary b a) h (ε/(8*T))) (hq : Evaluates q (binary d c) f (ε/(8*T)))
    (hb : Within p B) (hd : Within q B) :
    ∃ gs : List (Gate n m),
      (gs.length:ℝ) ≤ operations ε (n*T) (gridPolynomial J K ε (n*T) k) B ∧
      execute gs ∈ unitaryGroup (Basis n m) ℂ ∧
      ‖execute gs * embed n m - embed n m * target h f T‖ ≤ ε := by
  obtain ⟨_,gs,_,_,_,_,_,hl,hu,_,_,hw⟩ := simulation hn ht he hj hk hh hf hp hq hb hd
  exact ⟨gs,hl,hu,hw⟩

end Cost

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
