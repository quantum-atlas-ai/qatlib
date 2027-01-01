/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Scan
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Packed finite-degree iteration on a hypergraph

The trigonometric lookup tables are shared with the two-site
algorithm. For each parent address, scan k = q−1 child addresses
and apply the binary powering routine to the resulting complex sum.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Scan

open Definitions Message.Loops
variable {p : ℕ} (k : ℕ) (β γ : Fin p → ℝ) (D : ℕ)

/-- A cosine lookup addresses the phase including the fixed parent. -/
theorem cosine_lookup (a : Bits p) (b : Paths p k) (v : Bits p → ℂ) :
    (lookup γ D (pairIndex a (pack (f β) v k b).1.1)).1 =
      (Real.cos (attached γ a b / Real.sqrt D) : ℂ) := by
  have he : dot (Gamma γ) a (pack (f β) v k b).1.1 = attached γ a b := by
    simp only [dot,attached,← pair_spin,(pack_spec β v k b).1]
  simp only [lookup,pair_dot,he]

/-- A sine lookup uses all q addresses at readout. -/
theorem sine_lookup (b : Paths p k) (v : Bits p → ℂ) :
    (lookup γ D (pack (f β) v k b).1.1).2 = (Real.sin (phase γ b / Real.sqrt D) : ℂ) := by
  have he : dot (Gamma γ) (pack (f β) v k b).1.1 (fun _ => false) = phase γ b := by
    have hz : spin false = 1 := rfl
    simp only [dot,phase,← pair_spin,(pack_spec β v k b).1,hz,mul_one]
  simp only [lookup,he]

/-- One incoming factor requests one XOR, one lookup and one
product after constructing the tuple data. -/
def incomingCell (F : Bits p → ℂ) (U : Bits p → ℂ × ℂ)
    (v : Bits p → ℂ) (a : Bits p) (b : Paths p k) :=
  let t := pack F v k b
  (t.1.2 * (U (pairIndex a t.1.1)).1,t.2+3)

/-- Compute one next table entry without storing any tuple table. -/
def advance (D : ℕ) (F : Bits p → ℂ) (U : Bits p → ℂ × ℂ)
    (v : Bits p → ℂ) (a : Bits p) :=
  let s := fold k (incomingCell k F U v a)
  let u := power s.1 (digits D) D
  (u.1,s.2+u.2)

/-- The computed entry is exactly Eq. (8.7). -/
theorem advance_spec (m : ℕ) (a : Bits p) :
    advance k D (f β) (lookup γ D) (message k β γ D m) a =
      (message k β γ D (m+1) a,work p (3*k+3) k + 2*digits D) := by
  let v := message k β γ D m
  have h := fold_spec k (3*k+3) (incomingCell k (f β) (lookup γ D) v a)
    (fun b => weight β v b * (Real.cos (attached γ a b / Real.sqrt D) : ℂ))
    (fun b => by
      simp only [incomingCell,cosine_lookup,(pack_spec β v k b).2.1,(pack_spec β v k b).2.2])
  unfold v at h
  simp only [advance,h,power_spec _ (show D < 2^digits D from
    Nat.lt_pow_succ_log_self (by decide) _),message]

/-- Count all rows including storing the results. -/
def passWork (p D : ℕ) := (2*4^p) * (work p (3*k+3) k + 2*digits D + 1)

/-- Only two buffers are needed during the p updates. -/
def passes (D : ℕ) (F : Bits p → ℂ) (U : Bits p → ℂ × ℂ) :
    ℕ → Banks (Bits p → ℂ)
  | 0 => Banks.init (fun _ => 1,2*4^p)
  | m+1 =>
    let b := passes D F U m
    b.write (tabulate (advance k D F U b.get.1))

/-- Both the full table and the counter after m passes. -/
theorem passes_spec (m : ℕ) :
    (passes k D (f β) (lookup γ D) m).get =
      (message k β γ D m,2*4^p + m * passWork k p D) := by
  induction m with
  | zero => rw [zero_mul,add_zero];rfl
  | succ m ih =>
    have hw : (passes k D (f β) (lookup γ D) m).work =
        2*4^p + m * passWork k p D := congrArg Prod.snd ih
    simp only [passes,Banks.get_write,ih,hw,tabulate_spec _ _ (advance_spec k β γ D m),
      passWork,Nat.succ_mul,add_assoc]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Scan
