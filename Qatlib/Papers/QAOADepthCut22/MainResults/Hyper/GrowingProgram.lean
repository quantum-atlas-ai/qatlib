/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.PrefixScan
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.FiniteWork
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Computing the large-degree coefficient by p+1 path scans

Start with the symmetric histories. Pass t+1 admits one additional
mismatch level. Every pass reuses two matrix banks and powers the
previous entries only once. The final reading uses power q, unlike
the q−1 powers in the preceding passes.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Growing

open Definitions Message.Loops
variable {p : ℕ} (binary : Bool) (k : ℕ) (β γ : Fin p → ℝ)

/-- Alternating updates of two matrix banks. -/
def passes : ℕ → Banks (Square p)
  | 0 => Banks.init (gather β 0 fun _ => (1,0))
  | t+1 =>
    let b := passes t
    b.write (advance binary k β γ t b.get.1)

/-- The first t+1 scans include the one-time initialization. -/
def passTotal (p t : ℕ) :=
  (Message.histories p 0).card * denseCells p 0 + ∑ j ∈ Finset.range t, stepWork binary k p j

/-- A readout uses the central row and entrywise powers of order q. -/
def read (M : Square p) :=
  let z := sum (2*p+1) fun i =>
    let x := raiseEntry binary (k+1) (M (Message.middle p) i)
    ((Gamma γ i : ℂ) * x.1, x.2+1)
  (Complex.I / (Real.sqrt (2*((k:ℝ)+1)) : ℂ) * z.1,z.2+1)

/-- Use the last updated matrix in the readout. -/
def evaluate :=
  let b := passes binary k β γ p
  let y := read binary k γ b.get.1
  (y.1,b.work+y.2)

/-- Full operation count in the selected arithmetic model. -/
def total (p : ℕ) :=
  passTotal binary k p p + ((2*p+1) * (powerCharge binary (k+1)+2)+1)

/-- The readout computes Eq. (8.10) from the final matrix. -/
theorem read_spec :
    read binary k γ (correlation k β γ p) =
    (infiniteValue k β γ,(2*p+1) * (powerCharge binary (k+1)+2)+1) := by
  let f := fun i => (Gamma γ i : ℂ) * correlation k β γ p (Message.middle p) i ^ (k+1)
  have he := sum_spec (fun i => (f i,powerCharge binary (k+1)+1)) f (fun _ => rfl)
  unfold f at he
  simp only [read,raiseEntry_spec,he]
  rfl

variable [NeZero k]

/-- The computed table and its operation count after any prefix. -/
theorem passes_spec {t : ℕ} (ht : t ≤ p) :
    (passes binary k β γ t).get =
      (prefixMatrix k β γ t,passTotal binary k p t) := by
  induction t with
  | zero =>
    rw [passes,Banks.get_init,initial k β γ,passTotal,Finset.range_zero,Finset.sum_empty,add_zero]
  | succ t ih =>
    have he := ih (by omega)
    have hw : (passes binary k β γ t).work = passTotal binary k p t := congrArg Prod.snd he
    rw [passes,Banks.get_write,he,hw,advance_spec binary k β γ ht]
    simp only [passTotal,Finset.sum_range_succ,add_assoc]

/-- Exact value and work of the full streamed program. -/
theorem evaluate_spec :
    evaluate binary k β γ = (infiniteValue k β γ,total binary k p) := by
  have he := passes_spec binary k β γ le_rfl
  have hw : (passes binary k β γ p).work = passTotal binary k p p := congrArg Prod.snd he
  simp only [evaluate,he,hw,prefix_final,read_spec,total]

/-- The finite-degree program converges to the output of the
streamed large-degree program, holding all angles fixed. -/
theorem limit_program :
    Filter.Tendsto (fun D => (Scan.evaluate k β γ D).1)
      Filter.atTop (nhds (evaluate binary k β γ).1) := by
  simp only [Scan.evaluate_spec,evaluate_spec]
  exact degree_limit k β γ

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Growing
