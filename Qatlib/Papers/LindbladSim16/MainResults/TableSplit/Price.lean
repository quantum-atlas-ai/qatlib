/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.TableSplit.Scale
public import Qatlib.Papers.LindbladSim16.MainResults.Syndrome.Compile

@[expose] public section

/-!
# Explicit gate and workspace coefficients at the chosen split
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.TableSplit

open Qatlib.Papers.LindbladSim16.MainResults

variable {n p a b d : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Syndrome

/-- Coefficient of the 2^p term in the gate count. -/
def coefficient := 196858+428*Wires.cellPrice+Native.denseCost 1

private theorem accounting (m r c u v : ℕ) (hm : 0 < m)
    (hb : b ≤ 32*m) (hr : b*r ≤ 32*m) (hv : b*v ≤ 196608*m) :
    let k := (m-1+m*2)+(50*m+b*(r*3+2))+1
    let w := 2+(m+b*r)+k
    w ≤ 249*m ∧ w+(2*(c*k)+1+(m*u+b*v)) ≤ (196858+428*c+u)*m := by
  intro k w
  have hk : k ≤ 214*m := by
    unfold k
    rw [Nat.mul_add,←Nat.mul_assoc b r]
    omega
  have hw : w ≤ 249*m := by unfold w; omega
  refine ⟨hw,?_⟩
  have hc := Nat.mul_le_mul_left c hk
  nlinarith only [hw,hc,hv,hm]

theorem per_prefix (hl : 8*2^a ≤ p+a) (hu : p+a < 16*2^a) :
    work p (2^p) (slots p a) (a+1) ≤ 249*2^p ∧
      cost p (2^p) (slots p a) (a+1) ≤ coefficient*2^p := by
  obtain ⟨hb,hr,hv⟩ := envelopes hl hu
  exact accounting (2^p) (a+1) Wires.cellPrice (Native.denseCost 1)
    (Native.denseCost (a+1)) (Nat.two_pow_pos p) hb hr hv

theorem scale {g c : ℕ} (hg : g ≤ c*2^p) (hu : p+a < 16*2^a) :
    (p+a)*g ≤ 16*c*2^(p+a) := by
  refine (Nat.mul_le_mul hu.le hg).trans_eq ?_
  rw [pow_add]
  ring

/-- The number of ordinary gates is O(m/log m) and so is the
number of work wires, for m = 2^(p+a). -/
theorem charged (hl : 8*2^a ≤ p+a) (hu : p+a < 16*2^a) :
    (p+a)*work p (2^p) (slots p a) (a+1) ≤ 3984*2^(p+a) ∧
      (p+a)*cost p (2^p) (slots p a) (a+1) ≤ 16*coefficient*2^(p+a) := by
  obtain ⟨hw,hg⟩ := per_prefix hl hu
  exact ⟨scale hw hu,scale hg hu⟩

end Qatlib.Papers.LindbladSim16.MainResults.TableSplit
