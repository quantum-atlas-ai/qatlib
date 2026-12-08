/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryWirePermutation

@[expose] public section

/-!
# Routing an arbitrary two-qubit gate to adjacent rows

[AharonovEtAl2007Adiabatic], Section 4.1, replaces arbitrary
wire pairs by neighboring gates and SWAPs. Each replacement
restores the wire ordering before routing the next source gate.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Concepts.CircuitLang.WirePerm (permBijUni)
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- An ordered gate on neighboring rows of the logical register. -/
structure AdjacentPulse (n : ℕ) where
  /-- The gate with its local payload in increasing row order. -/
  gate : TwoQubitGate n
  /-- The gate's second row immediately follows its first row. -/
  adjacent : gate.i.val + 1 = gate.j.val

/-- The logical product of a list of neighboring gates in execution order. -/
def pulseProduct {n : ℕ} : List (AdjacentPulse n) → Matrix (CompBasis n) (CompBasis n) ℂ
  | [] => 1
  | p :: ps => pulseProduct ps * gateMatrix p.gate

/-- The later list multiplies on the left of the earlier list. -/
theorem pulse_product_append {n : ℕ} (ps qs : List (AdjacentPulse n)) :
    pulseProduct (ps ++ qs) = pulseProduct qs * pulseProduct ps := by
  induction ps with
  | nil => simp [pulseProduct]
  | cons p ps ih => simp [pulseProduct, ih, Matrix.mul_assoc]

/-- The row immediately preceding the second wire of a gate. -/
def beforeSecond {n : ℕ} (g : TwoQubitGate n) : Fin n :=
  ⟨g.j.val - 1, (Nat.sub_le _ _).trans_lt g.j.isLt⟩

/-- The preceding row is one smaller when the first wire lies above the second. -/
theorem before_second_next {n : ℕ} (g : TwoQubitGate n) (h : g.i.val < g.j.val) :
    (beforeSecond g).val + 1 = g.j.val := by
  dsimp only [beforeSecond]
  omega

/-- Swap the second wire with the preceding row. -/
def backSwap {n : ℕ} (g : TwoQubitGate n) (h : g.i.val < g.j.val) : AdjacentPulse n :=
  ⟨twoWireSwap (beforeSecond g) g.j (fun he => by
    have hh := congrArg Fin.val he
    have hn := before_second_next g h
    omega), before_second_next g h⟩

/-- Rename the target gate after moving its second wire back one row. -/
def moveBack {n : ℕ} (g : TwoQubitGate n) : TwoQubitGate n :=
  renameGate (Equiv.swap (beforeSecond g) g.j) g

/-- A nonadjacent gate keeps its first wire and moves its second wire back one place. -/
theorem move_back_wires {n : ℕ} (g : TwoQubitGate n) (h : g.i.val < g.j.val)
    (ha : g.i.val + 1 ≠ g.j.val) : (moveBack g).i = g.i ∧ (moveBack g).j = beforeSecond g := by
  have hn := before_second_next g h
  have hi : g.i ≠ beforeSecond g := fun he => by
    have hv := congrArg Fin.val he
    omega
  exact ⟨Equiv.swap_apply_of_ne_of_ne hi g.hij, Equiv.swap_apply_right _ _⟩

/-- Move an increasing pair together, execute its payload, then undo the adjacent SWAPs. -/
def routeIncreasing {n : ℕ} (g : TwoQubitGate n) (h : g.i.val < g.j.val) :
    List (AdjacentPulse n) :=
  if ha : g.i.val + 1 = g.j.val then [⟨g, ha⟩]
  else
    let p := backSwap g h
    let g' := moveBack g
    have hw := move_back_wires g h ha
    have hn := before_second_next g h
    have h' : g'.i.val < g'.j.val := by
      change (moveBack g).i.val < (moveBack g).j.val
      rw [hw.1, hw.2]
      omega
    p :: (routeIncreasing g' h' ++ [p])
termination_by g.j.val - g.i.val
decreasing_by
  rw [hw.1, hw.2]
  omega

/-- Conjugating the relocated gate by the adjacent SWAP restores the exact source gate. -/
private theorem back_swap_restores {n : ℕ} (g : TwoQubitGate n) (h : g.i.val < g.j.val) :
    gateMatrix (backSwap g h).gate * gateMatrix (moveBack g) * gateMatrix (backSwap g h).gate =
      gateMatrix g := by
  let i := beforeSecond g
  let e := Equiv.swap i g.j
  let p := (backSwap g h).gate
  have hij : i ≠ g.j := (backSwap g h).gate.hij
  have hp : p = twoWireSwap i g.j hij := rfl
  have hperm := rename_gate_conjugation e g
  change _ = gateMatrix (moveBack g) at hperm
  rw [← two_wire_swap_matrix i g.j hij, two_wire_swap_adjoint i g.j hij] at hperm
  have hsq : gateMatrix p * gateMatrix p = 1 := by
    have hu : gateMatrix p ∈ Matrix.unitaryGroup (CompBasis n) ℂ := by
      rw [hp, two_wire_swap_matrix]
      exact permBijUni _
    have he := Matrix.mem_unitaryGroup_iff'.mp hu
    have hs : (gateMatrix p)ᴴ = gateMatrix p := by rw [hp, two_wire_swap_adjoint]
    rw [Matrix.star_eq_conjTranspose, hs] at he
    exact he
  change gateMatrix p * gateMatrix g * gateMatrix p = gateMatrix (moveBack g) at hperm
  change gateMatrix p * gateMatrix (moveBack g) * gateMatrix p = _
  rw [← hperm]
  calc
    _ = (gateMatrix p * gateMatrix p) * gateMatrix g * (gateMatrix p * gateMatrix p) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hsq, Matrix.one_mul, Matrix.mul_one]

/-- Routing the increasing pair is exact and uses at most twice its original wire separation. -/
private theorem route_increasing_verified {n : ℕ} (g : TwoQubitGate n) (h : g.i.val < g.j.val) :
    pulseProduct (routeIncreasing g h) = gateMatrix g ∧
      (routeIncreasing g h).length ≤ 2 * (g.j.val - g.i.val) - 1 := by
  induction hd : g.j.val - g.i.val using Nat.strong_induction_on generalizing g with
  | h d ih =>
    rw [routeIncreasing]
    split
    next ha =>
      have hz : d = 1 := by omega
      simp [pulseProduct, hz]
    next ha =>
      let g' := moveBack g
      let p := backSwap g h
      have hw := move_back_wires g h ha
      have hn := before_second_next g h
      have hs : g'.i.val < g'.j.val := by
        change (moveBack g).i.val < (moveBack g).j.val
        rw [hw.1, hw.2]
        omega
      have hl : g'.j.val - g'.i.val < d := by
        change (moveBack g).j.val - (moveBack g).i.val < d
        rw [hw.1, hw.2]
        omega
      obtain ⟨hm, hlen⟩ := ih _ hl g' hs rfl
      change pulseProduct (p :: (routeIncreasing g' hs ++ [p])) = gateMatrix g ∧
        (p :: (routeIncreasing g' hs ++ [p])).length ≤ 2 * d - 1
      constructor
      · simp only [pulseProduct, pulse_product_append, Matrix.one_mul, hm]
        exact back_swap_restores g h
      · change (routeIncreasing g' hs).length ≤ _ at hlen
        change (moveBack g).j.val - (moveBack g).i.val < d at hl
        have hrel : g'.j.val - g'.i.val + 1 = g.j.val - g.i.val := by
          change (moveBack g).j.val - (moveBack g).i.val + 1 = _
          rw [hw.1, hw.2]
          omega
        simp only [List.length_cons, List.length_append, List.length_nil]
        omega

/-- Route either order of source endpoint addresses to the increasing adjacent convention. -/
def routePulse {n : ℕ} (g : TwoQubitGate n) : List (AdjacentPulse n) :=
  if h : g.i.val < g.j.val then routeIncreasing g h
  else
    routeIncreasing (reverseGate g) (by
      have hne : g.i.val ≠ g.j.val := fun he => g.hij (Fin.ext he)
      change g.j.val < g.i.val
      omega)

/-- A gate replacement preserves the full matrix, including restoration of every wire. -/
theorem route_pulse_matrix {n : ℕ} (g : TwoQubitGate n) :
    pulseProduct (routePulse g) = gateMatrix g := by
  unfold routePulse
  split
  · exact (route_increasing_verified _ _).1
  · rw [(route_increasing_verified _ _).1, reverse_gate_matrix]

/-- Each original gate needs at most twice the register width many neighboring pulses. -/
theorem route_pulse_count {n : ℕ} (g : TwoQubitGate n) : (routePulse g).length ≤ 2 * n := by
  have hb (k : TwoQubitGate n) (hk : k.i.val < k.j.val) : (routeIncreasing k hk).length ≤ 2 * n := by
    have hv := (route_increasing_verified k hk).2
    have hw := k.j.isLt
    omega
  unfold routePulse
  split <;> exact hb _ _

/-- Replacing the finite sequence of source gates preserves their execution order. -/
def routePulses {n : ℕ} (gates : List (TwoQubitGate n)) : List (AdjacentPulse n) :=
  gates.flatMap routePulse

/-- The matrix of the routed list is exactly the chronological product of source gates. -/
theorem route_pulses_fold {n : ℕ} (gates : List (TwoQubitGate n))
    (A : Matrix (CompBasis n) (CompBasis n) ℂ) :
    pulseProduct (routePulses gates) * A = gates.foldl (fun M g => gateMatrix g * M) A := by
  induction gates generalizing A with
  | nil => simp [routePulses, pulseProduct]
  | cons g gs ih =>
    simp only [routePulses, List.flatMap_cons, pulse_product_append, route_pulse_matrix,
      List.foldl_cons, Matrix.mul_assoc]
    exact ih _

/-- Routing a list of gates enlarges it by at most twice the register width. -/
theorem route_pulses_count {n : ℕ} (gates : List (TwoQubitGate n)) :
    (routePulses gates).length ≤ 2 * n * gates.length := by
  induction gates with
  | nil => simp [routePulses]
  | cons g gs ih =>
    change (routePulse g ++ routePulses gs).length ≤ 2 * n * (g :: gs).length
    rw [List.length_append, List.length_cons, Nat.mul_succ]
    exact (Nat.add_le_add (route_pulse_count g) ih).trans_eq (Nat.add_comm _ _)

/-- Every source gate gives at least one physical neighboring pulse. -/
theorem route_pulse_pos {n : ℕ} (g : TwoQubitGate n) : 0 < (routePulse g).length := by
  have hp (q : TwoQubitGate n) (hq : q.i.val < q.j.val) : 0 < (routeIncreasing q hq).length := by
    rw [routeIncreasing]
    split <;> simp
  unfold routePulse
  split <;> exact hp _ _

/-- Routing any nonempty source circuit gives a nonempty list of neighboring pulses. -/
theorem route_pulses_pos {n : ℕ} (gates : List (TwoQubitGate n)) (h : 0 < gates.length) :
    0 < (routePulses gates).length := by
  cases gates with
  | nil => simp at h
  | cons g gs =>
    change 0 < (routePulse g ++ routePulses gs).length
    rw [List.length_append]
    exact (route_pulse_pos g).trans_le (Nat.le_add_right _ _)

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
