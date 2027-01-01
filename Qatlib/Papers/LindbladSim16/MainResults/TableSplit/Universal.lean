/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.TableSplit.Price
public import Qatlib.Papers.LindbladSim16.MainResults.TableSplit.Rows

@[expose] public section

/-!
# Exact ordinary-gate budgets on every embedded truth table
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.TableSplit

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.GateBound

variable {W I J : Type} {n m a b k g : ℕ} {t : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise

variable {R S : Type} {p d : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Syndrome
open Qatlib.Papers.LindbladSim16.MainResults.SignLogic (Supported)

variable [Fintype W] [DecidableEq W]

/-- An explicit m/(1+log₂(m)) bound, stated without division. Here
m = 2^n. The named system wires remain outputs and every work wire
starts clean and is traced out at the end. -/
def Within (n : ℕ) (T : Module.End ℂ (Operator (dim W))) :=
  ∃ w g, (n+1)*w ≤ 7968*2^n ∧ (n+1)*g ≤ 32*TableSplit.coefficient*2^n ∧
    ∃ u : Program W (Fin w) g, (realize u).map = T

private theorem successor {x c : ℕ} (hn : 0 < n) (h : n*x ≤ c*2^n) :
    (n+1)*x ≤ 2*c*2^n := by
  refine (Nat.mul_le_mul_right x (show n+1 ≤ 2*n by omega)).trans ?_
  rw [mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ h

theorem at_split (e : Sites (p+a) ↪ W) (f : Table (p+a))
    (s : Fin (2^(p+a)) → SignCube W)
    (hs : ∀ j, Supported (Finset.univ.map e) (s j))
    (hr : ∀ j r, s j (e r) = family f j r)
    (hl : 8*2^a ≤ p+a) (hu : p+a < 16*2^a) (ht : 0 ≤ t) :
    Within (W:=W) (p+a) ((input s).spec.flow t ht) := by
  let L := splitRows e f s hs hr
  let T := Finset.univ.map (high e)
  have hp : Fintype.card (Reg p) = 2^p := by simp [Reg]
  have ht' : T.card = p := by simp [T]
  have ha : Fintype.card (Sites a) = a+1 := by simp [Sites]
  have hb : Fintype.card (Slot (Table a) (p+1)) = slots p a := by
    change Fintype.card ((Table a × Bool) × Fin (p+1)) = slots p a
    rw [Fintype.card_prod,Fintype.card_prod,table_count,Fintype.card_bool,Fintype.card_fin]
    rfl
  have h := L.program T (fun x => supports (high e) x)
    (by positivity) ht hp.le (by rw [ha]; omega)
  dsimp only at h
  rw [ht',hp,ha,hb] at h
  obtain ⟨g,hg,u,he⟩ := h
  obtain ⟨hw,hc⟩ := charged hl hu
  have hn : 0 < p+a := lt_of_lt_of_le (by positivity) hl
  have hb' := successor hn ((Nat.mul_le_mul_left (p+a) hg).trans hc)
  rw [←mul_assoc 2 16] at hb'
  exact ⟨_,g,successor hn hw,hb',u,he⟩

/-- Every truth table and every embedding have a concrete list of
two-body gates meeting the same fixed numerical coefficients. -/
theorem embedded (e : Sites n ↪ W) (f : Table n)
    (s : Fin (2^n) → SignCube W)
    (hs : ∀ j, Supported (Finset.univ.map e) (s j))
    (hr : ∀ j r, s j (e r) = family f j r) (hn : 8 ≤ n) (ht : 0 ≤ t) :
    Within (W:=W) n ((input s).spec.flow t ht) := by
  obtain ⟨p,a,rfl,hl,hu⟩ := choose_width hn
  exact at_split e f s hs hr hl hu ht

end Qatlib.Papers.LindbladSim16.MainResults.TableSplit
