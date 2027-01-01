/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.ForkInputs
public import Qatlib.Papers.RiemannQITE25.MainResults.TreeCapacity

@[expose] public section

/-!
# Tests of a joint erasure branch at a stored flag

For a fixed join, the four logical addresses of the test have
unmatched leaves outside its subtree. A fifth, off-code input changes
just the target bit. The exchange identity across two component cuts
determines its amplitude at the reset output.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.ForkTest

open FlagTree ForkInputs FlagObstruction WireSeparation TreeCapacity RecordPartition

variable {W : Type} [DecidableEq W] {T : FlagTree.Tree W} {j : Fork W}

/-- Input for two chosen control values and a separate flag value. -/
def input (j : Fork W) (u : Pair) (b : Bool) : Bits W := fun i =>
  if i = j.tip then b else if i ∈ j.left then u.1 else if i ∈ j.right then u.2 else false

/-- Leave only the original data bits after resetting the work bits. -/
def output (T : FlagTree.Tree W) (j : Fork W) (u : Pair) : Bits W :=
  fun i => if i ∈ leaves T then input j u false i else false

/-- Every diagonal test is an entry of the encoded logical channel, with
the intended flag defined by the two children. -/
theorem physical (hv : Valid T) (hj : j ∈ joins T) (u : Pair) :
    ∃ a : Address T, stored T a = input j u (u.1 && u.2) ∧ clean T a = output T j u := by
  obtain ⟨hd,hl,hr,_,ht⟩ := sectors hv hj
  obtain ⟨a,ha⟩ := realize hv hj u
  have he : stored T a = input j u (u.1 && u.2) := by
    funext i
    by_cases h : i = j.tip
    · rcases u with ⟨b,c⟩
      cases b <;> cases c <;> simp [stored,ha,pattern,input,h,hl,hr]
    by_cases h₁ : i ∈ j.left
    · have h₂ := Finset.disjoint_left.mp hd h₁
      rcases u with ⟨b,c⟩
      cases b <;> cases c <;> simp [stored,ha,pattern,input,h,h₁,h₂]
    · rcases u with ⟨b,c⟩
      cases b <;> cases c <;> simp [stored,ha,pattern,input,h,h₁]
  refine ⟨a,he,?_⟩
  funext i
  rw [clean_eq hv,he]
  by_cases h : i = j.tip
  · simp [output,h,ht]
  · simp [output,input,h]

private theorem left {S : Finset W} (hl : j.left ⊆ S) (hr : Disjoint S j.right)
    (ht : j.tip ∉ S) (u v : Pair) (b c : Bool) :
    take S (input j u b) (input j v c) = input j (u.1,v.2) c := by
  funext i
  by_cases h : i = j.tip
  · simp [WireSeparation.take,input,h,ht]
  by_cases h₁ : i ∈ j.left
  · simp [WireSeparation.take,input,h,h₁,hl h₁]
  by_cases h₂ : i ∈ j.right
  · have h₃ : i ∉ S := fun hi => Finset.disjoint_left.mp hr hi h₂
    simp [WireSeparation.take,input,h,h₁,h₂,h₃]
  · simp [WireSeparation.take,input,h,h₁,h₂]

private theorem right {S : Finset W} (hr : j.right ⊆ S) (hl : Disjoint S j.left)
    (ht : j.tip ∉ S) (u v : Pair) (b c : Bool) :
    take S (input j u b) (input j v c) = input j (v.1,u.2) c := by
  funext i
  by_cases h : i = j.tip
  · simp [WireSeparation.take,input,h,ht]
  by_cases h₁ : i ∈ j.left
  · have h₃ : i ∉ S := fun hi => Finset.disjoint_left.mp hl hi h₁
    simp [WireSeparation.take,input,h,h₁,h₃]
  by_cases h₂ : i ∈ j.right
  · simp [WireSeparation.take,input,h,h₁,h₂,hr h₂]
  · simp [WireSeparation.take,input,h,h₁,h₂]

private theorem out {S : Finset W} {u v w : Pair}
    (he : take S (input j u false) (input j v false) = input j w false) :
    take S (output T j u) (output T j v) = output T j w := by
  funext i
  by_cases hi : i ∈ leaves T
  · simpa [WireSeparation.take,output,hi] using congrFun he i
  · simp [WireSeparation.take,output,hi]

/-- Restriction to the indicated input and matching clean output. -/
def response (T : FlagTree.Tree W) (j : Fork W) (M : Map W) (u : Pair) (b : Bool) : ℂ :=
  M (output T j u) (input j u b)

variable [Fintype W]

/-- The two child cuts give two entry identities, without any assumption
on gate placement inside the separate components. -/
theorem exchanges (T : FlagTree.Tree W) {M : Map W} {p : W → W}
    (hs : ∀ S, Respects p S → Separate S M) (h : load p j = 0) :
    let F := response T j M
    F (true,true) true * F (false,false) false = F (true,false) false * F (false,true) true ∧
    F (false,true) true * F (false,false) false = F (false,true) false * F (false,false) true := by
  obtain ⟨hl,hl',hr,hr'⟩ := cuts h
  have l := left (covers p _) hl hl'
  have r := right (covers p _) hr hr'
  have o₁ (u v : Pair) := out (T := T) (l u v false false)
  have o₂ (u v : Pair) := out (T := T) (r u v false false)
  dsimp only [response]
  constructor
  · rw [hs _ (respects p j.left),l,l,o₁,o₁]
  · rw [hs _ (respects p j.right),r,r,o₂,o₂]

end Qatlib.Papers.RiemannQITE25.MainResults.ForkTest
