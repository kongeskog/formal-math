/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Nc.Tape.Run

/-!
# Places of letters in runs and in the code of the inputs
-/

set_option linter.unusedSectionVars false

namespace Nc

section Emit

variable {Γ S J : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]

theorem emit_append (o₁ o₂ : List (Letter S J Γ)) (z : Ch S J) :
    emit (o₁ ++ o₂) z = emit o₁ z ++ emit o₂ z := by
  simp [emit, List.reduceOption_append, proj_append]

@[simp] theorem emit_nil (z : Ch S J) : emit ([] : List (Letter S J Γ)) z = [] := rfl

@[simp] theorem emit_none (z : Ch S J) : emit ([none] : List (Letter S J Γ)) z = [] := rfl

theorem emit_some (z z' : Ch S J) (γ : Γ) :
    emit ([some (z', γ)] : List (Letter S J Γ)) z = if z' = z then [γ] else [] := by
  unfold emit
  rw [List.reduceOption_cons_of_some, List.reduceOption_nil, proj_cons, proj_nil]

theorem length_emit_le (o : List (Letter S J Γ)) (z : Ch S J) : (emit o z).length ≤ o.length := by
  have h1 := sum_length_proj o.reduceOption
  have h2 := List.reduceOption_length_le o
  exact (Finset.single_le_sum (f := fun z => (proj o.reduceOption z).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ z)).trans (h1.le.trans h2)

/-- The letter that is emitted at a step sits at the place counted before the step. -/
theorem emit_getElem (o : List (Letter S J Γ)) (z : Ch S J) (τ : ℕ) (γ : Γ) (h : o[τ]? = some (some (z, γ))) :
    (emit o z)[(emit (o.take τ) z).length]? = some γ := by
  have hτ : τ < o.length := (List.getElem?_eq_some_iff.1 h).1
  have ho : o = o.take τ ++ ([some (z, γ)] ++ o.drop (τ + 1)) := by
    conv_lhs => rw [← List.take_append_drop τ o, List.drop_eq_getElem_cons hτ]
    rw [(List.getElem?_eq_some_iff.1 h).2]
    rfl
  conv_lhs => rw [ho]
  rw [emit_append, emit_append, emit_some, if_pos rfl, List.take_append_of_le_length (by simp; omega),
    List.take_take, min_self, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

/-- Every letter of a channel is emitted at some step. -/
theorem exists_emit (o : List (Letter S J Γ)) (z : Ch S J) (p : ℕ) (hp : p < (emit o z).length) :
    ∃ τ γ, τ < o.length ∧ o[τ]? = some (some (z, γ)) ∧ (emit (o.take τ) z).length = p := by
  induction o using List.reverseRecOn with
  | nil => simp at hp
  | append_singleton o a ih =>
    by_cases h : p < (emit o z).length
    · obtain ⟨τ, γ, h1, h2, h3⟩ := ih h
      refine ⟨τ, γ, by simp; omega, ?_, ?_⟩
      · rw [List.getElem?_append_left h1, h2]
      · rw [List.take_append_of_le_length h1.le, h3]
    · rw [emit_append, List.length_append] at hp
      rcases a with _ | ⟨z', γ⟩
      · simp at hp
        omega
      · rw [emit_some] at hp
        split_ifs at hp with hz
        · subst hz
          refine ⟨o.length, γ, by simp, by simp, ?_⟩
          rw [List.take_append_of_le_length le_rfl, List.take_length]
          simp at hp
          omega
        · simp at hp
          omega

end Emit

section Code

variable {Γ : Type*}

theorem eq_of_prefix (l m : List Γ)
    (h : ∀ p ≤ m.length, (l.map some ++ [none])[p]? = (m.map some ++ [none])[p]?) : l = m := by
  induction m generalizing l with
  | nil =>
    cases l with
    | nil => rfl
    | cons a l =>
      have := h 0 (by simp)
      simp at this
  | cons b m ih =>
    have h0 := h 0 (by simp)
    cases l with
    | nil => simp at h0
    | cons a l =>
      simp at h0
      subst h0
      rw [ih l fun p hp => ?_]
      have := h (p + 1) (by simpa using hp)
      simpa using this

/-- The one-hot code of a word with an end marker. -/
def code1 [DecidableEq Γ] (N : ℕ) (u : List Γ) (p : Fin N × Option Γ) : Bool :=
  (u.map some ++ [none])[p.1.1]? = some p.2

end Code

end Nc
