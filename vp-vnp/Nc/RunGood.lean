/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Nc.RunWord

/-!
# Certificates of matched runs

A run of an automaton on tapes and one input word is certified by the states, the places of the
heads and the contents of the tapes. The certificate of a run is unique, and it exists if and only
if the run is matched.
-/

set_option linter.unusedSectionVars false

namespace Nc

open Finset

section Path

variable {F : Type*} [CommRing F] {Q A : Type*} [Fintype Q] [DecidableEq Q]

/-- An entry of a product of matrices is a sum over paths. -/
theorem prod_ofFn_apply (mu : A → Matrix Q Q F) (t : ℕ) (o : Fin t → A) (i e : Q) :
    ((List.ofFn o).map mu).prod i e = ∑ q : Fin (t + 1) → Q,
      if q 0 = i ∧ q (Fin.last t) = e then ∏ τ : Fin t, mu (o τ) (q τ.castSucc) (q τ.succ) else 0 := by
  induction t generalizing i with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) Q).symm.sum_comp]
    simp only [List.ofFn_zero, List.map_nil, List.prod_nil, Matrix.one_apply, Finset.univ_eq_empty,
      Finset.prod_empty, Equiv.funUnique_symm_apply, uniqueElim_const]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  | succ t ih =>
    have hR : (∑ q : Fin (t + 1 + 1) → Q, if q 0 = i ∧ q (Fin.last (t + 1)) = e then
        ∏ τ : Fin (t + 1), mu (o τ) (q τ.castSucc) (q τ.succ) else 0) =
        ∑ q : Fin (t + 1) → Q, if q (Fin.last t) = e then
          mu (o 0) i (q 0) * ∏ τ : Fin t, mu (o τ.succ) (q τ.castSucc) (q τ.succ) else 0 := by
      rw [← (Fin.consEquiv (fun _ => Q)).sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Fin.consEquiv_apply, Fin.cons_zero, true_and, Fin.prod_univ_succ, Fin.castSucc_zero,
          Fin.cons_succ, ← Fin.succ_last, ← Fin.succ_castSucc]
      · intro b _ hb
        refine Finset.sum_eq_zero fun q _ => if_neg ?_
        rintro ⟨h, -⟩
        exact hb (by simpa using h)
      · intro h
        exact absurd (mem_univ _) h
    rw [List.ofFn_succ, List.map_cons, List.prod_cons, Matrix.mul_apply, hR]
    simp only [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single (q 0)]
    · simp only [true_and, mul_ite, mul_zero]
    · intro b _ hb
      rw [if_neg (fun h => hb h.1.symm), mul_zero]
    · intro h
      exact absurd (mem_univ _) h

end Path

variable {Γ S Q : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]
variable {t N : ℕ}

/-- The conditions on a certificate: `o` letters, `q` states, `P` places, `c` contents; `x` is the code. -/
structure Good (i e : Q) (x : Fin N × Option Γ → Bool) (o : Fin t → Letter S Unit Γ)
    (q : Fin (t + 1) → Q) (P : Ch S Unit → Fin (t + 1) → Fin (t + 1))
    (c : S → Fin (t + 1) → Option Γ) : Prop where
  first : q 0 = i
  last : q (Fin.last t) = e
  zero : ∀ z, (P z 0).1 = 0
  step : ∀ z τ, (P z (Fin.succ τ)).1 = (P z (Fin.castSucc τ)).1 + (emit [o τ] z).length
  write : ∀ s b τ γ, o τ = some (.tp s b, γ) → c s (P (.tp s b) (Fin.castSucc τ)) = some γ
  blank : ∀ s b p, P (.tp s b) (Fin.last t) ≤ p → c s p = none
  read : ∀ τ γ, o τ = some (.inp (), γ) →
    ∃ h : (P (.inp ()) (Fin.castSucc τ)).1 < N, x (⟨_, h⟩, some γ) = true
  sep : ∃ h : (P (.inp ()) (Fin.last t)).1 < N, x (⟨_, h⟩, none) = true

variable {i e : Q} {u : List Γ} {o : Fin t → Letter S Unit Γ} {q : Fin (t + 1) → Q}

section Forward

variable {P : Ch S Unit → Fin (t + 1) → Fin (t + 1)} {c : S → Fin (t + 1) → Option Γ}

theorem emit_take_succ (o : Fin t → Letter S Unit Γ) (z : Ch S Unit) (τ : Fin t) :
    (emit ((List.ofFn o).take (τ + 1)) z).length =
      (emit ((List.ofFn o).take τ) z).length + (emit [o τ] z).length := by
  rw [List.take_add_one, emit_append, List.length_append]
  simp

theorem Good.place {x : Fin N × Option Γ → Bool} (h : Good i e x o q P c) (z : Ch S Unit)
    (τ : Fin (t + 1)) : (P z τ).1 = (emit ((List.ofFn o).take τ) z).length := by
  induction τ using Fin.induction with
  | zero => simp [h.zero]
  | succ τ ih => rw [h.step, ih, Fin.val_succ, emit_take_succ, Fin.val_castSucc]

theorem Good.place_last {x : Fin N × Option Γ → Bool} (h : Good i e x o q P c) (z : Ch S Unit) :
    (P z (Fin.last t)).1 = (emit (List.ofFn o) z).length := by
  rw [h.place, Fin.val_last, List.take_of_length_le (by simp)]

theorem Good.contents {x : Fin N × Option Γ → Bool} (h : Good i e x o q P c) (s : S) (b : Bool)
    (p : Fin (t + 1)) : c s p = (emit (List.ofFn o) (.tp s b))[p.1]? := by
  by_cases hp : p.1 < (emit (List.ofFn o) (.tp s b)).length
  · obtain ⟨τ, γ, h1, h2, h3⟩ := exists_emit _ _ _ hp
    rw [List.length_ofFn] at h1
    have ho : o ⟨τ, h1⟩ = some (.tp s b, γ) := by
      simpa [List.getElem?_ofFn, h1] using h2
    have hw := h.write s b ⟨τ, h1⟩ γ ho
    have hP : P (.tp s b) (Fin.castSucc ⟨τ, h1⟩) = p := by
      apply Fin.ext
      rw [h.place, Fin.val_castSucc, h3]
    rw [hP] at hw
    have := emit_getElem _ _ _ _ h2
    rw [h3] at this
    rw [hw, this]
  · rw [List.getElem?_eq_none (by omega), h.blank s b p]
    rw [Fin.le_def, h.place_last]
    omega

theorem Good.matched (h : Good i e (code1 N u) o q P c) :
    Matched (List.ofFn o) fun _ => u := by
  refine ⟨fun s => List.ext_getElem? fun p => ?_, ?_⟩
  · by_cases hp : p < t + 1
    · rw [← h.contents s false ⟨p, hp⟩, ← h.contents s true ⟨p, hp⟩]
    · have h1 := length_emit_le (List.ofFn o) (.tp s false)
      have h2 := length_emit_le (List.ofFn o) (.tp s true)
      rw [List.length_ofFn] at h1 h2
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rintro ⟨⟩
    refine (eq_of_prefix u _ fun p hp => ?_).symm
    rcases hp.lt_or_eq with hp | hp
    · obtain ⟨τ, γ, h1, h2, h3⟩ := exists_emit _ _ _ hp
      rw [List.length_ofFn] at h1
      have ho : o ⟨τ, h1⟩ = some (.inp (), γ) := by
        simpa [List.getElem?_ofFn, h1] using h2
      obtain ⟨hN, hx⟩ := h.read ⟨τ, h1⟩ γ ho
      have hx' := of_decide_eq_true hx
      simp only [h.place, Fin.val_castSucc, h3] at hx'
      have hg := emit_getElem _ _ _ _ h2
      rw [h3] at hg
      rw [hx', List.getElem?_append_left (by simpa using hp), List.getElem?_map, hg]
      rfl
    · obtain ⟨hN, hx⟩ := h.sep
      have hx' := of_decide_eq_true hx
      simp only [h.place_last] at hx'
      rw [hp, hx', List.getElem?_append_right (by simp)]
      simp

end Forward

theorem exists_good (hN : u.length < N) (h : Matched (List.ofFn o) fun _ => u)
    (hi : q 0 = i) (he : q (Fin.last t) = e) :
    ∃ (P : Ch S Unit → Fin (t + 1) → Fin (t + 1)) (c : S → Fin (t + 1) → Option Γ),
      Good i e (code1 N u) o q P c := by
  have hlt : ∀ (z : Ch S Unit) (τ : ℕ), (emit ((List.ofFn o).take τ) z).length < t + 1 := fun z τ =>
    Nat.lt_succ_of_le ((length_emit_le _ z).trans (by simp))
  refine ⟨fun z τ => ⟨_, hlt z τ⟩, fun s p => (emit (List.ofFn o) (.tp s false))[p.1]?,
    hi, he, fun z => by simp, fun z τ => ?_, fun s b τ γ ho => ?_, fun s b p hp => ?_,
    fun τ γ ho => ?_, ?_⟩
  · simp only [Fin.val_succ, Fin.val_castSucc]
    rw [emit_take_succ]
  · have hL : (List.ofFn o)[τ.1]? = some (some (.tp s b, γ)) := by simp [ho]
    have := emit_getElem _ _ _ _ hL
    simp only [Fin.val_castSucc]
    cases b
    · exact this
    · rw [h.1 s]
      exact this
  · rw [Fin.le_def] at hp
    simp only [Fin.val_last] at hp
    rw [List.take_of_length_le (by simp)] at hp
    apply List.getElem?_eq_none
    cases b
    · exact hp
    · rw [h.1 s]
      exact hp
  · have hL : (List.ofFn o)[τ.1]? = some (some (.inp (), γ)) := by simp [ho]
    have hg := emit_getElem _ _ _ _ hL
    rw [show emit (List.ofFn o) (.inp ()) = u from h.2 ()] at hg
    have hlt := (List.getElem?_eq_some_iff.1 hg).1
    simp only [Fin.val_castSucc]
    refine ⟨by omega, ?_⟩
    unfold code1
    rw [decide_eq_true_eq, List.getElem?_append_left (by simpa using hlt), List.getElem?_map, hg]
    rfl
  · have hP : (emit ((List.ofFn o).take (Fin.last t).1) (.inp ())).length = u.length := by
      rw [Fin.val_last, List.take_of_length_le (by simp), h.2]
    refine ⟨lt_of_eq_of_lt hP hN, ?_⟩
    unfold code1
    rw [decide_eq_true_eq]
    simp only [hP]
    rw [List.getElem?_append_right (by simp)]
    simp

end Nc
