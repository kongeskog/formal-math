/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Nc.Dl.Num0
import Nc.Dl.Inst
import Nc.Grp.GrpTime
import Nc.Grp.GroupThm

/-!
# The time of the evaluator; bits and numbers of names
-/

set_option linter.unusedSectionVars false

namespace Nc.Dl

open NS1 NS1.Tree Finset Nc.G Nc.Cut Codes

section Bits

theorem bval_append (l : List Bool) (b : Bool) : Grp.bval (l ++ [b]) = 2 * Grp.bval l + b.toNat := by
  simp [Grp.bval]

theorem bval_reverse (w : List Bool) : Grp.bval w.reverse = KT.val w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.reverse_cons, bval_append, ih, KT.val]
    cases b <;> simp <;> omega

theorem exists_bits (n : ℕ) {L : ℕ} (h : n < 2 ^ L) : (bitsN L n).length = L ∧ KT.val (bitsN L n) = n ∧
    (bitsN L n).reverse.length = L ∧ Grp.bval (bitsN L n).reverse = n :=
  ⟨length_bitsN L n, val_bitsN L n h, by rw [List.length_reverse, length_bitsN], by rw [bval_reverse, val_bitsN L n h]⟩

end Bits

section Cards

theorem card_uid_le {A0 U0 U1 : ℕ} {N : Type} [Fintype N] [DecidableEq N] :
    Fintype.card (G.Uid A0 U0 N U1) ≤ A0 * A0 * U0 + Fintype.card N * U1 := by
  let f : G.Uid A0 U0 N U1 → (Fin A0 × Fin A0 × Fin U0) ⊕ (N × Fin U1) := fun id => match id with
    | .init a b k => .inl (a, b, k)
    | .new ν k => .inr (ν, k)
  have hf : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at h
    · obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    · obtain ⟨rfl, rfl⟩ := h
      rfl
  have h := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  calc _ ≤ _ := h
    _ = _ := by ring

theorem card_row (A0 : ℕ) : Fintype.card (RowData A0) = 2 * (A0 * A0) := by
  simp [RowData, Fintype.card_prod]

theorem card_nm {K E pS : ℕ} {S N Id : Type} [Fintype S] [Fintype N] [Fintype Id] {X : ℕ} (h1 : K + K + 1 ≤ X)
    (h2 : Fintype.card (Option S) ≤ X) (h3 : Fintype.card N ≤ X) (h4 : pS ≤ X) (h5 : E + 1 ≤ X) (h6 : Fintype.card Id ≤ X) :
    Fintype.card (Nm K E pS S N Id) ≤ 30 * (X * X) := by
  have hX : 1 ≤ X := by omega
  have e := Fintype.card_congr (proxy_equiv% (Nm K E pS S N Id))
  rw [← e]
  have a1 : Fintype.card (Option S) * (K + K) ≤ X * X := Nat.mul_le_mul h2 (by omega)
  have a2 : (K + K) * (K + K) ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
  have a3 : X ≤ X * X := Nat.le_mul_of_pos_left _ hX
  have a4 : Fintype.card (Option (Fin E)) = E + 1 := by rw [Fintype.card_option, Fintype.card_fin]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Fintype.card_bool, a4, Fintype.card_sigma,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  linarith

end Cards

end Nc.Dl
