/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Paper.UniversalSteps
import Nc.Dl.Cut
import NS1.Main

/-!
# The paper, section "Cutting computations": the universal automaton
-/

namespace Paper

open Finset NS1 Nc Nc.Uni
open _root_.NS1.Tree

variable {A : Type} [CommRing A]

theorem map_word {Γ : Type} (f : Bool → Γ) (z : Tree) :
    (Nc.Uni.word z).map f = Nc.Dl.wordG (f false) (f true) z := by
  induction z with
  | nil => rfl
  | cons a b iha ihb => simp only [Nc.Uni.word, Nc.Dl.wordG, List.map_cons, List.map_append, iha, ihb]

/-- **Paper: Proposition prop:universal.** "There are a tape automaton and a constant C such that
its value, on the standard code of an instance z as a word, in t steps, is pv(z) whenever z is
τ-plain and t ≥ C(|z|+τ) lg(|z|+τ)²", with |z| + τ + 2 for |z| + τ. ("So an accepting run of cost
c gives exactly one accepting run of the machine with the same weight, of at most O(|z|+c) steps,
and there are no others.") -/
theorem prop_universal (θ : List Bool → A) (hθ : (Function.support θ).Finite) :
    ∃ (S Γ Q : Type) (_ : Fintype S) (_ : DecidableEq S) (_ : Fintype Γ) (_ : DecidableEq Γ)
      (_ : Fintype Q) (_ : DecidableEq Q) (mu : Nc.Letter S Unit Γ → Matrix Q Q A) (i e : Q)
      (b0 b1 : Γ) (C : ℕ), ∀ (τ : ℕ) (z : Tree) (t : ℕ), Plain θ τ z →
        C * (z.size + τ + 2) * lg (z.size + τ + 2) ^ 2 ≤ t →
        Nc.runVal mu i e t (fun _ => Nc.Dl.wordG b0 b1 z) = pv θ z := by
  classical
  obtain ⟨supp, hsupp⟩ : ∃ supp, supp = hθ.toFinset := ⟨_, rfl⟩
  have hs : ∀ q, q ∉ supp → θ q = 0 := by
    simp [hsupp]
  obtain ⟨S₀, h1, h2⟩ := runs_X (UM θ supp)
  obtain ⟨Q, iQ, dQ, mu, i, e, h3⟩ := Nc.exists_run h1
  obtain ⟨c, hc⟩ : ∃ c, c = 41 + 2 * Lm supp := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = Nat.size c + 2 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (50 + Fintype.card (Bl Kd)) * (c * d ^ 2) := ⟨_, rfl⟩
  refine ⟨_, _, Q, inferInstance, inferInstance, inferInstance, inferInstance, iQ, dQ, mu, i, e,
    .bit false, .bit true, 2 * k + 1, fun τ z t hp ht => ?_⟩
  obtain ⟨R, r1, r2, r3⟩ := sum_machine (supp := supp) hs hp
  obtain ⟨Tm, hTm⟩ : ∃ Tm, Tm = 3 * z.size + (40 + 2 * Lm supp) * τ + 10 := ⟨_, rfl⟩
  have hT : ∀ tr ∈ R, tr.length ≤ Tm := by
    intro tr htr
    have h3 := r3 tr htr
    unfold Cc at h3
    rw [hTm]
    exact_mod_cast h3
  have hz := Tree.size_pos z
  generalize hN : z.size + τ + 2 = N at ht
  have hT' : Tm + 1 ≤ c * N := by
    rw [hTm, hc, ← hN]
    nlinarith [Nat.zero_le (Lm supp * z.size), Nat.zero_le (Lm supp)]
  have hlg : 1 ≤ lg N := Nat.le_add_left 1 _
  have hL : Nat.size (Tm + 1) + 1 ≤ d * lg N := by
    have h3 : Nat.size (Tm + 1) ≤ Nat.size c + lg N :=
      (Nat.size_le_size hT').trans ((size_mul_le c N).trans (Nat.add_le_add_left (size_le_lg N) _))
    have h4 : Nat.size c ≤ Nat.size c * lg N := Nat.le_mul_of_pos_right _ hlg
    rw [hd]
    nlinarith
  have hU : tU (Fintype.card (Bl Kd)) Tm (Nat.size (Tm + 1)) ≤ k * (N * lg N ^ 2) := by
    refine (tU_le _ _ _).trans ?_
    calc (50 + Fintype.card (Bl Kd)) * ((Tm + 1) * (Nat.size (Tm + 1) + 1) ^ 2)
        ≤ (50 + Fintype.card (Bl Kd)) * (c * N * (d * lg N) ^ 2) := by gcongr
      _ = _ := by rw [hk]; ring
  have hY : z.size ≤ N * lg N ^ 2 :=
    le_trans (by omega) (Nat.le_mul_of_pos_right N (Nat.pow_pos hlg))
  rw [mul_assoc, add_mul, one_mul, mul_assoc] at ht
  rw [← map_word Nc.Uni.Sy.bit z, h3 t (by omega), ← r2]
  refine prop_universal_automaton h2 (closed_σ0 z) R
    (fun tr => (r1 tr).trans (Mach.gv_iff (closed_σ0 z) tr).symm) hT _ fun W hW => ?_
  simp only [Finset.mem_filter, Nc.mem_contents, Finset.univ_unique, Finset.sum_const,
    Finset.card_singleton, one_smul, map_word, Nc.Dl.length_wordG]
  have := hW.trans hU
  omega

end Paper
