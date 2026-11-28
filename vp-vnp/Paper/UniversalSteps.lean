/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Nc.Uni.Bounds

/-!
# The paper, section "Cutting computations": the universal automaton is exact
-/

set_option linter.unusedSectionVars false

namespace Paper

open Finset NS1 Nc Nc.Uni

section General

variable {A : Type} [CommRing A] {M K : Type} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K] {P : Mach A M K}

/-- **Paper: proof of Proposition prop:universal, the automaton is exact.** "So accepting runs
correspond to matched sequences of length t, provided that these are long enough": the sum of the
automaton's program over a set of contents of the tapes that has all contents up to the length for
the longest run of the machine is the sum of the weights of the accepting runs of the machine. -/
theorem prop_universal_automaton {S₀ : Series A (Zc K × Sy M K)}
    (h : IsRuns S₀ (emX P) fun x => (x.2.2.1.map fun s => P.wt s.1).prod)
    {bits : List Bool} (hc : Mach.Closed (σi P bits)) (R : Finset (List P.Step))
    (hR : ∀ tr, tr ∈ R ↔ Mach.GV (σi P bits) tr) {Tm : ℕ} (hTm : ∀ tr ∈ R, tr.length ≤ Tm)
    (C : Finset (Tp K → List (Sy M K)))
    (hC : ∀ W, ∑ s, (W s).length ≤ Fintype.card (Tp K) * tU Tm (Nat.size (Tm + 1)) → W ∈ C) :
    ∑ W ∈ C, hat S₀ (tup W fun _ => bits.map .bit) = ∑ tr ∈ R, Mach.wts tr := by
  classical
  have hle : ∀ x : XP P, Mt (emX P) (fun _ => bits.map .bit) x →
      ∑ s, (emX P x (.tp s true)).length ≤ Fintype.card (Tp K) * tU Tm (Nat.size (Tm + 1)) := by
    intro x hx
    rw [mt_X] at hx
    have h1 : x.2.2.1.length ≤ Tm := by
      have := hTm _ ((hR _).2 hx.gv)
      simpa using this
    refine (Finset.sum_le_card_nsmul _ _ _ fun s _ => (hx.total s).trans (tU_mono h1 ?_)).trans_eq
      (smul_eq_mul _ _)
    rw [← hx.size_eq]
    exact Nat.size_le_size (by omega)
  have hex : ∀ tr, ∃ x : XP P, tr ∈ R → MX x bits ∧ x.2.2.1.map nst = tr := by
    intro tr
    by_cases htr : tr ∈ R
    · have hgv := (hR tr).1 htr
      have hseq := (Mach.gv_iff hc tr).1 hgv
      have hb := hseq.le hc
      obtain ⟨x, hx⟩ := exists_MX hgv (by
        intro st hst i
        have := hb st hst i
        simpa [σi] using this)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨([], [], [], ([], []), [], ([], [], ([], [], (false, [])))), fun h => absurd h htr⟩
  choose f hf using hex
  have hinj : ∀ tr ∈ R, ∀ tr' ∈ R, f tr = f tr' → tr = tr' := by
    intro tr htr tr' htr' e
    rw [← (hf tr htr).2, ← (hf tr' htr').2, e]
  rw [h.sum_eq _ C (R.image f), Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun tr htr => ?_
    have e := (hf tr htr).2
    rw [Mach.wts]
    conv_rhs => rw [← e]
    rw [List.map_map]
    rfl
  · intro x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨tr, htr, rfl⟩
      have hx := (mt_X (f tr) bits).2 (hf tr htr).1
      exact ⟨hx, hC _ (hle _ hx)⟩
    · rintro ⟨hx, -⟩
      have hx' := (mt_X x bits).1 hx
      have htr : x.2.2.1.map nst ∈ R := (hR _).2 hx'.gv
      exact ⟨_, htr, MX.unique (hf _ htr).1 hx' (hf _ htr).2⟩

end General

end Paper
