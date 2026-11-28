/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Nc.Uni.Trace

/-!
# The lengths of the tapes
-/

set_option linter.unusedSectionVars false

namespace Nc.Uni

open Finset Nc.Sort

variable {A : Type} [CommRing A] {M K : Type} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K]

theorem length_rw' (f : Bool) (w : List (Option (Bl K))) : (rw' f w : List (Sy M K)).length = w.length + 2 := by
  simp [rw']

theorem length_encW {l : List (Bool × List (Option (Bl K)))} {n : ℕ} (h : ∀ r ∈ l, r.2.length = n) :
    (encW l : List (Sy M K)).length = l.length * (n + 2) := by
  induction l with
  | nil => simp [encW]
  | cons r l ih =>
    rw [encW_cons, List.length_append, length_rw', h r (by simp), ih fun r hr => h r (by simp [hr]), List.length_cons]
    ring

theorem length_encW_recs {n : ℕ} {j : ℕ} (hj : j ≤ n) (l : List (Rc n (Bl K))) :
    (encW (recs j l) : List (Sy M K)).length = l.length * (n + 3) := by
  rw [length_encW (n := n + 1)]
  · simp [recs]
  · intro r hr
    obtain ⟨r', -, rfl⟩ := List.mem_map.1 hr
    simp [rot]
    omega

theorem canon_length {n : ℕ} (l : List (Rc n (Bl K))) (k j : ℕ) (hjk : j + k = n) :
    (canon l k j : List (Ps M K)).length = k ∧ ∀ p ∈ (canon l k j : List (Ps M K)),
      (encW (dIn p.1) : List (Sy M K)).length = l.length * (n + 3) ∧
        ∀ b, ((p.2 b).map (Subtype.val : NB M K → Sy M K)).length ≤ l.length * (n + 3) := by
  induction k generalizing j with
  | zero => simp [canon]
  | succ k ih =>
    have hj : j < n := by omega
    obtain ⟨h1, h2⟩ := ih (j + 1) (by omega)
    have hl : (srt (bsl K) l j).length = l.length := length_srt mem_bsl bsl_nodup l j
    rw [canon, dif_pos hj]
    refine ⟨by rw [List.length_cons, h1], ?_⟩
    intro p hp
    rw [List.mem_cons] at hp
    rcases hp with rfl | hp
    · refine ⟨by rw [cps, dIn_dl, length_encW_recs hj.le, hl], fun b => ?_⟩
      have e : ((cps j hj (srt (bsl K) l j) : Ps M K).2 b).map (Subtype.val : NB M K → Sy M K) =
          encW (dOut b (dl j hj (srt (bsl K) l j))) := toNB_val _ (bar_encW _)
      rw [e, dOut_dl, length_encW_recs (by omega), ← hl]
      exact Nat.mul_le_mul_right _ (List.length_filter_le _ _)
    · exact h2 p hp

theorem sum_const_map {ι : Type*} (l : List ι) (f : ι → ℕ) (c : ℕ) (h : ∀ i ∈ l, f i = c) : (l.map f).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, h i (by simp), ih fun i hi => h i (by simp [hi]), List.length_cons]
    ring

/-- The lengths of the tapes of the sort: the list, a bucket, a copy. -/
theorem imu_length {n : ℕ} {l : List (Rc n (Bl K))} (hl : l ≠ []) {x : XU M K}
    (h : IMU x (encW (recs 0 l))) :
    (emU x lsT).length = (n + 1) * (l.length * (n + 3) + 1) ∧
      (∀ b, (emU x (.tp (.bk b) true)).length ≤ n * (l.length * (n + 3) + 1)) ∧
      ∀ k, (emU x (.tp (.cm k) true)).length = l.length * (n + 2) := by
  rw [imu_iff hl] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨c1, c2⟩ := canon_length (M := M) l n 0 (by omega)
  have hfin : (finL l).length = l.length := by
    rw [finL, List.length_map]
    exact length_srt mem_bsl bsl_nodup l n
  refine ⟨?_, fun b => ?_, fun k => ?_⟩
  · have hsum := sum_const_map (canon l n 0 : List (Ps M K))
      (List.length ∘ fun p : Ps M K => (encW (dIn p.1) : List (Sy M K))) (l.length * (n + 3))
      (fun p hp => (c2 p hp).1)
    rw [emU_lsT, length_blocks, h1, h2, ← recs_last, List.map_append, List.sum_append, List.map_map,
      hsum, c1, List.length_append, List.length_map, c1]
    simp only [List.map_cons, List.map_nil, List.sum_singleton, List.length_singleton]
    rw [length_encW_recs le_rfl, length_srt mem_bsl bsl_nodup l n]
    ring
  · have hsum := List.sum_le_card_nsmul ((canon l n 0 : List (Ps M K)).map
      (List.length ∘ fun p : Ps M K => (p.2 b).map (Subtype.val : NB M K → Sy M K)))
      (l.length * (n + 3)) (by
        intro m hm
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
        exact (c2 p hp).2 b)
    rw [List.length_map, c1, smul_eq_mul] at hsum
    rw [emU_bk_true, length_blocks, List.map_map, List.length_map, h1, c1, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right hsum n
  · rw [emU_cm_true]
    have h7 : (if k then QlG x.2.2 else PlG x.2.2) = finL l := by
      cases k
      · simpa using h3
      · simpa using h4
    rw [h7, length_encW (n := n)]
    · rw [fOut, List.length_map, hfin]
    · intro r hr
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
      obtain ⟨r'', -, rfl⟩ := List.mem_map.1 hr'
      simp

variable {P : Mach A M K}

theorem length_bws {ws : List (List Bool)} {n : ℕ} (h : ∀ w ∈ ws, w.length = n) :
    (bws ws : List (Sy M K)).length = ws.length * (n + 1) := by
  induction ws with
  | nil => simp [bws]
  | cons w ws ih =>
    rw [bws_cons, List.length_append, ih fun w hw => h w (by simp [hw]), List.length_cons]
    simp only [bw, List.length_append, List.length_map, List.length_singleton, h w (by simp)]
    ring

/-- A bound for the length of every tape, for T steps and L bits. -/
def tU (T L : ℕ) : ℕ := (L + 2) * ((2 * T + 1) * (L + 4) + 1)

theorem mul_le_tU {a b T L : ℕ} (ha : a ≤ 2 * T + 1) (hb : b ≤ L + 4) : a * b ≤ tU T L :=
  (Nat.mul_le_mul ha hb).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

/-- No tape of a matched run is longer than the list tape of the sort. -/
theorem MX.total {x : XP P} {bits : List Bool} (hx : MX x bits) (s : Tp K) :
    (emX P x (.tp s true)).length ≤ tU x.2.2.1.length (x.1.length + 1) := by
  have hcw : ∀ s ∈ x.2.2.1, ∀ i, (cw s.2 i).length = x.1.length + 1 := by
    intro s hs i
    rw [cw, List.length_map, hx.len s hs]
  have hls := hx.ls
  rw [hx.block] at hls
  obtain ⟨e6, e7, e8⟩ := imu_length (lsN_ne _ _) hls
  have hN : (lsN (x.1.length + 1) (x.2.2.1.map nst)).length = 2 * x.2.2.1.length + 1 := by
    simp [lsN, dfN]
    ring
  rw [hN] at e6 e7 e8
  cases s with
  | rg i =>
    rw [← ((mt_X x bits).2 hx).1 (.rg i), emX_rg_false, length_bws (n := x.1.length + 1)]
    · rw [List.length_cons, List.length_map]
      exact mul_le_tU (by omega) (by omega)
    · intro w hw
      rw [List.mem_cons, List.mem_map] at hw
      rcases hw with rfl | ⟨s, hs, rfl⟩
      · exact length_i0 _
      · exact hcw s hs _
  | md =>
    rw [emX_md_true, List.length_map, List.length_append, List.length_map, ← Nat.mul_one (_ + _)]
    exact mul_le_tU (by simp; omega) (by omega)
  | cp =>
    rw [emX_cp_true, length_bws (n := x.1.length + 1)]
    · rw [List.length_append, List.length_map, hx.length_eq]
      exact mul_le_tU (by simp; omega) (by omega)
    · intro w hw
      rw [List.mem_append, List.mem_map, List.mem_singleton] at hw
      rcases hw with ⟨r, hr, rfl⟩ | rfl
      · exact hx.len_cn.1 r hr
      · simpa using hx.len_cn.2
  | fr =>
    rw [emX_fr_true, length_bws (n := x.1.length + 1)]
    · rw [List.length_map]
      exact mul_le_tU (by omega) (by omega)
    · intro w hw
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
      exact hcw s hs _
  | lk =>
    rw [emX_lk_true, hx.lk, length_encW (n := x.1.length + 3)]
    · rw [List.length_map, lks, List.length_map]
      exact mul_le_tU (by omega) (by omega)
    · intro r hr
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hc
      simp [oc, cont, ldc, hx.len s hs]
  | ls => rw [emX_ls_true, e6, tU]
  | bk b =>
    rw [emX_bk]
    exact (e7 b).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  | cm k =>
    rw [emX_cm, e8]
    exact mul_le_tU le_rfl (by omega)

end Nc.Uni
