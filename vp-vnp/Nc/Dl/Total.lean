/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Nc.Dl.Scr

/-!
# The sum over all runs of the dealing program
-/

set_option linter.unusedSectionVars false

namespace Nc.Dl

open NS1 NS1.Tree Finset Nc.G Nc.Cut Codes

variable {B : Type} [CommRing B] {A : Type} [CommRing A] {S Q : Type} [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q] {K A' E U0 U1 ub mm D pS : ℕ} {M : Sys A (K + K + A') E}
  {P : G.Plan M U0 U1} {grp : NN K U0 → (M.N → Fin U1) → Fin (K + K + A') → Fin mm}
  (C : Codes S M U0 U1 D pS) {m : ℕ} (tab : SlpTab P grp D pS) (pt : Fin K → Tree) (qn : Q → ℕ)
  (i e : Q) (hU0 : U0 < D) (hU1 : U1 ≤ D)

/-- The state after the choices. -/
def S4 (q : Fin (K + 1) → Q) (ρ : Option S → Fin (K + K) → RowData (K + K)) (n : NN K U0)
    (o : M.N → Fin U1) : NmT S M U0 U1 pS → Tree := fun x =>
  if (own4 x).isSome then v4 C hU1 o x
  else if (own3 x).isSome then v3 C hU0 (fun a => n a.1 a.2) x
  else if (own2 x).isSome then v2 C (fun a => ρ a.1 a.2) x else S1 pt qn q x

/-- The values after the deterministic phases. -/
structure Mid (q : Fin (K + 1) → Q) (ρ : Option S → Fin (K + K) → RowData (K + K)) (n : NN K U0)
    (o : M.N → Fin U1) (st : NmT S M U0 U1 pS → Tree) : Prop where
  part : ∀ κ, st (.part κ) = pt κ
  q : ∀ a, st (.q a) = num (qn (q a))
  flag : ∀ s p, st (.flag s p) = flagT (ρ s p)
  kR : ∀ a b, st (.kR a b) = kRT C a b (n a b)
  kC : ∀ a b, st (.kC a b) = kCT C a b (n a b)
  ch : ∀ ν d, st (.ch ν d) = chT C ν d (o ν)
  slp : ∀ k, st (.slp k) = C.dt (tab.fn k (n, o))
  num : ∀ x, st (.num x) = NS1.Tree.num (P.num n o x)
  row : ∀ s p, st (.row s p) = one ↔ ValidRow (ρ s) p

theorem exists_mid (q : Fin (K + 1) → Q) (ρ : Option S → Fin (K + K) → RowData (K + K))
    (n : NN K U0) (o : M.N → Fin U1) : ∃ st : NmT S M U0 U1 pS → Tree,
    execAll m (steps5 C ++ (steps6 C tab ++ steps7 C tab))
      (byPath C.nm (S4 C pt qn hU0 hU1 q ρ n o)) = [byPath C.nm st] ∧
    Mid C tab pt qn q ρ n o st := by
  classical
  obtain ⟨s4, hs4⟩ : ∃ s, s = S4 C pt qn hU0 hU1 q ρ n o := ⟨_, rfl⟩
  have z4 : s4 .zero = .nil := by rw [hs4]; rfl
  have r4 : ∀ s p, s4 (.rd s p) = ofBits (C.rc (ρ s p)) := fun s p => by rw [hs4]; rfl
  have h5 := phase5 C (m := m) z4 r4
  generalize hs5 : (fun x : NmT S M U0 U1 pS =>
      if h : ∃ a : Option S × Fin (K + K), Nm.row a.1 a.2 = x then
        bit (decide (ValidRow (ρ h.choose.1) h.choose.2))
      else s4 x) = s5 at h5
  have k5 : ∀ y, (∀ s p, y ≠ .row s p) → s5 y = s4 y := by
    intro y hy
    rw [← hs5]
    exact dif_neg fun ⟨a, ha⟩ => hy a.1 a.2 ha.symm
  have w5 : ∀ s p, s5 (.row s p) = bit (decide (ValidRow (ρ s) p)) := by
    intro s p
    have h : ∃ a : Option S × Fin (K + K), (Nm.row a.1 a.2 : NmT S M U0 U1 pS) = .row s p :=
      ⟨(s, p), rfl⟩
    rw [← hs5]
    simp only [dif_pos h]
    have hinj : ∀ (s s' : Option S) (p p' : Fin (K + K)),
        (Nm.row s p : NmT S M U0 U1 pS) = .row s' p' → s = s' ∧ p = p' :=
      fun s s' p p' h => by simpa using h
    obtain ⟨h1, h2⟩ := hinj _ _ _ _ h.choose_spec
    rw [h1, h2]
  have hc : ∀ c, s5 (coord c) = C.dt (tab.inp c (n, o)) := by
    intro c
    rw [k5 _ fun s p => by cases c <;> simp [coord]]
    rcases c with ⟨a, b⟩ | ν
    · rw [hs4]
      show C.dt (digN hU0 (n a b)) = _
      congr 1
      apply Fin.ext
      rw [tab.inpN]
      rfl
    · rw [hs4]
      show C.dt (digO hU1 (o ν)) = _
      congr 1
      apply Fin.ext
      rw [tab.inpO]
      rfl
  obtain ⟨s6, h6, w6, k6⟩ := phase6 C tab (m := m) (n, o)
    (by rw [k5 _ fun s p => by simp]; exact z4) hc
  have z6 : s6 .zero = .nil := by rw [k6 _ fun k => by simp, k5 _ fun s p => by simp]; exact z4
  have h7 := phase7 C tab (m := m) (n, o) z6 w6
  generalize hs7 : (fun y : NmT S M U0 U1 pS =>
      if h : ∃ e : Fin E, Nm.num e = y then num (tab.fn (tab.knum h.choose) (n, o)) else s6 y) =
      s7 at h7
  have k7 : ∀ y, (∀ x, y ≠ .num x) → s7 y = s6 y := by
    intro y hy
    rw [← hs7]
    exact dif_neg fun ⟨x, hx⟩ => hy x hx.symm
  have w7 : ∀ x : Fin E, s7 (.num x) = num (tab.fn (tab.knum x) (n, o)) := by
    intro x
    have h : ∃ e : Fin E, (Nm.num e : NmT S M U0 U1 pS) = .num x := ⟨x, rfl⟩
    rw [← hs7]
    simp only [dif_pos h]
    rw [Nm.num.inj h.choose_spec]
  have old : ∀ y, (∀ s p, y ≠ .row s p) → (∀ k, y ≠ .slp k) → (∀ x, y ≠ .num x) → s7 y = s4 y :=
    fun y h1 h2 h3 => by rw [k7 y h3, k6 y h2, k5 y h1]
  refine ⟨s7, ?_, ?_⟩
  · rw [← hs4, execAll_append, h5, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      execAll_append, h6, List.flatMap_cons, List.flatMap_nil, List.append_nil, h7]
  · refine ⟨fun κ => ?_, fun a => ?_, fun s p => ?_, fun a b => ?_, fun a b => ?_, fun ν d => ?_,
      fun k => ?_, fun x => ?_, fun s p => ?_⟩
    iterate 6 · rw [old _ (by simp) (by simp) (by simp), hs4]; rfl
    · rw [k7 _ (by simp), w6]
    · rw [w7, tab.hnum]
    · rw [k7 _ (by simp), k6 _ (by simp), w5]
      have hbo : ∀ b : Bool, bit b = one ↔ b = true := fun b => by cases b <;> simp [bit, one]
      rw [hbo, decide_eq_true_eq]

/-- All steps. -/
noncomputable def allSteps (i e : Q) (d1 : Tree) : List DStep :=
  steps1 C qn i e ++ (steps2 C ++ (steps3 C hU0 ++ (steps4 C hU1 ++
    ((steps5 C ++ (steps6 C tab ++ steps7 C tab)) ++ (steps8 C tab d1 ++ steps9 C tab d1)))))

/-- Steps 1 to 8. -/
noncomputable def steps18 (d1 : Tree) : List DStep :=
  steps1 C qn i e ++ (steps2 C ++ (steps3 C hU0 ++ (steps4 C hU1 ++
    ((steps5 C ++ (steps6 C tab ++ steps7 C tab)) ++ steps8 C tab d1))))

theorem allSteps_eq (d1 : Tree) :
    allSteps C tab qn hU0 hU1 i e d1 = steps18 C tab qn i e hU0 hU1 d1 ++ steps9 C tab d1 := by
  simp only [allSteps, steps18, List.append_assoc]

open Classical in
/-- The runs of the steps 1 to 8. -/
theorem sum_steps18 (hK : 0 < K) [Nonempty Q] [Nonempty (Fin U1)] {d1 : Tree}
    (hd1 : ∀ d : Fin D, C.dt d = d1 ↔ d.1 = 1) : ∃ st : (Fin (K + 1) → Q) →
    (Option S → Fin (K + K) → RowData (K + K)) → NN K U0 → (M.N → Fin U1) →
    NmT S M U0 U1 pS → Tree,
    (∀ q ρ n o, Mid C tab pt qn q ρ n o (st q ρ n o)) ∧
    ∀ (B : Type) [CommRing B] (Φ : (List Bool → Tree) → B),
      ((execAll m (steps18 C tab qn i e hU0 hU1 d1) (byPath C.nm (S0 pt))).map Φ).sum =
        ∑ q : Fin (K + 1) → Q, if q 0 = i ∧ q (Fin.last K) = e then
          ∑ ρ : Option S → Fin (K + K) → RowData (K + K), ∑ n : NN K U0, ∑ o : M.N → Fin U1,
            if ValidRows ρ ∧ tab.valid n ∧ ∀ x, P.good n o x then
              Φ (byPath C.nm (st q ρ n o)) else 0
        else 0 := by
  have hmid := fun q ρ n o => exists_mid (m := m) C tab pt qn hU0 hU1 q ρ n o
  choose s7 hs7 hm7 using hmid
  refine ⟨s7, hm7, fun B _ Φ => ?_⟩
  have hne : Nonempty (RowData (K + K)) := ⟨(false, ⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  rw [steps18, sum_execAll_append, phase1 C pt qn i e hK fun σ' => _]
  refine Finset.sum_congr rfl fun q _ => if_congr Iff.rfl ?_ rfl
  rw [sum_execAll_append, phase2 C fun σ' => _]
  have h4 : ∀ ρ, ((execAll m (steps3 C hU0 ++ (steps4 C hU1 ++
      ((steps5 C ++ (steps6 C tab ++ steps7 C tab)) ++ steps8 C tab d1)))
      (byPath C.nm fun x => if (own2 x).isSome then v2 C (fun a => ρ a.1 a.2) x else
        S1 pt qn q x)).map Φ).sum = ∑ n : NN K U0, ∑ o : M.N → Fin U1,
          if ValidRows ρ ∧ tab.valid n ∧ ∀ x, P.good n o x then
            Φ (byPath C.nm (s7 q ρ n o)) else 0 := by
    intro ρ
    rw [sum_execAll_append, phase3 C hU0 fun σ' => _]
    have h5 : ∀ n : NN K U0, ((execAll m (steps4 C hU1 ++
        ((steps5 C ++ (steps6 C tab ++ steps7 C tab)) ++ steps8 C tab d1))
        (byPath C.nm fun x => if (own3 x).isSome then v3 C hU0 (fun a => n a.1 a.2) x else
          if (own2 x).isSome then v2 C (fun a => ρ a.1 a.2) x else S1 pt qn q x)).map Φ).sum =
        ∑ o : M.N → Fin U1, if ValidRows ρ ∧ tab.valid n ∧ ∀ x, P.good n o x then
          Φ (byPath C.nm (s7 q ρ n o)) else 0 := by
      intro n
      rw [sum_execAll_append, phase4 C hU1 fun σ' => _]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [sum_execAll_append]
      have e4 : (fun x : NmT S M U0 U1 pS => if (own4 x).isSome then v4 C hU1 o x else
          if (own3 x).isSome then v3 C hU0 (fun a => n a.1 a.2) x else
          if (own2 x).isSome then v2 C (fun a => ρ a.1 a.2) x else S1 pt qn q x) =
          S4 C pt qn hU0 hU1 q ρ n o := rfl
      rw [e4, hs7 q ρ n o, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hm := hm7 q ρ n o
      have hcc : ∀ c, s7 q ρ n o (.slp (tab.kcond c)) = d1 ↔
          match c with | none => tab.valid n | some x => P.good n o x := by
        intro c
        rw [hm.slp, hd1]
        cases c with
        | none => exact tab.hvalid (n, o)
        | some x => exact tab.hgood x (n, o)
      by_cases hcond : ValidRows ρ ∧ tab.valid n ∧ ∀ x, P.good n o x
      · rw [if_pos hcond, phase8_pos C (fun s p => (hm.row s p).2 (hcond.1 s p)) (fun c => by
          cases c with
          | none => exact (hcc none).2 hcond.2.1
          | some x => exact (hcc (some x)).2 (hcond.2.2 x)),
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      · rw [if_neg hcond, phase8_neg]
        · simp
        · by_contra hc
          push Not at hc
          refine hcond ⟨fun s p => (hm.row s p).1 (hc.1 s p), (hcc none).1 (hc.2 none),
            fun x => (hcc (some x)).1 (hc.2 (some x))⟩
    exact Finset.sum_congr rfl fun n _ => h5 n
  exact Finset.sum_congr rfl fun ρ _ => h4 ρ

open Classical in
/-- **All runs.** -/
theorem sum_allSteps (hK : 0 < K) [Nonempty Q] [Nonempty (Fin U1)] {d1 : Tree}
    (hd1 : ∀ d : Fin D, C.dt d = d1 ↔ d.1 = 1) : ∃ st : (Fin (K + 1) → Q) →
    (Option S → Fin (K + K) → RowData (K + K)) → NN K U0 → (M.N → Fin U1) →
    (G.Uid (K + K) U0 M.N U1 → UW ub) → NmT S M U0 U1 pS → Tree,
    (∀ q ρ n o b, Final C tab qn pt q ρ n o b (st q ρ n o b)) ∧
    ∀ (B : Type) [CommRing B] (Φ : (List Bool → Tree) → B),
      ((execAll ub (allSteps C tab qn hU0 hU1 i e d1) (byPath C.nm (S0 pt))).map Φ).sum =
        ∑ q : Fin (K + 1) → Q, if q 0 = i ∧ q (Fin.last K) = e then
          ∑ ρ : Option S → Fin (K + K) → RowData (K + K), if ValidRows ρ then
            ∑ n : NN K U0, if tab.valid n then ∑ o : M.N → Fin U1, if ∀ x, P.good n o x then
              ∑ b : G.Uid (K + K) U0 M.N U1 → UW ub,
                if ∀ id, b id ≠ none ↔
                    id ∈ cutUnits (G.hold0 M.np) (G.hold1 M.np) (grp n o) (P.cur n o E) then
                  Φ (byPath C.nm (st q ρ n o b)) else 0
            else 0 else 0 else 0 else 0 := by
  obtain ⟨s7, hm7, hs⟩ := sum_steps18 (m := ub) C tab pt qn i e hU0 hU1 hK hd1
  refine ⟨fun q ρ n o b => (univ : Finset (G.Uid (K + K) U0 M.N U1)).toList.foldl
    (fun st id => ov9 id (b id) st) (s7 q ρ n o), fun q ρ n o b => ?_, fun B _ Φ => ?_⟩
  · obtain ⟨f1, f2⟩ := foldl_ov9 b (univ : Finset (G.Uid (K + K) U0 M.N U1)).toList (s7 q ρ n o)
    have h := hm7 q ρ n o
    refine ⟨fun κ => ?_, fun a => ?_, fun s p => ?_, fun a b => ?_, fun a b => ?_, fun ν d => ?_,
      fun k => ?_, fun x => ?_, fun id v hv => f1 id (Finset.mem_toList.2 (Finset.mem_univ _)) v hv⟩
    · exact (f2 _ fun _ => by simp).trans (h.part κ)
    · exact (f2 _ fun _ => by simp).trans (h.q a)
    · exact (f2 _ fun _ => by simp).trans (h.flag s p)
    · exact (f2 _ fun _ => by simp).trans (h.kR a b)
    · exact (f2 _ fun _ => by simp).trans (h.kC a b)
    · exact (f2 _ fun _ => by simp).trans (h.ch ν d)
    · exact (f2 _ fun _ => by simp).trans (h.slp k)
    · exact (f2 _ fun _ => by simp).trans (h.num x)
  · rw [allSteps_eq, sum_execAll_append, hs B fun σ' => _]
    refine Finset.sum_congr rfl fun q _ => if_congr Iff.rfl (Finset.sum_congr rfl fun ρ _ => ?_) rfl
    by_cases hv : ValidRows ρ
    · rw [if_pos hv]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hvn : tab.valid n
      · rw [if_pos hvn]
        refine Finset.sum_congr rfl fun o _ => if_congr (by simp [hv, hvn]) ?_ rfl
        have hcut : ∀ id, s7 q ρ n o (.slp (tab.kcut id)) = d1 ↔
            decide (id ∈ cutUnits (G.hold0 M.np) (G.hold1 M.np) (grp n o) (P.cur n o E)) = true :=
          fun id => by
            rw [(hm7 q ρ n o).slp, hd1, tab.hcut, decide_eq_true_eq, cutUnits, Finset.mem_filter]
            split_ifs with h <;> simp [h]
        rw [phase9 C hcut Φ]
        refine Finset.sum_congr rfl fun b _ => if_congr (forall_congr' fun id => ?_) rfl rfl
        rw [decide_eq_true_eq]
      · rw [if_neg hvn]
        refine Finset.sum_eq_zero fun o _ => if_neg ?_
        rintro ⟨-, h, -⟩
        exact hvn h
    · rw [if_neg hv]
      refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun o _ => if_neg ?_
      rintro ⟨h, -⟩
      exact hv h

end Nc.Dl
