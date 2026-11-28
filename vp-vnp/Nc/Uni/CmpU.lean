/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Nc.Uni.SortU
import Nc.Sort.Radix

/-!
# The comparison of neighbours
-/

set_option linter.unusedSectionVars false

namespace Nc.Uni

open Finset

section Pure

variable {κ : Type*}

/-- The check of neighbours. -/
def chkG : Option κ → List (Bool × κ) → Prop
  | _, [] => True
  | p, r :: l => (r.1 = false ∨ p = some r.2) ∧ chkG (some r.2) l

theorem chkG_map {n : ℕ} {B κ : Type*} (φ : (Fin n → B) → κ) (hφ : Function.Injective φ)
    (p : Option (Fin n → B)) (l : List (Sort.Rc n B)) :
    chkG (p.map φ) (l.map fun r => (r.1, φ r.2)) ↔ Sort.chk p l := by
  induction l generalizing p with
  | nil => simp [chkG, Sort.chk]
  | cons r l ih =>
    rw [List.map_cons, chkG, Sort.chk]
    have h1 := ih (some r.2)
    rw [Option.map_some] at h1
    rw [h1]
    refine and_congr (or_congr Iff.rfl ?_) Iff.rfl
    rcases p with _ | q
    · simp
    · simp [hφ.eq_iff]

/-- Rounds of the comparison. -/
abbrev RdG (κ : Type*) := ((Bool × κ) × κ) ⊕ (Bool × κ)

/-- The record read on the second copy. -/
def RdG.fst : RdG κ → Bool × κ
  | .inl (r, _) => r
  | .inr r => r

/-- The record read on the first copy: the next one. -/
def RdG.snd : RdG κ → Bool × κ
  | .inl (_, x) => (false, x)
  | .inr r => (true, r.2)

theorem RdG.ext {d d' : RdG κ} (h1 : d.fst = d'.fst) (h2 : d.snd = d'.snd) : d = d' := by
  rcases d with ⟨r, x⟩ | r <;> rcases d' with ⟨r', x'⟩ | r' <;> simp_all [RdG.fst, RdG.snd]

theorem RdG.exists_iff (r r' : Bool × κ) :
    (∃ d : RdG κ, d.fst = r ∧ d.snd = r') ↔ (r'.1 = false ∨ some r.2 = some r'.2) := by
  constructor
  · rintro ⟨⟨r, x⟩ | r, rfl, rfl⟩ <;> simp [RdG.fst, RdG.snd]
  · rcases r' with ⟨f, x⟩
    rintro (h | h)
    · simp only at h
      subst h
      exact ⟨.inl (r, x), rfl, rfl⟩
    · simp only [Option.some.injEq] at h
      subst h
      cases f
      · exact ⟨.inl (r, r.2), rfl, rfl⟩
      · exact ⟨.inr r, rfl, rfl⟩

theorem cmpG_iff (r : Bool × κ) (l : List (Bool × κ)) :
    (∃ (ds : List (RdG κ)) (r' : Bool × κ), ds.map RdG.snd = l ∧ ds.map RdG.fst ++ [r'] = r :: l) ↔
      chkG (some r.2) l := by
  induction l generalizing r with
  | nil =>
    simp only [chkG, iff_true]
    exact ⟨[], r, rfl, rfl⟩
  | cons a l ih =>
    rw [chkG, ← ih, ← RdG.exists_iff]
    constructor
    · rintro ⟨_ | ⟨d, ds⟩, r', h1, h2⟩
      · simp at h1
      · simp only [List.map_cons, List.cons.injEq, List.cons_append] at h1 h2
        exact ⟨⟨d, h2.1, h1.1⟩, ds, r', h1.2, h2.2⟩
    · rintro ⟨⟨d, h1, h2⟩, ds, r', h3, h4⟩
      exact ⟨d :: ds, r', by simp [h2, h3], by simp [h1, h4]⟩

/-- Runs of the comparison. -/
abbrev XG (κ : Type*) := κ × List (RdG κ) × (Bool × κ)

/-- The list read on the first copy. -/
def PlG (y : XG κ) : List (Bool × κ) := (false, y.1) :: y.2.1.map RdG.snd

/-- The list read on the second copy. -/
def QlG (y : XG κ) : List (Bool × κ) := y.2.1.map RdG.fst ++ [y.2.2]

theorem exists_cmpG {l : List (Bool × κ)} (hl : l ≠ []) : (∃ y : XG κ, PlG y = l ∧ QlG y = l) ↔ chkG none l := by
  obtain ⟨r, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [chkG, ← cmpG_iff]
  constructor
  · rintro ⟨⟨x, ds, r'⟩, h1, h2⟩
    simp only [PlG, List.cons.injEq] at h1
    obtain ⟨rfl, h1⟩ := h1
    exact ⟨Or.inl rfl, ds, r', h1, h2⟩
  · rintro ⟨h, ds, r', h1, h2⟩
    have h : r.1 = false := by simpa using h
    obtain ⟨f, x⟩ := r
    simp only at h
    subst h
    exact ⟨(x, ds, r'), by simp [PlG, h1], h2⟩

theorem cmpG_unique {y y' : XG κ} (h1 : PlG y = PlG y') (h2 : QlG y = QlG y') : y = y' := by
  obtain ⟨x, ds, r⟩ := y
  obtain ⟨x', ds', r'⟩ := y'
  simp only [PlG, List.cons.injEq, Prod.mk.injEq, true_and] at h1
  simp only [QlG] at h2
  obtain ⟨rfl, h1⟩ := h1
  have hl : ds.length = ds'.length := by simpa using congrArg List.length h1
  obtain ⟨h4, h3⟩ := List.append_inj h2 (by simpa using hl)
  obtain rfl : r = r' := by simpa using h3
  obtain rfl : ds = ds' := by
    clear h3 h2
    induction ds generalizing ds' with
    | nil => simpa using hl.symm
    | cons d ds ih =>
      rcases ds' with _ | ⟨d', ds'⟩
      · simp at hl
      · simp only [List.map_cons, List.cons.injEq] at h1 h4
        rw [RdG.ext h4.1 h1.1, ih ds' h1.2 (by simpa using hl) h4.2]
  rfl

end Pure

variable {A : Type*} [CommRing A] {M K : Type} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K]

/-- Records without marks. -/
abbrev Rk (K : Type) := Bool × List (Bl K)

/-- The word of a record without mark. -/
def rk (r : Rk K) : List (Sy M K) := rw' r.1 (r.2.map some)

theorem rk_eq (r : Rk K) : (rk r : List (Sy M K)) = .flag r.1 :: (r.2.map be ++ [.dot]) := by
  rw [rk, rw', List.map_map]; rfl

/-- The word of a record on the list in the end: the mark is in front. -/
def rm (r : Rk K) : List (Sy M K) := rw' r.1 (none :: r.2.map some)

theorem rm_eq (r : Rk K) :
    (rm r : List (Sy M K)) = Sy.flag r.1 :: Sy.mark :: (r.2.map be ++ [Sy.dot]) := by
  rw [rm, rw', List.map_cons, List.map_map]; rfl

/-- The copy, written. -/
abbrev cF : Zc K := .tp .cm false
/-- The copy, read. -/
abbrev cT : Zc K := .tp .cm true

theorem runs_rk (zs : Finset (Zc K)) (hz : zs.Nonempty) :
    Runs (fun r : Rk K => on zs (rk r : List (Sy M K))) (fun _ => (1 : A)) := by
  have h := ((Runs.pick (F := A) (fun f : Bool => on zs [(Sy.flag f : Sy M K)]) (fun _ => 1)).mul
    (Runs.wordstar (F := A) zs hz (be : Bl K → Sy M K))).mul (Runs.const (F := A) (on zs [(Sy.dot : Sy M K)]))
  refine h.congr ⟨fun r => ((r.1, r.2), ()), fun y => (y.1.1, y.1.2), fun r => rfl, fun y => rfl⟩ (fun r z => ?_)
    fun r => ?_
  · simp only [Equiv.coe_fn_mk, on_append, rk_eq]
    rfl
  · simp

/-- Emissions of a round: the next record is read on the list and written to the copy, the record
before it is read on the copy. -/
def emRd (d : RdG (List (Bl K))) : Zc K → List (Sy M K) := fun z =>
  on {lsT} (rm d.snd) z ++ on {cF} (rk d.snd) z ++ on {cT} (rk d.fst) z

-- What `on` means and what a read emits: the tape cases of the proofs below.
attribute [local simp] on emRd rk_eq rm_eq

theorem runs_rdG : Runs (emRd : RdG (List (Bl K)) → Zc K → List (Sy M K)) (fun _ => (1 : A)) := by
  have h1 := (runs_rk (A := A) (M := M) (K := K) {cT} ⟨cT, by simp⟩).mul
    (((Runs.const (Z := Zc K) fun z =>
      on {lsT, cF} [(Sy.flag false : Sy M K)] z ++ on {lsT} [Sy.mark] z).mul
    (Runs.wordstar {lsT, cF} ⟨lsT, by simp⟩ (be : Bl K → Sy M K))).mul
    (Runs.const (on {lsT, cF} [(Sy.dot : Sy M K)])))
  have h2 := (((Runs.pick (F := A) (Z := Zc K)
      (fun f : Bool => on {cT} [(Sy.flag f : Sy M K)]) (fun _ => 1)).mul
    (Runs.const (F := A) fun z =>
      on {lsT, cF} [(Sy.flag true : Sy M K)] z ++ on {lsT} [Sy.mark] z)).mul
    (Runs.wordstar (F := A) {lsT, cF, cT} ⟨lsT, by simp⟩ (be : Bl K → Sy M K))).mul
    (Runs.const (F := A) (on {lsT, cF, cT} [(Sy.dot : Sy M K)]))
  refine (h1.add h2).congr ⟨Sum.map (fun y => (y.1, (((), y.2), ()))) (fun y => (((y.1, ()), y.2), ())),
    Sum.map (fun y => (y.1, y.2.1.2)) (fun y => (y.1.1.1, y.1.2)), fun y => ?_, fun y => ?_⟩
    (fun y z => ?_) fun y => ?_
  · rcases y with ⟨a, b⟩ | ⟨a, b⟩ <;> rfl
  · rcases y with ⟨a, b⟩ | ⟨a, b⟩ <;> rfl
  · rcases y with ⟨a, b⟩ | ⟨a, b⟩
    all_goals
      simp only [Equiv.coe_fn_mk, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, emRd,
        RdG.fst, RdG.snd, rk_eq, rm_eq]
      by_cases hz : z = lsT
      · subst hz; simp
      · by_cases hz' : z = cF <;> by_cases hz'' : z = cT <;> simp [hz, hz', hz'']
  · rcases y with ⟨a, b⟩ | ⟨a, b⟩ <;> simp

/-- Emissions of the last reading with the comparison. -/
def emCm (y : XG (List (Bl K))) : Zc K → List (Sy M K) := fun z =>
  on {lsT} ((PlG y).flatMap rm) z ++ on {cF} ((PlG y).flatMap rk) z ++
    on {cT} ((QlG y).flatMap rk) z ++ on {lsT} [Sy.bar] z

theorem runs_cm : Runs (emCm : XG (List (Bl K)) → Zc K → List (Sy M K)) (fun _ => (1 : A)) := by
  have hk := (runs_rdG (A := A) (M := M) (K := K)).kstar fun d => ⟨lsT, by simp⟩
  have h := (((Runs.const (Z := Zc K) fun z =>
      on {lsT, cF} [(Sy.flag false : Sy M K)] z ++ on {lsT} [Sy.mark] z).mul
    (Runs.wordstar {lsT, cF} ⟨lsT, by simp⟩ (be : Bl K → Sy M K))).mul
    (Runs.const (on {lsT, cF} [(Sy.dot : Sy M K)]))).mul
    (hk.mul ((runs_rk {cT} ⟨cT, by simp⟩).mul (Runs.const (on {lsT} [(Sy.bar : Sy M K)]))))
  refine h.congr ⟨fun y => ((((), y.1), ()), y.2.1, y.2.2, ()), fun y => (y.1.1.2, y.2.1, y.2.2.1),
    fun y => rfl, fun y => rfl⟩ (fun y z => ?_) fun y => ?_
  · obtain ⟨w, ds, r⟩ := y
    simp only [Equiv.coe_fn_mk, emCm, PlG, QlG]
    by_cases hz : z = lsT
    · subst hz
      simp [List.flatMap_map]
    · by_cases hz' : z = cF <;> by_cases hz'' : z = cT <;>
        simp [hz, hz', hz'', List.flatMap_map]
  · simp

end Nc.Uni
