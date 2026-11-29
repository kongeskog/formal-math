/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Nc.Uni.EvThm

/-!
# The universal machine evaluates formulas: the cases with subformulas
-/

set_option linter.unusedSectionVars false

namespace Nc.Uni

open Finset NS1

variable {A : Type} [CommRing A] {θ : List Bool → A} {supp : Finset (List Bool)}

theorem tot_map (m : Run A → A) (l : List (Run A)) (f : Run A → Tree) :
    tot m (l.map fun r => r.tick (f r)) = tot (fun r => m (r.tick (f r))) l := by
  unfold tot
  rw [List.map_map]
  rfl

theorem cost_tick (r : Run A) (o : Tree) : ((r.tick o).cost : ℤ) = r.cost + 1 := by
  simp [Run.tick]

theorem cost_seq (r s : Run A) : ((r.seq s).cost : ℤ) = r.cost + s.cost := by
  simp [Run.seq]

/-- Both projections push a frame, evaluate the argument, then return the chosen record field. -/
theorem EvOK.project (tl : Bool) {a : Fm} {x : Tree} {l : List (Run A)}
    (ih : EvOK θ supp a x l) : EvOK θ supp ((if tl then Fm.tl else Fm.hd) a) x
      (l.map fun r => r.tick ((if tl then Tree.tl else Tree.hd) r.out)) := by
  intro σ ⟨ok, hm, ⟨c, hc, hF⟩, hx⟩ m Bd B h
  have hC := Cc_ge (supp := supp)
  rw [tot_map]
  cases tl
  case' false =>
    obtain ⟨o, a', rfl, hl, rfl⟩ := inv_hd hF
    let op : Fin 11 := 2; let fk := Kd.HD; let proj := Tree.hd
    let isTl : Bool := false; let d1 : Fin 9 := 5; let pick : ℕ → ℕ → ℕ := fun p _ => p
  case' true =>
    obtain ⟨o, a', rfl, hl, rfl⟩ := inv_tl hF
    let op : Fin 11 := 3; let fk := Kd.TL; let proj := Tree.tl
    let isTl : Bool := true; let d1 : Fin 9 := 6; let pick : ℕ → ℕ → ℕ := fun _ q => q
  all_goals
    refine toOp (c := op) ok hm hc hl fun σ1 ok1 hm1 h11 h12 h13 h14 hh1 hi1 => ?_
    refine step1 ok1 hm1 h11 ok1.nil rfl rfl rfl rfl ?_
    have hh2 : σ.heap ⊆ (nx σ1 (mkSD .E 2 3 8 0 fk 4) 0 0 0).heap :=
      fun _ hc => heap_nx σ1 _ _ _ _ (hh1 hc)
    refine ih _ ⟨ok1.nx _ _ _ _, rfl, ⟨a', h12.mono (heap_nx σ1 _ _ _ _), rfl⟩,
      by change Rep _ (σ1.regs 3) x; rw [h13]; exact hx.mono hh2⟩ _
      (fun r => Bd (r.tick (proj r.out)) + 2) _ fun r hr => ?_
    obtain ⟨k1, k2⟩ := h (r.tick (proj r.out)) (List.mem_map.2 ⟨r, hr, rfl⟩)
    rw [cost_tick] at k2
    refine ⟨fun σ3 v ok3 hm3 h31 h32 hh3 hi3 hv => ?_, by linarith⟩
    refine step1 ok3 hm3 h32 (hh3 (new_nx σ1 _ 0 0 0)) rfl rfl rfl rfl ?_
    subst h31
    have ok4 := ok3.nx (mkSD (.HT isTl) 1 5 0 0) (σ1.regs 4) (σ1.regs 0) (σ1.regs 0)
    obtain ⟨p, q, s, hrec, hp, hq⟩ := (hv.mono (heap_nx σ3 _ _ _ _)).load ok4
    generalize decide (r.out ≠ .nil) = b at hrec
    refine step1 ok4 rfl rfl hrec (by cases b <;> rfl) (by cases b <;> rfl) rfl
      (by cases b <;> rfl) ?_
    refine (k1 (nx _ (mkSD .R d1 2 0 0) p q s) (pick p q) (ok4.nx _ p q s) rfl rfl h14
      (fun _ hc => heap_nx _ _ _ _ _ (heap_nx _ _ _ _ _ (hh3 (hh2 hc))))
      (hi3.trans hi1) ?_).mono (by linarith)
    apply Rep.mono (heap_nx _ _ _ _ _)
    assumption

/-- Common setup for `cons`, `ite`, `run`: read opcode `op`, push frame `fk` holding `a'.tl`,
`x`, and the continuation frame, and evaluate `a'.hd` at `x`. -/
theorem EvOK.pushPair {σ : St supp} (ok : OKs σ) (hm : σ.mode = .E) {o a' : Tree}
    {x : Tree} {op : Fin 11} {fk : Kd} (hc : Rep σ.heap (σ.regs 1) (.cons o a')) (hl : o.len = op)
    (hx : Rep σ.heap (σ.regs 2) x)
    (h0 : step supp (.D op) .N false = sd (.K fk) 2 3 4 0)
    (h1 : step supp (.D op) .N true = none)
    {la : List (Run A)} (iha : EvOK θ supp (Fm.ofTree a'.hd) x la)
    {M : Run A → A} {Bd' : Run A → ℤ} {B : ℤ}
    (hcont : ∀ r ∈ la, ∀ (σ3 : St supp) (v q : ℕ), OKs σ3 → σ3.mode = .R → σ3.regs 1 = v →
      ((fk, ![σ3.regs 2, q, σ.regs 2, σ.regs 3]) : Rec Kd) ∈ σ3.heap →
      σ.heap ⊆ σ3.heap → σ3.inp = σ.inp → Rep σ3.heap v r.out → Rep σ3.heap q a'.tl →
      Mach.SumTo (UM θ supp) σ3 (M r) (Bd' r))
    (hB : ∀ r ∈ la, Cc supp * r.cost + Bd' r ≤ B - 13) :
    Mach.SumTo (UM θ supp) σ (tot M la) B := by
  refine toOp (c := op) ok hm hc hl fun σ1 ok1 hm1 h11 h12 h13 h14 hh1 hi1 => ?_
  refine step1 ok1 hm1 h11 ok1.nil h0 h1 rfl rfl ?_
  set σ2 := nx σ1 (mkSD (.K fk) 2 3 4 0) 0 0 0
  have ok2 : OKs σ2 := ok1.nx _ 0 0 0
  obtain ⟨p, q, s, hrec, hp, hq⟩ := (h12.mono (heap_nx σ1 _ 0 0 0)).load ok2
  generalize decide (a' ≠ .nil) = bt at hrec
  refine step1 ok2 rfl rfl hrec (by cases bt <;> rfl) (by cases bt <;> rfl) rfl
    (by cases bt <;> rfl) ?_
  have hh2 : σ.heap ⊆ (nx σ2 (mkSD .E 5 2 8 0 fk 6 2 3) p q s).heap :=
    fun _ hc => heap_nx _ _ _ _ _ (heap_nx _ _ _ _ _ (hh1 hc))
  refine (iha _ ⟨ok2.nx _ _ _ _, rfl, ⟨a'.hd, hp.mono (heap_nx _ _ _ _ _), rfl⟩,
    by change Rep _ (σ2.regs 2) x; rw [show σ2.regs 2 = σ.regs 2 from h13]; exact hx.mono hh2⟩
    M Bd' (B - 13) fun r hr => ⟨fun σ3 v ok3 hm3 h31 h32 hh3 hi3 hv => ?_, hB r hr⟩).mono
    (by omega)
  have hfr : ((fk, ![σ2.n + 1, q, σ2.regs 2, σ2.regs 3]) : Rec Kd) ∈ σ3.heap :=
    hh3 (new_nx σ2 (mkSD .E 5 2 8 0 fk 6 2 3) p q s)
  have hr2 : σ2.regs 2 = σ.regs 2 := h13
  have hr3 : σ2.regs 3 = σ.regs 3 := h14
  change σ3.regs 2 = σ2.n + 1 at h32
  rw [← h32, hr2, hr3] at hfr
  exact hcont r hr σ3 v q ok3 hm3 h31 hfr (fun _ hc => hh3 (hh2 hc)) (hi3.trans hi1) hv
    ((hq.mono (heap_nx _ _ _ _ _)).mono hh3)

theorem EvOK.ite {a b c : Fm} {x : Tree} {la : List (Run A)} {L : Run A → List (Run A)}
    (iha : EvOK θ supp a x la) (ihb : ∀ r ∈ la, r.out ≠ .nil → EvOK θ supp b x (L r))
    (ihc : ∀ r ∈ la, r.out = .nil → EvOK θ supp c x (L r)) :
    EvOK θ supp (.ite a b c) x (la.flatMap fun r => (L r).map fun s => (r.seq s).tick s.out) := by
  intro σ ⟨ok, hm, ⟨c', hc, hF⟩, hx⟩ m Bd B h
  obtain ⟨o, a', rfl, hl, rfl, rfl, rfl⟩ := inv_ite hF
  have hC := Cc_ge (supp := supp)
  rw [tot_seq m la L fun r s => s.out]
  refine EvOK.pushPair (op := 5) (fk := .IT) ok hm hc hl hx rfl rfl iha
    (Bd' := fun r => B - Cc supp * r.cost - Cc supp + 3) (fun r hr σ3 v q ok3 hm3 h31 hfr hh3 hi3 hv
      hq3 => ?_) (fun r _ => by linarith)
  refine step1 ok3 hm3 rfl hfr rfl rfl rfl rfl ?_
  subst h31
  set σ4 := nx σ3 (mkSD .I 1 5 6 7) q (σ.regs 2) (σ.regs 3)
  have ok4 : OKs σ4 := ok3.nx _ _ _ _
  have hh4 : σ.heap ⊆ σ4.heap := fun _ hc => heap_nx _ _ _ _ _ (hh3 hc)
  have hq4 : Rep σ4.heap q a'.tl := hq3.mono (heap_nx _ _ _ _ _)
  obtain ⟨y1, y2, y3, hrec4, -, -⟩ := (hv.mono (heap_nx _ _ _ _ _)).load ok4
  obtain ⟨bv, hbv⟩ : ∃ bv, bv = decide (r.out ≠ .nil) := ⟨_, rfl⟩
  rw [← hbv] at hrec4
  cases bv
  case' false => have ih := ihc r hr (by simpa using hbv); let br := a'.tl.tl; let d1 : Fin 9 := 6
  case' true => have ih := ihb r hr (by simpa using hbv); let br := a'.tl.hd; let d1 : Fin 9 := 5
  -- both: test the value, load the pair of the branches, evaluate the chosen one
  all_goals
    refine step1 ok4 rfl rfl hrec4 rfl rfl rfl rfl ?_
    set σ5 := nx σ4 (mkSD (.IB _) 2 3 4 0) y1 y2 y3
    have ok5 : OKs σ5 := ok4.nx _ _ _ _
    obtain ⟨z1, z2, z3, hrec5, hz1, hz2⟩ := (hq4.mono (heap_nx _ _ _ _ _)).load ok5
    generalize decide (a'.tl ≠ .nil) = bu at hrec5
    refine step1 ok5 rfl rfl hrec5 (by cases bu <;> rfl) (by cases bu <;> rfl) rfl
      (by cases bu <;> rfl) ?_
    have hh6 : σ.heap ⊆ (nx σ5 (mkSD .E d1 2 3 0) z1 z2 z3).heap :=
      fun _ hc => heap_nx _ _ _ _ _ (heap_nx _ _ _ _ _ (hh4 hc))
    refine (ih (nx σ5 (mkSD .E d1 2 3 0) z1 z2 z3) ⟨ok5.nx _ _ _ _, rfl,
      ⟨br, by apply Rep.mono (heap_nx _ _ _ _ _); assumption, rfl⟩, hx.mono hh6⟩
      (fun s' => m ((r.seq s').tick s'.out)) (fun s' => Bd ((r.seq s').tick s'.out))
      (B - Cc supp * r.cost - Cc supp) fun s' hs' => ?_).mono (by linarith)
    obtain ⟨k1, k2⟩ := h ((r.seq s').tick s'.out)
      (List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨s', hs', rfl⟩⟩)
    rw [cost_tick, cost_seq] at k2
    exact ⟨by rw [show (nx σ5 (mkSD .E d1 2 3 0) z1 z2 z3).inp = σ.inp from hi3]
              exact k1.heap hh6, by linarith⟩

end Nc.Uni
