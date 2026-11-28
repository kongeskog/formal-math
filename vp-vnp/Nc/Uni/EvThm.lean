/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Nc.Uni.EvalU

/-!
# The universal machine evaluates formulas
-/

set_option linter.unusedSectionVars false

namespace Nc.Uni

open Finset NS1

variable {A : Type} [CommRing A] {θ : List Bool → A} {supp : Finset (List Bool)}

section Inv

theorem inv_quote {c c0 : Tree} (h : Fm.ofTree c = .quote c0) :
    (c = .nil ∧ c0 = .nil) ∨ ∃ o, c = .cons o c0 ∧ o.len = 0 := by
  rcases c with _ | ⟨o, a⟩ <;> rw [Fm.ofTree] at h <;> [skip; split at h] <;> simp_all

theorem inv_id {c : Tree} (h : Fm.ofTree c = .id) : ∃ o a, c = .cons o a ∧ o.len = 1 := by
  rcases c with _ | ⟨o, a⟩ <;> rw [Fm.ofTree] at h <;> [skip; split at h] <;> simp_all

theorem inv_hd {c : Tree} {a0 : Fm} (h : Fm.ofTree c = .hd a0) :
    ∃ o a, c = .cons o a ∧ o.len = 2 ∧ Fm.ofTree a = a0 := by
  rcases c with _ | ⟨o, a⟩ <;> rw [Fm.ofTree] at h <;> [skip; split at h] <;> simp_all

theorem inv_tl {c : Tree} {a0 : Fm} (h : Fm.ofTree c = .tl a0) :
    ∃ o a, c = .cons o a ∧ o.len = 3 ∧ Fm.ofTree a = a0 := by
  rcases c with _ | ⟨o, a⟩ <;> rw [Fm.ofTree] at h <;> [skip; split at h] <;> simp_all

theorem inv_cons {c : Tree} {a0 b0 : Fm} (h : Fm.ofTree c = .cons a0 b0) :
    ∃ o a, c = .cons o a ∧ o.len = 4 ∧ Fm.ofTree a.hd = a0 ∧ Fm.ofTree a.tl = b0 := by
  rcases c with _ | ⟨o, a⟩ <;> rw [Fm.ofTree] at h <;> [skip; split at h] <;> simp_all

theorem inv_ite {c : Tree} {a0 b0 c0 : Fm} (h : Fm.ofTree c = .ite a0 b0 c0) :
    ∃ o a, c = .cons o a ∧ o.len = 5 ∧ Fm.ofTree a.hd = a0 ∧ Fm.ofTree a.tl.hd = b0 ∧
      Fm.ofTree a.tl.tl = c0 := by
  rcases c with _ | ⟨o, a⟩ <;> rw [Fm.ofTree] at h <;> [skip; split at h] <;> simp_all

theorem inv_run {c : Tree} {a0 b0 : Fm} (h : Fm.ofTree c = .run a0 b0) :
    ∃ o a, c = .cons o a ∧ o.len = 6 ∧ Fm.ofTree a.hd = a0 ∧ Fm.ofTree a.tl = b0 := by
  rcases c with _ | ⟨o, a⟩ <;> rw [Fm.ofTree] at h <;> [skip; split at h] <;> simp_all

theorem inv_guess {c : Tree} (h : Fm.ofTree c = .guess) : ∃ o a, c = .cons o a ∧ o.len = 7 := by
  rcases c with _ | ⟨o, a⟩ <;> rw [Fm.ofTree] at h <;> [skip; split at h] <;> simp_all

theorem inv_fail {c : Tree} (h : Fm.ofTree c = .fail) :
    ∃ o a, c = .cons o a ∧ (o.len = 8 ∨ o.len = 10 ∨ 11 ≤ o.len) := by
  rcases c with _ | ⟨o, a⟩ <;> rw [Fm.ofTree] at h <;> [skip; split at h] <;> simp_all
  omega

theorem inv_theta {c : Tree} {a0 : Fm} (h : Fm.ofTree c = .theta a0) :
    ∃ o a, c = .cons o a ∧ o.len = 9 ∧ Fm.ofTree a = a0 := by
  rcases c with _ | ⟨o, a⟩ <;> rw [Fm.ofTree] at h <;> [skip; split at h] <;> simp_all

end Inv

/-- The sum over the runs of their weights times `m`. -/
def tot (m : Run A → A) (l : List (Run A)) : A := (l.map fun r => r.th * m r).sum

theorem tot_nil (m : Run A → A) : tot m [] = 0 := rfl

theorem tot_append (m : Run A → A) (l l' : List (Run A)) :
    tot m (l ++ l') = tot m l + tot m l' := by simp [tot]

theorem tot_flatMap (m : Run A → A) {ι : Type*} (l : List ι) (f : ι → List (Run A)) :
    tot m (l.flatMap f) = (l.map fun i => tot m (f i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, tot_append, ih, List.map_cons, List.sum_cons]

theorem tot_map (m : Run A → A) (l : List (Run A)) (f : Run A → Tree) :
    tot m (l.map fun r => r.tick (f r)) = tot (fun r => m (r.tick (f r))) l := by
  unfold tot; rw [List.map_map]; rfl

/-- One run after the other. -/
theorem tot_seq (m : Run A → A) (la : List (Run A)) (L : Run A → List (Run A))
    (o : Run A → Run A → Tree) :
    tot m (la.flatMap fun r => (L r).map fun s => (r.seq s).tick (o r s)) =
      tot (fun r => tot (fun s => m ((r.seq s).tick (o r s))) (L r)) la := by
  rw [tot_flatMap]
  unfold tot
  congr 1
  refine List.map_congr_left fun r _ => ?_
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp, Run.tick, Run.seq]
  ring

theorem tot_seq3 (m : Run A → A) (la lb : List (Run A)) (L : Run A → Run A → List (Run A)) :
    tot m (la.flatMap fun r => lb.flatMap fun s =>
        (L r s).map fun t => ((r.seq s).seq t).tick t.out) =
      tot (fun r => tot (fun s => tot (fun t =>
        m (((r.seq s).seq t).tick t.out)) (L r s)) lb) la := by
  rw [tot_flatMap]
  unfold tot
  congr 1
  refine List.map_congr_left fun r _ => ?_
  have h1 := tot_flatMap m lb fun s => (L r s).map fun t => ((r.seq s).seq t).tick t.out
  unfold tot at h1
  rw [h1, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  rw [List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp, Run.tick, Run.seq]
  ring

variable (supp) in
/-- Steps of the machine for one step of the evaluation. -/
def Cc : ℤ := 40 + 2 * (Lm supp : ℤ)

theorem Cc_ge : 40 ≤ Cc supp := by unfold Cc; omega

theorem Cc_det {o : Tree} {b B : ℤ}
    (h : Cc supp * ((Run.det 1 o : Run A).cost : ℤ) + b ≤ B) : Cc supp + b ≤ B := by
  rw [← mul_one (Cc supp)]; exact h

theorem cost_tick (r : Run A) (o : Tree) : ((r.tick o).cost : ℤ) = r.cost + 1 := by simp [Run.tick]

theorem cost_seq (r s : Run A) : ((r.seq s).cost : ℤ) = r.cost + s.cost := by simp [Run.seq]

/-- The machine is about to evaluate the formula `F` at the tree `x`. -/
structure ES (σ : St supp) (F : Fm) (x : Tree) : Prop where
  ok : OKs σ
  mode : σ.mode = .E
  fm : ∃ c, Rep σ.heap (σ.regs 1) c ∧ Fm.ofTree c = F
  arg : Rep σ.heap (σ.regs 2) x

variable (θ supp) in
/-- The machine evaluates the formula correctly. -/
def EvOK (F : Fm) (x : Tree) (l : List (Run A)) : Prop :=
  ∀ σ : St supp, ES σ F x → ∀ (m : Run A → A) (Bd : Run A → ℤ) (B : ℤ),
    (∀ r ∈ l, KS θ supp .R σ.heap (σ.regs 3) σ.inp r.out (m r) (Bd r) ∧
      Cc supp * r.cost + Bd r ≤ B) →
    Mach.SumTo (UM θ supp) σ (tot m l) B

theorem EvOK.quote (c0 x : Tree) : EvOK θ supp (.quote c0) x [.det 1 c0] := by
  intro σ ⟨ok, hm, ⟨c, hc, hF⟩, hx⟩ m Bd B h
  obtain ⟨hk, hB⟩ := h (.det 1 c0) (by simp)
  have ht : tot m [.det 1 c0] = m (.det 1 c0) := by simp [tot, Run.det]
  rw [ht]
  have hC := Cc_ge (supp := supp); have hB' := Cc_det hB
  rcases inv_quote hF with ⟨rfl, rfl⟩ | ⟨o, rfl, hl⟩
  · have h0 : σ.regs 1 = 0 := hc
    refine step1 ok hm h0 ok.nil rfl rfl rfl rfl ?_
    exact (hk (nx σ (mkSD .R 1 3 0 0) 0 0 0) 0 (ok.nx _ _ _ _) rfl h0 rfl
      (heap_nx σ _ _ _ _) rfl rfl).mono (by linarith)
  · refine toOp (c := 0) ok hm hc hl fun σ1 ok1 hm1 h11 h12 h13 h14 hh1 hi1 => ?_
    refine step1 ok1 hm1 h11 ok1.nil rfl rfl rfl rfl ?_
    exact (hk (nx σ1 (mkSD .R 2 4 0 0) 0 0 0) (σ1.regs 2) (ok1.nx _ _ _ _) rfl rfl h14
      (fun _ h => heap_nx σ1 _ _ _ _ (hh1 h)) hi1 (h12.mono (heap_nx σ1 _ _ _ _))).mono
      (by linarith)

theorem EvOK.id (x : Tree) : EvOK θ supp .id x [.det 1 x] := by
  intro σ ⟨ok, hm, ⟨c, hc, hF⟩, hx⟩ m Bd B h
  obtain ⟨hk, hB⟩ := h (.det 1 x) (by simp)
  have ht : tot m [.det 1 x] = m (.det 1 x) := by simp [tot, Run.det]
  rw [ht]
  have hC := Cc_ge (supp := supp); have hB' := Cc_det hB
  obtain ⟨o, a, rfl, hl⟩ := inv_id hF
  refine toOp (c := 1) ok hm hc hl fun σ1 ok1 hm1 h11 h12 h13 h14 hh1 hi1 => ?_
  refine step1 ok1 hm1 h11 ok1.nil rfl rfl rfl rfl ?_
  refine (hk (nx σ1 (mkSD .R 3 4 0 0) 0 0 0) (σ1.regs 3) (ok1.nx _ _ _ _) rfl rfl h14
    (fun _ h => heap_nx σ1 _ _ _ _ (hh1 h)) hi1 ?_).mono (by linarith)
  rw [h13]; exact hx.mono fun _ h => heap_nx σ1 _ _ _ _ (hh1 h)

theorem EvOK.fail (x : Tree) : EvOK θ supp .fail x [] := by
  intro σ ⟨ok, hm, ⟨c, hc, hF⟩, hx⟩ m Bd B h
  rw [tot_nil]
  obtain ⟨o, a, rfl, hl | hl | hl⟩ := inv_fail hF
  · refine toOp (c := 8) ok hm hc hl fun σ1 ok1 hm1 h11 _ _ _ _ _ => ?_
    exact sumTo_stuck ok1 hm1 h11 ok1.nil rfl rfl (by simp) _
  · refine toOp (c := 10) ok hm hc hl fun σ1 ok1 hm1 h11 _ _ _ _ _ => ?_
    exact sumTo_stuck ok1 hm1 h11 ok1.nil rfl rfl (by simp) _
  · obtain ⟨p, q, s, hrec, hp, -⟩ := hc
    refine step1 ok hm rfl hrec rfl rfl rfl rfl ?_
    exact dstuck (θ := θ) (B := B - 1) o 0 (by omega) _ p (ok.nx _ _ _ _) rfl rfl
      (hp.mono (heap_nx σ _ _ _ _)) (by omega)

/-- Both projections push a frame, evaluate the argument, then return the chosen record field. -/
private theorem EvOK.project (tl : Bool) {a : Fm} {x : Tree} {l : List (Run A)}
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
private theorem EvOK.pushPair {σ : St supp} (ok : OKs σ) (hm : σ.mode = .E) {o a' : Tree}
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

/-- A pair and a call both evaluate two formulas one after the other and keep the first value in a
frame; then a pair returns the two values, and a call evaluates the first value at the second. -/
private theorem EvOK.two (call : Bool) {a b : Fm} {x : Tree} {la lb : List (Run A)}
    {L : Run A → Run A → List (Run A)} (iha : EvOK θ supp a x la) (ihb : EvOK θ supp b x lb)
    (ihc : call → ∀ r ∈ la, ∀ s ∈ lb, EvOK θ supp (Fm.ofTree r.out) s.out (L r s)) :
    EvOK θ supp (if call then .run a b else .cons a b) x
      (if call then
        la.flatMap fun r => lb.flatMap fun s => (L r s).map fun t => ((r.seq s).seq t).tick t.out
      else la.flatMap fun r => lb.map fun s => (r.seq s).tick (.cons r.out s.out)) := by
  intro σ ⟨ok, hm, ⟨c, hc, hF⟩, hx⟩ m Bd B h
  have hC := Cc_ge (supp := supp)
  cases call
  case' false =>
    obtain ⟨o, a', rfl, hl, rfl, rfl⟩ := inv_cons hF
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [tot_seq m la (fun _ => lb) fun r s => .cons r.out s.out]
    let op : Fin 11 := 4; let fk1 := Kd.CO1; let fk2 := Kd.CO2
    let M : Run A → Run A → A := fun r s => m ((r.seq s).tick (.cons r.out s.out))
  case' true =>
    obtain ⟨o, a', rfl, hl, rfl, rfl⟩ := inv_run hF
    simp only [↓reduceIte] at h ⊢
    rw [tot_seq3]
    let op : Fin 11 := 6; let fk1 := Kd.RU1; let fk2 := Kd.RU2
    let M : Run A → Run A → A := fun r s =>
      tot (fun t => m (((r.seq s).seq t).tick t.out)) (L r s)
  all_goals
    refine EvOK.pushPair (op := op) (fk := fk1) ok hm hc hl hx rfl rfl iha
      (Bd' := fun r => B - Cc supp * r.cost - Cc supp + 2)
      (fun r hr σ3 v q ok3 hm3 h31 hfr hh3 hi3 hv hq3 => ?_) (fun r _ => by linarith)
    refine step1 ok3 hm3 rfl hfr rfl rfl rfl rfl ?_
    subst h31
    set σ4 := nx σ3 (mkSD .E 5 6 8 0 fk2 1 7) q (σ.regs 2) (σ.regs 3)
    have ok4 : OKs σ4 := ok3.nx _ _ _ _
    have hh4 : σ.heap ⊆ σ4.heap := fun _ hc => heap_nx _ _ _ _ _ (hh3 hc)
    refine (ihb σ4 ⟨ok4, rfl, ⟨a'.tl, hq3.mono (heap_nx _ _ _ _ _), rfl⟩, hx.mono hh4⟩
      (fun s => M r s) (fun s => B - Cc supp * r.cost - Cc supp * s.cost - Cc supp + 1)
      (B - Cc supp * r.cost - Cc supp + 1) fun s' hs' =>
        ⟨fun σ5 v' ok5 hm5 h51 h52 hh5 hi5 hv' => ?_, by linarith⟩).mono (by linarith)
    refine step1 ok5 hm5 h52 (hh5 (new_nx σ3 _ q (σ.regs 2) (σ.regs 3))) rfl rfl rfl rfl ?_
    subst h51
  -- the call: evaluate the first value at the second
  · have hh6 : σ.heap ⊆ (nx σ5 (mkSD .E 5 1 6 0) (σ3.regs 1) (σ.regs 3) (σ3.regs 0)).heap :=
      fun _ hc => heap_nx _ _ _ _ _ (hh5 (hh4 hc))
    refine (ihc rfl r hr s' hs' (nx σ5 (mkSD .E 5 1 6 0) (σ3.regs 1) (σ.regs 3) (σ3.regs 0))
      ⟨ok5.nx _ _ _ _, rfl,
      ⟨r.out, ((hv.mono (heap_nx _ _ _ _ _)).mono hh5).mono (heap_nx _ _ _ _ _), rfl⟩,
      hv'.mono (heap_nx _ _ _ _ _)⟩ (fun t => m (((r.seq s').seq t).tick t.out))
      (fun t => Bd (((r.seq s').seq t).tick t.out))
      (B - Cc supp * r.cost - Cc supp * s'.cost - Cc supp) fun t ht => ?_).mono (by linarith)
    obtain ⟨k1, k2⟩ := h (((r.seq s').seq t).tick t.out)
      (List.mem_flatMap.2 ⟨r, hr, List.mem_flatMap.2 ⟨s', hs', List.mem_map.2 ⟨t, ht, rfl⟩⟩⟩)
    rw [cost_tick, cost_seq, cost_seq] at k2
    refine ⟨?_, by linarith⟩
    rw [show (nx σ5 (mkSD .E 5 1 6 0) (σ3.regs 1) (σ.regs 3) (σ3.regs 0)).inp =
      σ.inp from hi5.trans hi3]
    exact k1.heap hh6
  -- the pair: return the record of the two values
  · obtain ⟨k1, k2⟩ := h ((r.seq s').tick (.cons r.out s'.out))
      (List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨s', hs', rfl⟩⟩)
    rw [cost_tick, cost_seq] at k2
    refine (k1 (nx σ5 (mkSD .R 8 6 0 0 .C 5 1) (σ3.regs 1) (σ.regs 3) (σ3.regs 0))
      (σ5.n + 1) (ok5.nx _ _ _ _) rfl rfl rfl
      (fun _ hc => heap_nx _ _ _ _ _ (hh5 (hh4 hc))) (hi5.trans hi3)
      ⟨σ3.regs 1, σ5.regs 1, σ5.regs 0, new_nx σ5 _ (σ3.regs 1) (σ.regs 3) (σ3.regs 0),
        ((hv.mono (heap_nx _ _ _ _ _)).mono hh5).mono (heap_nx _ _ _ _ _),
        hv'.mono (heap_nx _ _ _ _ _)⟩).mono (by linarith)

theorem EvOK.guess (x : Tree) : EvOK θ supp .guess x [.det 1 .nil, .det 1 Tree.one] := by
  intro σ ⟨ok, hm, ⟨c, hc, hF⟩, hx⟩ m Bd B h
  obtain ⟨hk0, hB0⟩ := h (.det 1 .nil) (by simp)
  obtain ⟨hk1, hB1⟩ := h (.det 1 Tree.one) (by simp)
  have ht : tot m [.det 1 .nil, .det 1 Tree.one] =
      1 * m (.det 1 .nil) + 1 * m (.det 1 Tree.one) := by simp [tot, Run.det]
  rw [ht]
  have hC := Cc_ge (supp := supp); have hB0' := Cc_det hB0; have hB1' := Cc_det hB1
  obtain ⟨o, a, rfl, hl⟩ := inv_guess hF
  refine toOp (c := 7) ok hm hc hl fun σ1 ok1 hm1 h11 h12 h13 h14 hh1 hi1 => ?_
  let r0 : Ru supp := ⟨(.D 7, .N, false), by rfl⟩
  let r1 : Ru supp := ⟨(.D 7, .N, true), by rfl⟩
  have hfire : ∀ st' : (UM θ supp).Step,
      Mach.Fire σ1 st' ↔ st' = (r0, envOf σ1 0 0 0) ∨ st' = (r1, envOf σ1 0 0 0) := fun st' => by
    rw [fire_iff ok1 (by rw [hm1]; change (.N, ![σ1.regs 1, 0, 0, 0]) ∈ _; rw [h11]; exact ok1.nil),
      hm1]
    constructor
    · rcases st' with ⟨⟨⟨m', k', b⟩, hb⟩, env⟩
      rintro ⟨hs, hk, -, he⟩
      change m' = .D 7 at hs; change k' = .N at hk; subst m' k'
      cases b
      · exact Or.inl (Prod.ext (Subtype.ext rfl) he)
      · exact Or.inr (Prod.ext (Subtype.ext rfl) he)
    · rintro (rfl | rfl) <;> exact ⟨rfl, rfl, List.nil_prefix, rfl⟩
  have g0 := hk0 (nx σ1 (mkSD .R 0 4 0 0) 0 0 0) 0
    (ok1.nx _ _ _ _) rfl ok1.r0 h14 (fun _ h => heap_nx σ1 _ _ _ _ (hh1 h)) hi1 rfl
  have g1 := hk1 (nx σ1 (mkSD .R 8 4 0 0 .C) 0 0 0) (σ1.n + 1)
    (ok1.nx _ _ _ _) rfl rfl h14 (fun _ h => heap_nx σ1 _ _ _ _ (hh1 h)) hi1
    ⟨σ1.regs 0, σ1.regs 0, σ1.regs 0, new_nx σ1 _ 0 0 0, ok1.r0, ok1.r0⟩
  have h9 := Mach.SumTo.two (P := UM θ supp) (by rw [hm1]; simp [UM]) (r0, envOf σ1 0 0 0)
    (r1, envOf σ1 0 0 0)
    (fun e => by have := congrArg (fun x => x.1.1.2.2) e; simp [r0, r1] at this) hfire
    (by rw [nxt_eq (θ := θ) (supp := supp) (md := .D 7) (κ := .N) (b := false) rfl]
        exact g0.mono (B' := B - 12) (by linarith))
    (by rw [nxt_eq (θ := θ) (supp := supp) (md := .D 7) (κ := .N) (b := true) rfl]
        exact g1.mono (B' := B - 12) (by linarith))
  exact h9.mono (by omega)

theorem EvOK.theta (hθ : ∀ q, q ∉ supp → θ q = 0) {a : Fm} {x : Tree} {l : List (Run A)}
    (ih : EvOK θ supp a x l) :
    EvOK θ supp (.theta a) x (l.map fun r => ⟨r.cost + 1, r.th * θ r.out.path, .nil⟩) := by
  intro σ ⟨ok, hm, ⟨c, hc, hF⟩, hx⟩ m Bd B h
  obtain ⟨o, a', rfl, hl, rfl⟩ := inv_theta hF
  have hC := Cc_ge (supp := supp)
  let f : Run A → Run A := fun r => ⟨r.cost + 1, r.th * θ r.out.path, .nil⟩
  have ht : tot m (l.map f) = tot (fun r => θ r.out.path * m (f r)) l := by
    unfold tot; rw [List.map_map]; congr 1
    refine List.map_congr_left fun r _ => ?_; simp only [Function.comp, f]; ring
  change Mach.SumTo (UM θ supp) σ (tot m (l.map f)) B
  rw [ht]
  refine toOp (c := 9) ok hm hc hl fun σ1 ok1 hm1 h11 h12 h13 h14 hh1 hi1 => ?_
  refine step1 ok1 hm1 h11 ok1.nil rfl rfl rfl rfl ?_
  have hh2 : σ.heap ⊆ (nx σ1 (mkSD .E 2 3 8 0 .TH 4) 0 0 0).heap :=
    fun _ hc => heap_nx σ1 _ _ _ _ (hh1 hc)
  refine ih _ ⟨ok1.nx _ _ _ _, rfl, ⟨a', h12.mono (heap_nx σ1 _ _ _ _), rfl⟩,
    by change Rep _ (σ1.regs 3) x; rw [h13]; exact hx.mono hh2⟩ _
    (fun r => Bd (f r) + 2 + 2 * (Lm supp : ℤ)) _ fun r hr => ?_
  obtain ⟨k1, k2⟩ := h (f r) (List.mem_map.2 ⟨r, hr, rfl⟩)
  have hcost : ((f r).cost : ℤ) = r.cost + 1 := by simp [f]
  rw [hcost] at k2
  refine ⟨fun σ3 v ok3 hm3 h31 h32 hh3 hi3 hv => ?_, by unfold Cc at *; linarith⟩
  by_cases hp : ([] : List Bool) ∈ pre supp
  · refine step1 ok3 hm3 h32 (hh3 (new_nx σ1 _ 0 0 0)) (dif_pos hp) rfl rfl rfl ?_
    have h4 := readName (θ := θ) hθ (S := m (f r)) (B := Bd (f r)) r.out ⟨[], hp⟩
      (nx σ3 (mkSD (.TH ⟨[], hp⟩) 1 5 0 0) (σ1.regs 4) (σ1.regs 0) (σ1.regs 0))
      (ok3.nx _ _ _ _) rfl
      (by change Rep _ (σ3.regs 1) r.out; rw [h31]; exact hv.mono (heap_nx _ _ _ _ _))
      (by rw [show (nx σ3 (mkSD (.TH ⟨[], hp⟩) 1 5 0 0)
                (σ1.regs 4) (σ1.regs 0) (σ1.regs 0)).regs 2 = σ.regs 3 from h14,
            show (nx σ3 (mkSD (.TH ⟨[], hp⟩) 1 5 0 0)
                (σ1.regs 4) (σ1.regs 0) (σ1.regs 0)).inp = σ.inp from hi3.trans hi1]
          exact k1.heap fun _ hc => heap_nx _ _ _ _ _ (hh3 (hh2 hc)))
    simp only [List.length_nil, Nat.sub_zero, List.nil_append] at h4
    exact h4.mono (by linarith)
  · rw [show θ r.out.path = 0 by simpa using not_pre hp hθ r.out.path, zero_mul]
    exact sumTo_stuck ok3 hm3 h32 (hh3 (new_nx σ1 _ 0 0 0)) (dif_neg hp) rfl (by simp) _

/-- **The machine evaluates all formulas.** -/
theorem evOK (hθ : ∀ q, q ∉ supp → θ q = 0) {F : Fm} {x : Tree} {l : List (Run A)}
    (h : Ev θ F x l) : EvOK θ supp F x l := by
  induction h with
  | quote c x => exact EvOK.quote c x
  | id x => exact EvOK.id x
  | hd _ ih => exact EvOK.project false ih
  | tl _ ih => exact EvOK.project true ih
  | cons _ _ iha ihb => exact EvOK.two false (L := fun _ _ => []) iha ihb nofun
  | ite _ _ _ iha ihb ihc => exact EvOK.ite iha ihb ihc
  | run _ _ _ iha ihb ih => exact EvOK.two true iha ihb fun _ => ih
  | guess x => exact EvOK.guess x
  | fail x => exact EvOK.fail x
  | theta _ ih => exact EvOK.theta hθ ih

end Nc.Uni
