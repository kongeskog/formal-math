/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Nc.Uni.EvThm2

/-!
# The universal machine evaluates formulas: the other cases, and the input
-/

set_option linter.unusedSectionVars false

namespace Nc.Uni

open Finset NS1

variable {A : Type} [CommRing A] {θ : List Bool → A} {supp : Finset (List Bool)}

theorem tot_seq3 (m : Run A → A) (la lb : List (Run A)) (L : Run A → Run A → List (Run A)) :
    tot m (la.flatMap fun r => lb.flatMap fun s => (L r s).map fun t => ((r.seq s).seq t).tick t.out) =
      tot (fun r => tot (fun s => tot (fun t => m (((r.seq s).seq t).tick t.out)) (L r s)) lb) la := by
  rw [tot_flatMap]
  unfold tot
  congr 1
  refine List.map_congr_left fun r _ => ?_
  have h1 := tot_flatMap m lb fun s => (L r s).map fun t => ((r.seq s).seq t).tick t.out
  unfold tot at h1
  rw [h1]
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  rw [List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp, Run.tick, Run.seq]
  ring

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
  -- both: push a frame, evaluate `a`, keep its value in a frame, evaluate `b`, return to the frame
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
    unfold tot
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp, f]
    ring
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
