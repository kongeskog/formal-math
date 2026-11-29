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

variable (supp) in
/-- Steps of the machine for one step of the evaluation. -/
def Cc : ℤ := 40 + 2 * (Lm supp : ℤ)

theorem Cc_ge : 40 ≤ Cc supp := by
  unfold Cc
  omega

/-- The cost bound of a run `.det 1 o`, whose cost is 1. -/
theorem Cc_det {o : Tree} {b B : ℤ} (h : Cc supp * ((Run.det 1 o : Run A).cost : ℤ) + b ≤ B) :
    Cc supp + b ≤ B := by
  rw [← mul_one (Cc supp)]
  exact h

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

/-- The machine fails on `fail`. A formula is `fail` when its opcode is 8, or 10, which no formula
uses any more and which reads as `fail`, or larger than 10. The machine reads the opcodes up to 10
and stops at both 8 and 10, for which its table has no step; larger numbers are not read as opcodes
at all (`dstuck`). -/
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

end Nc.Uni
