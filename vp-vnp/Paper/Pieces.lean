/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Paper.Tree
import Nc.G.Start
import Nc.Dl.Facts
import Paper.HeavyProg
import Nc.Dl.Cost
import Nc.G.Exact

/-!
# The paper, Proposition prop:pieces
-/

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1000

namespace Paper

open Finset Nc Nc.G Nc.Dl Nc.Tow Nc.Vp Unc
open Nc.Tower (U x NN ee)
open NS1 (lg)

variable {A : Type} [CommRing A] {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S]
  [DecidableEq S] [Fintype Q] [DecidableEq Q]

section Identity

variable {h b J m Uu K N U1 T' c ub ct : ℕ} {T : Tower h b J}
  {R : Routes T m Uu} {ch : Fin (K + K) ↪ T.X 0} {FL : FlagLaws A T}
  {Pl : Place T ch (extra T (K + K))}

open Classical in
/-- The value of one network of Lemma lem:runnet, by the moves of the tower plan and a regrouping
of their nodes. -/
theorem prop_pieces_identity (hH : THypR FL) (hub : 1 ≤ ub) {cap : ℕ}
    (hcap : capN FL N Uu (K + K) N ≤ cap) (hlen : ∀ d, (FL.L d).Le ct ∧ (FL.L d).lam ≤ ct)
    (hct : 1 ≤ ct) (hU1 : U1 = cap * (ct + ct) + 1)
    (mu : Nc.Letter S Unit Γ → Matrix Q Q A) (cb : Option Γ → Fin c → Bool)
    (q : Fin (K + 1) → Q) (x : Fin K → List Γ)
    (ρ : Option S → Fin (K + K) → Nc.Cut.RowData (K + K)) (n : Dl.NN K N) {num : ℕ}
    (grp : ((sys R FL Pl).N → Fin U1) → Fin (K + K + extra T (K + K)) → Fin num) :
    posVal (hold0 (sys R FL Pl).np) (hold1 (sys R FL Pl).np) (none : UW ub)
        (seen0 (N := (sys R FL Pl).N) (U1 := U1) n) (seen0 n)
        (fun y => ∏ p : Fin (K + K), G.tabInit mu T' cb q x (fun s => ρ s p)
          (fun a d => (n a d).1) p (y (Fin.castAdd (extra T (K + K)) p))) =
      ∑ o : (sys R FL Pl).N → Fin U1, if ∀ z, (Tow.plan R FL Pl N N U1).good n o z then
        ∑ bb ∈ Common (none : UW ub) (cutUnits (hold0 (sys R FL Pl).np)
          (hold1 (sys R FL Pl).np) (grp o)
          ((Tow.plan R FL Pl N N U1).cur n o (Fintype.card (Mv R ch FL)))),
          ∏ g, G.grpVal mu T' cb (Tow.plan R FL Pl N N U1) q x ρ n o (grp o) g bb
      else 0 := by
  have e0 : (fun y : Fin (K + K + extra T (K + K)) → Uid (K + K) N (sys R FL Pl).N U1 → UW ub =>
      ∏ p : Fin (K + K), G.tabInit mu T' cb q x (fun s => ρ s p) (fun a d => (n a d).1) p
        (y (Fin.castAdd (extra T (K + K)) p))) =
      fun y => ∏ p, initAll mu T' cb (extra T (K + K)) q x ρ n p (y p) := by
    funext y
    conv_rhs => rw [Fin.prod_univ_add]
    simp [initAll]
  rw [e0, tree_value hH hub hcap hlen hct hU1 (initAll mu T' cb (extra T (K + K)) q x ρ n)
    (fun a _ _ h => Fin.addCases
      (fun p => by simp only [initAll, Fin.addCases_left]; exact tabInit_congr h)
      (fun _ => by simp only [initAll, Fin.addCases_right]) a)
    (fun a y h id hid hh => by
      revert h hh
      refine Fin.addCases (fun p h hh => ?_) (fun e _ hh => ?_) a
      · simp only [initAll, Fin.addCases_left] at h
        exact tabInit_ne_none h id hid hh
      · rcases id with ⟨p', q', k⟩ | ⟨ν, k⟩
        · rcases hh with hh | hh <;>
            exact absurd (congrArg Fin.val hh) (by simp [hold0, hold1, cparty]; omega)
        · simp [seen0] at hid) grp]
  refine Finset.sum_congr rfl fun o _ => if_congr Iff.rfl ?_ rfl
  refine Finset.sum_congr rfl fun bb _ => Finset.prod_congr rfl fun g _ => ?_
  unfold G.grpVal groupVal
  refine Finset.sum_congr rfl fun y _ => if_congr Iff.rfl ?_ rfl
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [tabFinal_eq]

end Identity

open Classical in
/-- The pieces of Proposition prop:pieces for the scale v, K blocks of T steps and the parameter k,
with the exponent C and the list kinds of roles that may occur in moves. Symbols are written in
the given code cb, with c bits for a symbol. An input word is cut into K consecutive parts of
ℓ ≤ T symbols; ρ gives, for every node and side of a tape, the first and the last node that take
the symbols of the node, n gives the numbers of units, o the outcomes, and grp says in which piece
a node is. At the beginning a node holds at most load units. -/
structure PieceCut (kinds : List (Σ L : G.Law A, L.Ro)) (mu : Nc.Letter S Unit Γ → Matrix Q Q A)
    {c : ℕ} (cb : Option Γ → Fin c → Bool) (v K T k C : ℕ) where
  /-- bits of a unit -/
  ub : ℕ
  ub_pos : 0 < ub
  /-- the bound for units between two nodes -/
  U0 : ℕ
  /-- the bound for units at a node at the beginning -/
  load : ℕ
  /-- units have at most T bits, and a node starts with few of them -/
  unit_le : ub ≤ T ∧ load * ub ≤ T * lg v ^ C
  /-- the number of further nodes -/
  A' : ℕ
  /-- the number of moves -/
  E : ℕ
  /-- a bound for outcomes -/
  U1 : ℕ
  U1_pos : 0 < U1
  /-- the number of pieces -/
  num : ℕ
  /-- the digits of the program -/
  D : ℕ
  /-- the steps of the program -/
  steps : ℕ
  /-- the moves -/
  sys : Sys A (K + K + A') E
  /-- the plan -/
  plan : G.Plan sys U0 U1
  /-- a bound for the units of one move -/
  cap : ℕ
  /-- the plan is causal and gives only current units between the ends of their slots -/
  ok : plan.Ok cap
  /-- the piece of a node -/
  grp : Dl.NN K U0 → (sys.N → Fin U1) → Fin (K + K + A') → Fin num
  /-- the program that computes units, moves, good outcomes and pieces from n and o -/
  tab : SlpTab plan grp D steps
  /-- it checks that no node has more than load units -/
  tab_valid : ∀ n, tab.valid n ↔ ∀ p, ∑ d, ((n p d).val + (n d p).val) ≤ load
  /-- its numbers have room for the units, the outcomes and the pieces -/
  digits : U0 < D ∧ U1 ≤ D ∧ num ≤ D ∧ 1 < D
  /-- every role at a move is from the fixed list, so its numbers of channels and slots are bounded -/
  kinds_mem : ∀ r : sys.R, ⟨sys.kind r.1, r.2⟩ ∈ kinds
  outcomes_le : Fintype.card sys.N ≤ v ^ C
  num_le : num ≤ k * lg v ^ C
  blocks_le : ∀ n o, (∀ p, ∑ d, ((n p d).val + (n d p).val) ≤ load) → (∀ x, plan.good n o x) → ∀ g,
    (univ.filter fun p : Fin (K + K) => grp n o (Fin.castAdd A' p) = g).card * k ≤ C * K
  cut_le : ∀ n o, (∀ p, ∑ d, ((n p d).val + (n d p).val) ≤ load) → (∀ x, plan.good n o x) → ∀ g,
    ((plan.cur n o E).filter (Nc.Plus.OneIn (hold0 sys.np) (hold1 sys.np) (grp n o) g)).card *
        ub * v ^ 300 ≤ K * T * lg v ^ C
  all_le : ∀ n o, (∀ p, ∑ d, ((n p d).val + (n d p).val) ≤ load) → (∀ x, plan.good n o x) → ∀ g,
    (evG grp n o g + pdG plan grp n o g) * ub * k ≤ K * T * lg v ^ C
  steps_le : D ≤ v ^ C ∧ steps ≤ v ^ C ∧ K + K + A' ≤ v ^ C ∧ E ≤ v ^ C ∧ U0 ≤ v ^ C ∧ U1 ≤ v ^ C
  value : ∀ (i e : Q) (u : Unit → List Γ) (ℓ : ℕ), ℓ ≤ T → (u ()).length ≤ K * ℓ →
    Nc.runVal mu i e (K * T) u = ∑ q : Fin (K + 1) → Q, if q 0 = i ∧ q (Fin.last K) = e then
      ∑ ρ : Option S → Fin (K + K) → Nc.Cut.RowData (K + K), if Nc.Cut.ValidRows ρ then
        ∑ n : Dl.NN K U0, if ∀ p, ∑ d, ((n p d).val + (n d p).val) ≤ load then
          ∑ o : sys.N → Fin U1, if ∀ x, plan.good n o x then
            ∑ bb ∈ Nc.Common (none : Nc.UW ub)
                (Nc.cutUnits (hold0 sys.np) (hold1 sys.np) (grp n o) (plan.cur n o E)),
              ∏ g, grpVal mu T cb plan q (Nc.Cut.parts ℓ (u ())) ρ n o (grp n o) g bb
          else 0
        else 0
      else 0
    else 0

section Build

variable {h b J m Uu K N U1 : ℕ} {T : Tower h b J}
  (R : Routes T m Uu) {ch : Fin (K + K) ↪ T.X 0} (FL : FlagLaws A T)
  (Pl : Place T ch (extra T (K + K)))

/-- The tree of the numbers of units and outcomes x. -/
noncomputable def treeAt (x : Dl.NN K N × ((sys R FL Pl).N → Fin U1)) :
    Staged (K + K + extra T (K + K)) where
  par := treePar R FL Pl x.1 x.2
  stage := fun p => ndStage (Pl.pt.symm p)
  depth := J + 1
  root := Pl.pt none
  stage_le := fun p => by
    rcases Pl.pt.symm p with _ | ⟨j, _⟩
    · exact le_rfl
    · exact Nat.le_of_lt j.2
  stage_root := fun p => by rw [ndStage_eq_top, Equiv.symm_apply_eq]
  stage_par := fun p hp => by
    rw [treePar, Equiv.symm_apply_apply]
    exact ndStage_par _ fun e => hp (by rw [← Equiv.apply_symm_apply Pl.pt p, e])

/-- The given nodes: blocks and parts. -/
def given (K A' : ℕ) (p : Fin (K + K + A')) : ℕ := if (p : ℕ) < K + K then 1 else 0

variable (ct Yh k : ℕ)

/-- The piece of a node. -/
noncomputable def pieceAt (n : Dl.NN K N) (o : (sys R FL Pl).N → Fin U1)
    (p : Fin (K + K + extra T (K + K))) : ℕ :=
  (treeAt R FL Pl (n, o)).piece (given K (extra T (K + K))) (treeUp R FL Pl n o) (K + K) Yh k p

/-- The number of pieces. -/
def pieceNum : ℕ := min (1 + ct + b * ((J + 1) * k)) (K + K + extra T (K + K))

include Pl in
theorem pieceNum_pos : 0 < pieceNum (T := T) (K := K) ct k := by
  have hpos : 0 < K + K + extra T (K + K) := by
    rw [card_party Pl]
    exact Fintype.card_pos_iff.2 ⟨none⟩
  exact lt_min (by omega) hpos

/-- The piece of a node, as a number below the number of pieces. -/
noncomputable def pieceFin (n : Dl.NN K N) (o : (sys R FL Pl).N → Fin U1)
    (p : Fin (K + K + extra T (K + K))) : Fin (pieceNum (T := T) (K := K) ct k) :=
  if h : pieceAt R FL Pl Yh k n o p < pieceNum (T := T) (K := K) ct k then ⟨_, h⟩
  else ⟨0, pieceNum_pos Pl ct k⟩

theorem sum_given (A' : ℕ) : ∑ p, given K A' p = K + K := by
  rw [Fin.sum_univ_add]
  simp [given]

theorem given_le (A' : ℕ) (p : Fin (K + K + A')) : given K A' p ≤ 1 := by
  unfold given
  split_ifs <;> omega

variable {R FL Pl ct Yh k} {n : Dl.NN K N} {o : (sys R FL Pl).N → Fin U1}
  (hYh0 : 0 < Yh) (hbot : Fintype.card (T.X J) ≤ ct)
  (htot : ∑ p, treeUp R FL Pl n o p ≤ Yh) (hk : 0 < k)
include hYh0 hbot htot hk

theorem pieceFin_val (p : Fin (K + K + extra T (K + K))) :
    (pieceFin R FL Pl ct Yh k n o p : ℕ) = pieceAt R FL Pl Yh k n o p := by
  have h : pieceAt R FL Pl Yh k n o p < pieceNum (T := T) (K := K) ct k := lt_min
    (prop_pieces_count hk (sum_given _).le htot
      (fun q hq => by
        change q ≠ Pl.pt none at hq
        have := card_treeChildren (R := R) (FL := FL) (Pl := Pl) n o q
        rwa [if_neg hq] at this)
      (by
        have := card_treeChildren (R := R) (FL := FL) (Pl := Pl) n o (Pl.pt none)
        rw [if_pos rfl] at this
        exact this.trans hbot) p)
    (Staged.piece_lt p)
  rw [pieceFin, dif_pos h]

theorem pieceFin_iff (p : Fin (K + K + extra T (K + K)))
    (g : Fin (pieceNum (T := T) (K := K) ct k)) :
    pieceFin R FL Pl ct Yh k n o p = g ↔ pieceAt R FL Pl Yh k n o p = g.val := by
  rw [Fin.ext_iff, pieceFin_val hYh0 hbot htot hk]

/-- "A subtree has at most 4M/k given nodes and a single node has fewer still." -/
theorem piece_given (hk' : k ≤ 4 * (K + K)) (g : Fin (pieceNum (T := T) (K := K) ct k)) :
    k * ∑ p ∈ univ.filter (fun p => pieceFin R FL Pl ct Yh k n o p = g),
        given K (extra T (K + K)) p ≤ 4 * (K + K) := by
  classical
  rw [Finset.mul_sum, Finset.filter_congr fun p _ => pieceFin_iff hYh0 hbot htot hk p g]
  refine Staged.piece_sum_le _ _ (fun p => ?_) (fun x hx => ?_) _
  · exact (Nat.mul_le_mul_left _ (given_le _ p)).trans (by rwa [Nat.mul_one])
  · refine le_trans (le_of_eq ?_) (Staged.light_le (by omega) hYh0 hx).1
    unfold Staged.below
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by split_ifs <;> simp

theorem piece_blocks (hk' : k ≤ 4 * (K + K)) (g : Fin (pieceNum (T := T) (K := K) ct k)) :
    (univ.filter fun p : Fin (K + K) =>
      pieceFin R FL Pl ct Yh k n o (Fin.castAdd (extra T (K + K)) p) = g).card * k ≤
      4 * (K + K) := by
  refine le_trans ?_ (piece_given hYh0 hbot htot hk hk' g)
  rw [Nat.mul_comm]
  refine Nat.mul_le_mul_left _ ?_
  rw [Finset.sum_filter, Fin.sum_univ_add, card_filter]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) (Nat.le_add_right _ _)
  simp [given]

open Classical in
/-- The cut units of a piece are dead or among the units that one node ever holds. -/
theorem piece_cut {cCop Dbd w : ℕ}
    (hn : ∀ p, ∑ d, ((n p d).val + (n d p).val) ≤ N)
    (hg : ∀ z, (Tow.plan R FL Pl N N U1).good n o z)
    (hSm : ∀ d, Fintype.card (FL.L d).Sl ≤ ct)
    (hCop : (4 + (2 * Fintype.card T.Nr * FL.G₁ + 1 + ct) * Fintype.card FL.Di) * 8 ≤ cCop)
    (hnode : ∀ p, (treeUp R FL Pl n o p +
      ∑ q ∈ univ.filter (fun q => q ≠ Pl.pt none ∧ treePar R FL Pl n o q = p),
        treeUp R FL Pl n o q) * w ≤ Yh)
    (hdead : (deadU (R := R) (FL := FL) (Pl := Pl) N o).card ≤ Dbd)
    (g : Fin (pieceNum (T := T) (K := K) ct k)) :
    (((Tow.plan R FL Pl N N U1).cur n o (Fintype.card (Mv R ch FL))).filter
      (Nc.Plus.OneIn (hold0 (sys R FL Pl).np) (hold1 (sys R FL Pl).np)
        (pieceFin R FL Pl ct Yh k n o) g)).card * w ≤
      cCop * Yh + ((1 + 8 * m) * N + 3 * Dbd) * w := by
  obtain ⟨x, hx⟩ := Staged.piece_boundary (T := treeAt R FL Pl (n, o))
    (giv := given K (extra T (K + K))) (u := treeUp R FL Pl n o) (Y := Yh) g.val
  have hcp := thm_tree_copies (R := R) (FL := FL) (Pl := Pl) hn hg hSm x
  have hc := (Nat.le_add_right _ _).trans hcp
  have hu := hnode x
  have hd := (card_filter_le (deadU N o)
    (Holds (hold0 (sys R FL Pl).np) (hold1 (sys R FL Pl).np) x)).trans hdead
  have hi : (if (x : ℕ) < K + K then (1 + 8 * m) * N else 0) ≤ (1 + 8 * m) * N := by
    split_ifs <;> omega
  generalize treeUp R FL Pl n o x +
    ∑ q ∈ univ.filter (fun q => q ≠ Pl.pt none ∧ treePar R FL Pl n o q = x),
      treeUp R FL Pl n o q = U at hc hu
  refine le_trans (Nat.mul_le_mul_right w ((card_le_card
    (t := (Plan.seenAt n o (Fintype.card (Mv R ch FL))).filter
      (Holds (hold0 (sys R FL Pl).np) (hold1 (sys R FL Pl).np) x) ∪ deadU N o) ?_).trans
    (card_union_le _ _))) ?_
  · intro id hid
    obtain ⟨hcur, hone⟩ := mem_filter.1 hid
    by_cases hdo : id ∈ deadU N o
    · exact mem_union_right _ hdo
    refine mem_union_left _ (mem_filter.2 ⟨?_, ?_⟩)
    · unfold Plan.cur at hcur
      exact (mem_sdiff.1 hcur).1
    have hl : hold0 (sys R FL Pl).np id ≠ hold1 (sys R FL Pl).np id := fun e => by
      rcases hone with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hb (e ▸ ha)
      · exact ha (e.symm ▸ hb)
    obtain ⟨s, hs⟩ := cur_tree (valid_of n hn) hg hcur hdo hl
    have hq : Pl.pt (some s) ≠ Pl.pt none := fun e => Option.some_ne_none s (Pl.pt.injective e)
    have hne : ¬ (pieceAt R FL Pl Yh k n o (Pl.pt (some s)) = g.val ↔
        pieceAt R FL Pl Yh k n o (treePar R FL Pl n o (Pl.pt (some s))) = g.val) := by
      rw [← pieceFin_iff hYh0 hbot htot hk, ← pieceFin_iff hYh0 hbot htot hk]
      unfold Nc.Plus.OneIn at hone
      rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hone
        rcases hone with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> intro hiff
        · exact hb (hiff.1 ha)
        · exact ha (hiff.2 hb)
      · rw [h1, h2] at hone
        rcases hone with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> intro hiff
        · exact hb (hiff.2 ha)
        · exact ha (hiff.1 hb)
    have hxm : x ∈ s(hold0 (sys R FL Pl).np id, hold1 (sys R FL Pl).np id) := by
      rw [hs, Sym2.mem_iff]
      exact (hx (Pl.pt (some s)) hq hne).imp Eq.symm Eq.symm
    exact Sym2.mem_iff.1 hxm
  · have hcu : (4 + (2 * Fintype.card T.Nr * FL.G₁ + 1 + ct) * Fintype.card FL.Di) * 8 * U ≤
        cCop * U := Nat.mul_le_mul_right U hCop
    calc _ ≤ (cCop * U + ((1 + 8 * m) * N + 3 * Dbd)) * w :=
          Nat.mul_le_mul_right w (by omega)
      _ = cCop * (U * w) + ((1 + 8 * m) * N + 3 * Dbd) * w := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left cCop hu) _

open Classical in
/-- Units used up and zeros in slots change the bits in all by a constant factor only. -/
theorem piece_all {cCop Dbd w : ℕ}
    (hn : ∀ p, ∑ d, ((n p d).val + (n d p).val) ≤ N)
    (hg : ∀ z, (Tow.plan R FL Pl N N U1).good n o z)
    (hSm : ∀ d, Fintype.card (FL.L d).Sl ≤ ct)
    (hCop : (4 + (2 * Fintype.card T.Nr * FL.G₁ + 1 + ct) * Fintype.card FL.Di) * 8 ≤ cCop)
    (hnode : ∀ p, (treeUp R FL Pl n o p +
      ∑ q ∈ univ.filter (fun q => q ≠ Pl.pt none ∧ treePar R FL Pl n o q = p),
        treeUp R FL Pl n o q) * w ≤ Yh)
    (hdead : (deadU (R := R) (FL := FL) (Pl := Pl) N o).card ≤ Dbd)
    (hkw : k ≤ w) (hk' : k ≤ 4 * (K + K)) (g : Fin (pieceNum (T := T) (K := K) ct k)) :
    (evG (fun n o => pieceFin R FL Pl ct Yh k n o) n o g +
      pdG (Tow.plan R FL Pl N N U1) (fun n o => pieceFin R FL Pl ct Yh k n o) n o g) * k ≤
      cCop * (4 * Yh) + 4 * (K + K) * ((1 + 8 * m) * N) + 4 * Dbd * k := by
  set S := univ.filter fun p => pieceFin R FL Pl ct Yh k n o p = g with hS
  have h1 : evG (fun n o => pieceFin R FL Pl ct Yh k n o) n o g +
      pdG (Tow.plan R FL Pl N N U1) (fun n o => pieceFin R FL Pl ct Yh k n o) n o g =
      ∑ p ∈ S, (((Plan.seenAt n o (Fintype.card (Mv R ch FL))).filter
          (Holds (hold0 (sys R FL Pl).np) (hold1 (sys R FL Pl).np) p)).card +
        ∑ r ∈ univ.filter (fun r : (sys R FL Pl).R => (sys R FL Pl).rp r = p),
          (1 + Fintype.card (((sys R FL Pl).kind r.1).SlAt r.2)) *
            (Tow.plan R FL Pl N N U1).num n o r.1) := by
    rw [Finset.sum_add_distrib]
    congr 1
    unfold pdG
    rw [← Finset.sum_fiberwise_of_maps_to (g := (sys R FL Pl).rp) (t := S)
      (fun r hr => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hr).2⟩)]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr ?_ fun _ _ => rfl
    -- the filters agree: `filter_filter`, and the condition of `hp`
    grind
  rw [h1]
  refine (Nat.mul_le_mul_right _ (Finset.sum_le_sum fun p _ =>
    (thm_tree_copies (R := R) (FL := FL) (Pl := Pl) hn hg hSm p).trans
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hCop) _) _))).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_mul, add_mul]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · rw [← Finset.mul_sum, Nat.mul_assoc, Finset.sum_mul]
    refine Nat.mul_le_mul_left _ ?_
    rw [hS, Finset.filter_congr fun p _ => pieceFin_iff hYh0 hbot htot hk p g]
    refine Staged.piece_sum_le _ _ (fun p => ?_) (fun y hy => ?_) _
    · exact (Nat.mul_le_mul_left _ hkw).trans
        ((hnode p).trans (Nat.le_mul_of_pos_left _ (by norm_num)))
    · have h2 := (Staged.light_le (by omega) hYh0 hy).2
      have h3 := Staged.below_kids (T := treeAt R FL Pl (n, o)) (treeUp R FL Pl n o) y
      have e : (treeAt R FL Pl (n, o)).below (fun p =>
          (treeUp R FL Pl n o p + (treeAt R FL Pl (n, o)).kids (treeUp R FL Pl n o) p) * k) y =
          ((treeAt R FL Pl (n, o)).below (treeUp R FL Pl n o) y +
            (treeAt R FL Pl (n, o)).below
              ((treeAt R FL Pl (n, o)).kids (treeUp R FL Pl n o)) y) * k := by
        unfold Staged.below
        rw [← Finset.sum_add_distrib, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
      refine le_of_eq_of_le e ?_
      calc _ ≤ ((treeAt R FL Pl (n, o)).below (treeUp R FL Pl n o) y +
              (treeAt R FL Pl (n, o)).below (treeUp R FL Pl n o) y) * k :=
            Nat.mul_le_mul_right _ (Nat.add_le_add_left h3 _)
        _ = 2 * (k * (treeAt R FL Pl (n, o)).below (treeUp R FL Pl n o) y) := by ring
        _ ≤ _ := by omega
  · calc (∑ p ∈ S, if (p : ℕ) < K + K then (1 + 8 * m) * N else 0) * k =
        (k * ∑ p ∈ S, given K (extra T (K + K)) p) * ((1 + 8 * m) * N) := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          unfold given
          split_ifs <;> ring
      _ ≤ _ := Nat.mul_le_mul_right _ (piece_given hYh0 hbot htot hk hk' g)
  · refine Nat.mul_le_mul_right _ ?_
    calc ∑ p ∈ S, 2 * ((deadU N o).filter
            (Holds (hold0 (sys R FL Pl).np) (hold1 (sys R FL Pl).np) p)).card ≤
        2 * ∑ p, ((deadU N o).filter
            (Holds (hold0 (sys R FL Pl).np) (hold1 (sys R FL Pl).np) p)).card := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum_of_subset (subset_univ _)
      _ ≤ 2 * (2 * (deadU N o).card) := by
          refine Nat.mul_le_mul_left _ ?_
          simp only [card_filter]
          rw [Finset.sum_comm, Nat.mul_comm 2, ← smul_eq_mul (a := (deadU N o).card),
            ← Finset.sum_const]
          refine Finset.sum_le_sum fun u _ => ?_
          rw [← card_filter]
          refine (card_le_card (t := {hold0 (sys R FL Pl).np u, hold1 (sys R FL Pl).np u})
            fun p hp => ?_).trans card_le_two
          rw [mem_insert, mem_singleton]
          exact (mem_filter.1 hp).2
      _ ≤ 2 * (2 * Dbd) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdead)
      _ = _ := by ring

end Build

theorem ind_ite {X : Type} {P : X → Prop} {x : X} {i : Decidable (P x)} :
    ind P x = @ite ℕ (P x) i 1 0 := by
  by_cases hp : P x
  · rw [ind_true hp, if_pos hp]
  · rw [ind_false hp, if_neg hp]

theorem ind_eq_one {X : Type} {P : X → Prop} {x : X} : ind P x = 1 ↔ P x := by
  by_cases hp : P x
  · simp [ind_true hp, hp]
  · simp [ind_false hp, hp]

section Prog

variable {h b J m Uu K N U1 : ℕ} {T : Tower h b J}
  (R : Routes T m Uu) {ch : Fin (K + K) ↪ T.X 0} (FL : FlagLaws A T)
  (Pl : Place T ch (extra T (K + K)))

open Classical in
/-- The straight-line program computing the tower plan, the pieces, and the validity check,
directly on alphabet `Y ^ 4`. -/
theorem prop_pieces_program (ct Yh k : ℕ) {Y : ℕ} (hY : 16 ≤ Y)
    (hBd : Bnd R ch FL N U1 Y) (hB2 : Bnd2 R FL Pl N U1 Y)
    (hNY : N < Y) (hU1Y : U1 ≤ Y) (hJY : J + 1 ≤ Y)
    (hup : ∀ (n : Dl.NN K N) (o : (sys R FL Pl).N → Fin U1) p, treeUp R FL Pl n o p ≤ Y) :
    N < Y ^ 4 ∧ U1 ≤ Y ^ 4 ∧ pieceNum (T := T) (K := K) ct k ≤ Y ^ 4 ∧
    ∃ tab : SlpTab (Tow.plan R FL Pl N N U1) (fun n o => pieceFin R FL Pl ct Yh k n o)
        (Y ^ 4) (Y ^ 17),
      ∀ n, tab.valid n ↔ ∀ p, ∑ d, ((n p d).val + (n d p).val) ≤ N := by
  have hA : Alph (Y ^ 4) Y := ⟨by omega, le_rfl⟩
  have hY4 : Y < Y ^ 4 := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ < Y ^ 4 := Nat.pow_lt_pow_right (by omega) (by norm_num)
  have hP : K + K + extra T (K + K) ≤ Y := by rw [card_party Pl]; exact hBd.nd
  have hKY : K + K ≤ Y := (Nat.le_add_right _ _).trans hP
  have hnum : pieceNum (T := T) (K := K) ct k ≤ Y := (min_le_right _ _).trans hP
  refine ⟨by omega, by omega, by omega, ?_⟩
  let inp : (Fin (K + K) × Fin (K + K)) ⊕ (sys R FL Pl).N →
      Dl.NN K N × ((sys R FL Pl).N → Fin U1) → Fin (Y ^ 4) := fun i x => match i with
    | .inl q => ⟨(x.1 q.1 q.2).1, by have := (x.1 q.1 q.2).2; omega⟩
    | .inr ν => ⟨(x.2 ν).1, by have := (x.2 ν).2; omega⟩
  obtain ⟨H', s1, f1, g1, e1, hn1⟩ := tree_slp (R := R) (FL := FL) (Pl := Pl) hA hBd hB2
    (SlpN.inputs hA.zero_lt inp) (nI := fun x => x.1) (oI := fun x => x.2)
    (fun a d => ⟨.inl (a, d), rfl⟩) (fun ν => ⟨.inr ν, rfl⟩) N
  have s2 := (s1.snoc (fun _ => ⟨0, hA.zero_lt⟩) (Or.inr (Or.inl ⟨_, rfl⟩))).snoc
    (fun _ => ⟨1, hA.one_lt⟩) (Or.inr (Or.inl ⟨_, rfl⟩))
  set H0 := insert (fun _ => 1) (insert (fun _ => 0) H')
  generalize hp0 :
    Fintype.card ((Fin (K + K) × Fin (K + K)) ⊕ (sys R FL Pl).N) + Y ^ 16 + 1 + 1 = p0
  have hS0 : SY inp Y p0 0 H0 := by
    unfold SY
    rw [Nat.zero_mul, Nat.add_zero, ← hp0]
    exact s2
  have hpar0 : ∀ p q, (ind fun x => treePar R FL Pl x.1 x.2 p = q) ∈ H0 := fun p q => by
    have key := par_computed (R := R) (FL := FL) (Pl := Pl) (U0' := N) (H := H')
      (n' := fun x => x.1) (o' := fun x => x.2) g1 p q
    -- the three cases of `key`, reordered
    grind
  have hup0 : ∀ p, (fun x => treeUp R FL Pl x.1 x.2 p) ∈ H0 := fun p => by
    unfold treeUp
    rcases nd_cases (Pl.pt.symm p) with e | ⟨j, hj, d, e⟩
    · simp only [e, onN]
      exact Or.inr (Or.inl rfl)
    · simp only [e, onN_nd]
      exact Or.inr (Or.inr (e1 j hj d))
  obtain ⟨H1, st1, u1, pf1⟩ := Staged.piece_prog (T := treeAt R FL Pl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hA hP (giv := given K (extra T (K + K)))
    (u := fun x => treeUp R FL Pl x.1 x.2) (Yh := Yh) hS0 hpar0 hup0 (given_le _)
    (fun x q => hup x.1 x.2 q)
  obtain ⟨H2, st2, u2, pf2⟩ := st1.add hA
    (fun p x => (pieceFin R FL Pl ct Yh k x.1 x.2 p : ℕ)) (a := 1) (e := 1)
    (by rw [Fintype.card_fin, pow_one]; exact hP) (fun p => by
      have e : ∀ x : Dl.NN K N × ((sys R FL Pl).N → Fin U1),
          (pieceFin R FL Pl ct Yh k x.1 x.2 p : ℕ) =
          (fun a => if a < pieceNum (T := T) (K := K) ct k then a else 0)
            (pieceAt R FL Pl Yh k x.1 x.2 p) := fun x => by
        unfold pieceFin
        split_ifs with h <;> simp [h]
      refine CY.congr ?_ fun x => (e x).symm
      exact CY.op1 hA (fun a => if a < pieceNum (T := T) (K := K) ct k then a else 0)
        (CY.base (pf1 p)) fun x => lt_of_eq_of_lt (e x).symm
          (hA.lt_of_le ((pieceFin R FL Pl ct Yh k x.1 x.2 p).2.le.trans hnum))) (by omega)
  obtain ⟨H3, st3, u3, pf3⟩ := st2.add hA
    (fun id => ind fun x : Dl.NN K N × ((sys R FL Pl).N → Fin U1) =>
      id ∈ (Tow.plan R FL Pl N N U1).cur x.1 x.2 (Fintype.card (Mv R ch FL)) ∧
        pieceFin R FL Pl ct Yh k x.1 x.2 (hold0 (sys R FL Pl).np id) ≠
          pieceFin R FL Pl ct Yh k x.1 x.2 (hold1 (sys R FL Pl).np id)) (a := 2) (e := 1)
    (by rw [pow_one]; exact hB2.un) (fun id => by
      refine (PY.congr (PY.and hA (PY.base (u2 (u1 (Or.inr (Or.inr (f1.cur id))))))
        (PY.rel hA (fun a d => a ≠ d) (CY.base (pf2 (hold0 (sys R FL Pl).np id)))
          (CY.base (pf2 (hold1 (sys R FL Pl).np id))))) fun x => ?_).toCY
      exact and_congr_right fun _ => not_congr Fin.val_inj) (by omega)
  obtain ⟨H4, st4, u4, pf4⟩ := st3.add hA
    (fun p : Fin (K + K) => ind fun x : Dl.NN K N × ((sys R FL Pl).N → Fin U1) =>
      ∑ d, ((x.1 p d).val + (x.1 d p).val) ≤ N) (a := 4) (e := 1)
    (by rw [Fintype.card_fin, pow_one]; exact hKY) (fun p => by
      have hb : ∀ (x : Dl.NN K N × ((sys R FL Pl).N → Fin U1)) d,
          (x.1 p d).val + (x.1 d p).val ≤ 2 * Y := fun x d => by
        have := (x.1 p d).2
        have := (x.1 d p).2
        omega
      have h1 : CY (Y ^ 4) H3 Y 3 fun x : Dl.NN K N × ((sys R FL Pl).N → Fin U1) =>
          ∑ d ∈ univ, ((x.1 p d).val + (x.1 d p).val) := by
        refine CY.sum hA univ (by simpa using hKY) (fun d _ => CY.op hA (fun a b => a + b)
          (CY.base (u3 (u2 (u1 (Or.inr (Or.inr (hn1 p d)))))))
          (CY.base (u3 (u2 (u1 (Or.inr (Or.inr (hn1 d p)))))))
          fun x => hA.lt_of_le3 ((hb x d).trans ?_)) fun x => hA.lt_of_le3 ?_
        · exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
        · calc ∑ d ∈ univ, ((x.1 p d).val + (x.1 d p).val) ≤ ∑ _d : Fin (K + K), 2 * Y :=
                Finset.sum_le_sum fun d _ => hb x d
            _ = (K + K) * (2 * Y) := by simp
            _ ≤ Y * (2 * Y) := Nat.mul_le_mul_right _ hKY
            _ = 2 * Y ^ 2 := by ring
            _ ≤ 2 * Y ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hA.pos (by norm_num))
      exact (PY.rel1 hA (fun a => a ≤ N) h1).toCY) (by omega)
  obtain ⟨H5, st5, u5, pf5⟩ := st4.add hA
    (fun _ : Unit => ind fun x : Dl.NN K N × ((sys R FL Pl).N → Fin U1) =>
      ∀ p, ∑ d, ((x.1 p d).val + (x.1 d p).val) ≤ N) (a := 2) (e := 1)
    (by rw [Fintype.card_unit, pow_one]; omega)
    (fun _ => (PY.forall_univ hA (by simpa using hKY) fun p => PY.base (pf4 p)).toCY) (by omega)
  have hsteps : p0 + (0 + 2 * (J + 1) + 9 + 1 + 1 + 1 + 1) * Y ^ 12 ≤ Y ^ 17 := by
    have hcard : Fintype.card ((Fin (K + K) × Fin (K + K)) ⊕ (sys R FL Pl).N) ≤ Y ^ 2 + Y := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have hnm : Fintype.card (sys R FL Pl).N = Fintype.card (NM R ch FL) := Fintype.card_congr eN
      have h1 : (K + K) * (K + K) ≤ Y ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hKY hKY
      have h2 := hBd.nm
      omega
    have h2 : 0 + 2 * (J + 1) + 9 + 1 + 1 + 1 + 1 ≤ 3 * Y := by omega
    have h3 : Y ^ 2 + Y + 2 ≤ Y ^ 16 := by
      have ha : Y ^ 2 ≤ Y ^ 15 := Nat.pow_le_pow_right hA.pos (by norm_num)
      have hb : Y ≤ Y ^ 15 := Nat.le_self_pow (by norm_num) Y
      have hd : 3 * Y ^ 15 ≤ Y * Y ^ 15 := Nat.mul_le_mul_right _ (by omega)
      calc Y ^ 2 + Y + 2 ≤ Y ^ 15 + Y ^ 15 + Y ^ 15 := by omega
        _ = 3 * Y ^ 15 := by ring
        _ ≤ Y * Y ^ 15 := hd
        _ = Y ^ 16 := (pow_succ' Y 15).symm
    have h4 : 3 * Y * Y ^ 12 ≤ Y ^ 16 := by
      calc 3 * Y * Y ^ 12 = 3 * Y ^ 13 := by ring
        _ ≤ Y * Y ^ 13 := Nat.mul_le_mul_right _ (by omega)
        _ = Y ^ 14 := (pow_succ' Y 13).symm
        _ ≤ Y ^ 16 := Nat.pow_le_pow_right hA.pos (by norm_num)
    calc p0 + (0 + 2 * (J + 1) + 9 + 1 + 1 + 1 + 1) * Y ^ 12
        ≤ (Y ^ 2 + Y + Y ^ 16 + 1 + 1) + 3 * Y * Y ^ 12 := by rw [← hp0]; gcongr
      _ ≤ Y ^ 16 + Y ^ 16 + Y ^ 16 := by omega
      _ = 3 * Y ^ 16 := by ring
      _ ≤ Y * Y ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ = Y ^ 17 := (pow_succ' Y 16).symm
  obtain ⟨fn, hst, hfn⟩ := SlpN.le hA.zero_lt hsteps st5
  have ex : ∀ f, f ∈ H5 → ∃ q : Fin (Y ^ 17), ∀ x, (fn q x : ℕ) = f x := by
    intro f hf
    obtain ⟨q, hq, hx⟩ := hfn f hf
    exact ⟨⟨q, hq⟩, hx⟩
  choose ix hix using ex
  have l0 : ∀ f, f ∈ H' → f ∈ H5 := fun f hf => u5 (u4 (u3 (u2 (u1 (Or.inr (Or.inr hf))))))
  refine ⟨{
    fn := fn
    inp := inp
    inpN := fun _ _ _ => rfl
    inpO := fun _ _ => rfl
    step := hst
    kcur := fun id => ix _ (l0 _ (f1.cur id))
    hcur := fun id x => by
      rw [hix]
      exact ind_ite (P := fun x : Dl.NN K N × _ =>
        id ∈ (Tow.plan R FL Pl N N U1).cur x.1 x.2 (Fintype.card (Mv R ch FL)))
    kcut := fun id => ix _ (u5 (u4 (pf3 id)))
    hcut := fun id x => (hix _ _ x).trans ind_ite
    kcons := fun z id => ix _ (l0 _ (f1.cons (eZ z) id))
    hcons := fun z id x => by
      rw [hix]
      exact ind_ite (P := fun x : Dl.NN K N × _ => id ∈ (Tow.plan R FL Pl N N U1).cons x.1 x.2 z)
    knum := fun y => ix _ (l0 _ (f1.num (eE R FL y)))
    hnum := fun y x => by rw [hix]; rfl
    kcond := fun y => match y with
      | none => ix _ (pf5 ())
      | some y => ix _ (l0 _ (f1.good (eE R FL y)))
    valid := fun n => ∀ p, ∑ d, ((n p d).val + (n d p).val) ≤ N
    hgood := fun y x => by
      rw [hix]
      exact ind_eq_one (P := fun x : Dl.NN K N × _ => (Tow.plan R FL Pl N N U1).good x.1 x.2 y)
    hvalid := fun x => by
      rw [hix]
      exact ind_eq_one (P := fun x : Dl.NN K N × ((sys R FL Pl).N → Fin U1) =>
        ∀ p, ∑ d, ((x.1 p d).val + (x.1 d p).val) ≤ N)
    kgrp := fun p => ix _ (u5 (u4 (u3 (pf2 p))))
    hgrp := fun p x => by rw [hix] }, fun _ => Iff.rfl⟩

end Prog

/-- The numbers of Proposition prop:pieces: units of `⌊T/v^a'⌋` bits and `load`, a bound for the
units at a node. -/
theorem pieces_numbers {c σ v e M a' T : ℕ} (hc : 1 ≤ c) (hσ : 1 ≤ σ)
    (hv : 8 * c + 2 * σ + 16 ≤ v) (hM1 : 1 ≤ M) (hM : M ≤ v ^ (e + 1))
    (ha : 2 * (e + 1) ≤ a') (hT : v ^ (a' + e + 3) ≤ T) {ub load : ℕ}
    (hub : ub = T / v ^ a') (hload : load = 2 * ((T + M * σ) * c / ub + M)) :
    0 < ub ∧ ub ≤ T ∧ load * ub ≤ (4 * c + 4) * T ∧ M ^ 2 * ub ≤ T ∧
      load ≤ v ^ (a' + 1) ∧ (T + σ) * c / ub + 1 ≤ load := by
  have pw : ∀ x y, x ≤ y → v ^ x ≤ v ^ y := fun x y h => Nat.pow_le_pow_right (by omega) h
  have hp : 0 < v ^ a' := Nat.pow_pos (by omega)
  have hub0 : 0 < ub := hub ▸ Nat.div_pos ((pw a' _ (by omega)).trans hT) hp
  have hubT : ub * v ^ a' ≤ T := hub ▸ Nat.div_mul_le_self _ _
  have hTub : T < (ub + 1) * v ^ a' := by
    rw [hub, add_mul, one_mul]
    exact Nat.lt_div_mul_add hp
  have hMσ : M * σ ≤ T := by
    calc M * σ ≤ v ^ (e + 1) * v := Nat.mul_le_mul hM (by omega)
      _ ≤ T := by rw [← pow_succ]; exact (pw _ _ (by omega)).trans hT
  have hmul : ∀ d, d ≤ a' → v ^ d * ub ≤ T := fun d hd => by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (pw d a' hd)).trans hubT
  have hM2 : M ^ 2 * ub ≤ T := by
    refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM 2)) ?_
    rw [← pow_mul]
    exact hmul _ (by omega)
  have hMub : M * ub ≤ T :=
    (Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) M)).trans hM2
  have h2T : (T + M * σ) * c ≤ 2 * T * c := Nat.mul_le_mul_right _ (by omega)
  refine ⟨hub0, (Nat.le_mul_of_pos_right _ hp).trans hubT, ?_, hM2, ?_, ?_⟩
  · have h1 := Nat.div_mul_le_self ((T + M * σ) * c) ub
    have e1 : load * ub = 2 * ((T + M * σ) * c / ub * ub) + 2 * (M * ub) := by rw [hload]; ring
    have e2 : (4 * c + 4) * T = 2 * (2 * T * c) + 4 * T := by ring
    omega
  · have h1 : (T + M * σ) * c / ub ≤ 4 * c * v ^ a' := by
      refine Nat.div_le_of_le_mul (h2T.trans ?_)
      calc 2 * T * c ≤ 2 * ((ub + ub) * v ^ a') * c := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hTub.le.trans ?_))
            gcongr
            omega
        _ = ub * (4 * c * v ^ a') := by ring
    have h2 : M ≤ v ^ a' := hM.trans (pw _ _ (by omega))
    rw [hload, pow_succ']
    grw [h1, h2]
    linarith only [Nat.mul_le_mul_right (v ^ a') (show 8 * c + 2 ≤ v by omega)]
  · have h1 : (T + σ) * c / ub ≤ (T + M * σ) * c / ub :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _
        (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hM1) _))
    omega

section Sizes

variable {h b J m Uu K N U1 : ℕ} {T : Tower h b J}
  {R : Routes T m Uu} {ch : Fin (K + K) ↪ T.X 0} {FL : FlagLaws A T}
  {Pl : Place T ch (extra T (K + K))}

/-- The sizes of the tower in powers of `v`. Take a tower with the constant `ct` over
`K + K ≤ v ^ (e + 1)` given nodes, with at most `ct * (K + K)` chambers at stage 0 and routes of
length `m ≤ ct * (J + 1) ^ 7`, at most `N ≤ v ^ (a' + 1)` units at a node at the beginning, and
outcomes below `U1`, the bound for the units of one move times `ct + ct`, plus one. If
`ct + 25 ≤ v` and `7 * e + 13 ≤ a'`, then the dead units of any outcomes are at most
`v ^ (42 * e + 91)`, `U1 ≤ v ^ (8 * (a' + 2))`, and `Y = v ^ (9 * (8 * (a' + 2)) + 2)` bounds
all that the program of the tower plan asks for (`Bnd` and `Bnd2`: nodes, moves, targets,
channels, slots, names of units, loads) and the quantity `(ct + 4) * (h * kbar …) + 1` that
bounds the loads of a tree. -/
theorem tower_sizes {laws : List (Law A)} {ct q v e a' : ℕ} (hct : TCst FL laws ct q)
    (hX1 : K + K ≤ Fintype.card (T.X 0)) (hX2 : Fintype.card (T.X 0) ≤ ct * (K + K))
    (hm1 : 1 ≤ m) (hm2 : m ≤ ct * (J + 1) ^ 7) (hUu : Uu ≤ 2 * Fintype.card (T.X 0) * m)
    (hv : ct + 25 ≤ v) (hK : K + K ≤ v ^ (e + 1)) (ha : 7 * e + 13 ≤ a')
    (hN : N ≤ v ^ (a' + 1))
    (hU1 : U1 = capB ct m (Fintype.card (T.X 0)) N N * (ct + ct) + 1) :
    (∀ o, (deadU (R := R) (FL := FL) (Pl := Pl) (U1 := U1) N o).card ≤ v ^ (42 * e + 91)) ∧
      U1 ≤ v ^ (8 * (a' + 2)) ∧ Bnd R ch FL N U1 (v ^ (9 * (8 * (a' + 2)) + 2)) ∧
      Bnd2 R FL Pl N U1 (v ^ (9 * (8 * (a' + 2)) + 2)) ∧
      (ct + 4) * (h * kbar FL Uu (K + K) N) + 1 ≤ v ^ (9 * (8 * (a' + 2)) + 2) := by
  classical
  have hv1 : 1 ≤ v := by omega
  have vp : ∀ {x y}, x ≤ y → v ^ x ≤ v ^ y := fun h => Nat.pow_le_pow_right hv1 h
  have hJX := two_pow_le (T := T) (le_trans (by norm_num) hct.three) hct.bot_pos
  have hJ1 : J + 1 ≤ Fintype.card (T.X 0) :=
    Nat.succ_le_of_lt ((Nat.lt_two_pow_self (n := J)).trans_le hJX)
  have hX0v : Fintype.card (T.X 0) ≤ v ^ (e + 2) := by
    calc Fintype.card (T.X 0) ≤ ct * (K + K) := hX2
      _ ≤ v * v ^ (e + 1) := Nat.mul_le_mul (by omega) hK
      _ = v ^ (e + 2) := by rw [← pow_succ']
  have hmv : m ≤ v ^ (7 * e + 15) := by
    calc m ≤ ct * (J + 1) ^ 7 := hm2
      _ ≤ v * (v ^ (e + 2)) ^ 7 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (hJ1.trans hX0v) 7)
      _ = v ^ (7 * e + 15) := by rw [← pow_mul, ← pow_succ']; congr 1; omega
  have hdead_le : ∀ o, (deadU (R := R) (FL := FL) (Pl := Pl) (U1 := U1) N o).card ≤
      v ^ (42 * e + 91) := by
    intro o
    have hW1 : 1 ≤ v ^ (7 * e + 15) := Nat.pow_pos hv1
    have hctW : ct ≤ v ^ (7 * e + 15) := (by omega : ct ≤ v).trans (Nat.le_self_pow (by omega) v)
    obtain ⟨n1', -⟩ := cards_le (R := R) (ch := ch) (FL := FL) (Pl := Pl) (U0 := 0) (U1 := 0)
      hW1 (hct.h_le.trans hctW) hmv ((Nat.le_succ J).trans ((hJ1.trans hX0v).trans (vp (by omega))))
      (hK.trans (vp (by omega))) (hX0v.trans (vp (by omega)))
      (hct.di_le.trans hctW) (hct.b_le.trans hctW) (fun d => (hct.sl_le d).trans hctW)
      (Nat.zero_le _) (Nat.zero_le _)
    refine (card_image_le.trans (le_of_eq card_univ)).trans (n1'.trans ?_)
    calc 17 * (v ^ (7 * e + 15)) ^ 6 ≤ v * (v ^ (7 * e + 15)) ^ 6 :=
          Nat.mul_le_mul_right _ (by omega)
      _ = v ^ (42 * e + 91) := by rw [← pow_mul, ← pow_succ']; congr 1; omega
  -- everything is at most `V0`; `kapB` and `U1` are powers of it
  set V0 := v ^ (a' + 2) with hV0
  have hV0_1 : 1 ≤ V0 := Nat.pow_pos hv1
  have hctV0 : ct ≤ V0 := (by omega : ct ≤ v).trans (Nat.le_self_pow (by omega) v)
  have hmV0 : m ≤ V0 := hmv.trans (vp (by omega))
  have hX0V0 : Fintype.card (T.X 0) ≤ V0 := hX0v.trans (vp (by omega))
  have hNV0 : N ≤ V0 := hN.trans (vp (by omega))
  have hkapV : kapB ct m (Fintype.card (T.X 0)) N ≤ 3 * V0 ^ 5 := by
    unfold kapB
    have h1 : N + 2 * Fintype.card (T.X 0) ^ 2 ≤ 3 * V0 ^ 2 := by
      have h2 : N ≤ V0 ^ 2 := hNV0.trans (Nat.le_self_pow (by norm_num) V0)
      have h3 : Fintype.card (T.X 0) ^ 2 ≤ V0 ^ 2 := Nat.pow_le_pow_left hX0V0 2
      omega
    calc ct * (m * Fintype.card (T.X 0) * (N + 2 * Fintype.card (T.X 0) ^ 2)) ≤
          V0 * (V0 * V0 * (3 * V0 ^ 2)) := by gcongr
      _ = 3 * V0 ^ 5 := by ring
  set V := v ^ (8 * (a' + 2)) with hV
  have hU1V : U1 ≤ V := by
    have hcapV : capB ct m (Fintype.card (T.X 0)) N N ≤ 12 * V0 ^ 6 := by
      unfold capB
      have h1 : N + 2 ≤ 3 * V0 ^ 6 := by
        have h2 : N ≤ V0 ^ 6 := hNV0.trans (Nat.le_self_pow (by norm_num) V0)
        have h3 : 1 ≤ V0 ^ 6 := Nat.pow_pos hV0_1
        omega
      calc N + 2 + 3 * ct * kapB ct m (Fintype.card (T.X 0)) N ≤
            3 * V0 ^ 6 + 3 * V0 * (3 * V0 ^ 5) := by gcongr
        _ = 12 * V0 ^ 6 := by ring
    rw [hU1, hV, Nat.mul_comm 8, pow_mul, ← hV0]
    have h1 : 1 ≤ V0 ^ 7 := Nat.pow_pos hV0_1
    have h2 : 25 ≤ V0 := (by omega : 25 ≤ v).trans (Nat.le_self_pow (by omega) v)
    calc capB ct m (Fintype.card (T.X 0)) N N * (ct + ct) + 1 ≤
          12 * V0 ^ 6 * (V0 + V0) + V0 ^ 7 := by gcongr
      _ = 25 * V0 ^ 7 := by ring
      _ ≤ V0 * V0 ^ 7 := Nat.mul_le_mul_right _ h2
      _ = V0 ^ 8 := by rw [← pow_succ']
  -- the cardinalities are at most `20 * V ^ 9`, which is at most `Y`
  set Y := v ^ (9 * (8 * (a' + 2)) + 2) with hY
  have hV_ge : V0 ≤ V := vp (by omega)
  have h20V : 20 * V ^ 9 ≤ Y := by
    rw [hY, hV, ← pow_mul]
    calc 20 * v ^ (8 * (a' + 2) * 9) ≤ v ^ 2 * v ^ (9 * (8 * (a' + 2))) := by
          rw [Nat.mul_comm (8 * (a' + 2)) 9]
          exact Nat.mul_le_mul_right _ (by nlinarith)
      _ = v ^ (9 * (8 * (a' + 2)) + 2) := by rw [← pow_add, Nat.add_comm]
  have hV1 : 1 ≤ V := hV0_1.trans hV_ge
  have hV9_1 : 1 ≤ V ^ 9 := Nat.pow_pos hV1
  have hV_le9 : V ≤ V ^ 9 := Nat.le_self_pow (by norm_num) V
  have hctV : ct ≤ V := hctV0.trans hV_ge
  have hKV : K + K ≤ V := hK.trans (vp (by omega))
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := cards_le (R := R) (ch := ch) (FL := FL) (Pl := Pl)
    (U0 := N) (U1 := U1) hV1 (hct.h_le.trans hctV) (hmV0.trans hV_ge)
    ((Nat.le_succ J).trans ((hJ1.trans hX0V0).trans hV_ge))
    hKV (hX0V0.trans hV_ge) (hct.di_le.trans hctV)
    (hct.b_le.trans hctV) (fun d => (hct.sl_le d).trans hctV) (hNV0.trans hV_ge) hU1V
  have n7 := card_Tg_le (T := T) (m := m) (AA := K + K) hV1 (hct.h_le.trans hctV)
    (hmV0.trans hV_ge) ((Nat.le_succ J).trans ((hJ1.trans hX0V0).trans hV_ge))
    hKV (hX0V0.trans hV_ge) (hct.fl_le.trans hctV)
  have pwV : ∀ a, a ≤ 9 → V ^ a ≤ V ^ 9 := fun a ha => Nat.pow_le_pow_right hV1 ha
  have hNM : Fintype.card (NM R ch FL) = Fintype.card (sys R FL Pl).N :=
    Fintype.card_congr eN.symm
  have hZM : Fintype.card (ZM R ch FL) = Fintype.card (sys R FL Pl).Z :=
    Fintype.card_congr eZ.symm
  have hWb : Wb R ch FL N U1 = Fintype.card (Un R FL Pl N U1) := by
    rw [card_Un]; unfold Wb; rw [hNM]
  have hVY : V ≤ Y := hV_le9.trans (by omega)
  have hAA2 : (K + K) * (K + K) ≤ V ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hKV hKV
  refine ⟨hdead_le, hU1V, {
    aa := hAA2.trans ((pwV 2 (by norm_num)).trans (by omega))
    w := by rw [hWb]; have := pwV 7 (by norm_num); omega
    nm := by rw [hNM]; have := pwV 6 (by norm_num); omega
    mv := by have := pwV 5 (by norm_num); omega
    tg := by have := pwV 5 (by norm_num); omega
    nd := by have := pwV 2 (by norm_num); omega
    fl := (hct.fl_le.trans hctV).trans hVY
    di := (hct.di_le.trans hctV).trans hVY
    h := (hct.h_le.trans hctV).trans hVY
    j := ((hJ1.trans hX0V0).trans hV_ge).trans hVY
    t := by unfold tend; have := hmV0.trans hV_ge; omega
    tt := by
      rw [hWb]
      have h1 : b * Fintype.card (Sym2 T.Fl) * Fintype.card (Un R FL Pl N U1) ≤
          V * V * (18 * V ^ 7) := by
        have hbV' := hct.b_le.trans hctV
        have hflV' := hct.fl_le.trans hctV
        gcongr
      have h2 : V * V * (18 * V ^ 7) = 18 * V ^ 9 := by ring
      omega }, {
    zm := by rw [hZM]; have := pwV 5 (by norm_num); omega
    un := by have := pwV 7 (by norm_num); omega }, ?_⟩
  have h2 : h * kbar FL Uu (K + K) N ≤ ct * kapB ct m (Fintype.card (T.X 0)) N :=
    Nat.mul_le_mul hct.h_le (kbar_kapB hct hm1 hUu hX1)
  have h4 : (ct + 4) * (h * kbar FL Uu (K + K) N) ≤ 15 * V0 ^ 7 := by
    have hct5 : ct + 4 ≤ 5 * V0 := by omega
    calc (ct + 4) * (h * kbar FL Uu (K + K) N)
        ≤ (5 * V0) * (V0 * (3 * V0 ^ 5)) :=
          Nat.mul_le_mul hct5 (h2.trans (Nat.mul_le_mul hctV0 hkapV))
      _ = 15 * V0 ^ 7 := by ring
  have h5 : V0 ^ 7 ≤ V ^ 9 := (Nat.pow_le_pow_left hV_ge 7).trans (pwV 7 (by norm_num))
  omega

end Sizes

set_option maxHeartbeats 1600000 in
/-- **Paper: Proposition prop:pieces.** "For every tape automaton over A there are constants a, e,
C (a and e do not depend on the automaton) such that for all large v there is K with
v^e ≤ K ≤ Cv^e and the following holds for all T ≥ v^a with lg T ≤ (lg v)² and all 2 ≤ k ≤ v^64.
Cut an input word of at most KT′ symbols, T′ ≤ T, into K consecutive parts. The value of the
automaton in KT steps is the sum, over boundary states, valid data ρ as in Lemma lem:runnet,
numbers of units, good outcomes, and the contents of cut units, of products of the values of at
most kΛ pieces. A piece has at most CK/k blocks and parts, at most KTΛ/v^300 bits in cut units,
and at most KTΛ/k bits in all. The units, the pieces and what each table does are computed from
the numbers of units and the outcomes by v^C binary operations on numbers below v^C."
Here Λ = (lg v)^C, e ≥ 300 (as chosen in the printed proof) and the bound on lg T is not needed;
bits in all count every copy that the nodes of the piece ever hold and the zeros in slots. What a
table does is given by the units and the number of each move (cons and num), because the kind of
each role is one of the fixed list of roles of the relay and the laws. A step is one binary
operation on numbers below v^C, in a program that may depend on v, T and k.
The code of symbols is given by the caller: any injective `cb` with `c ≥ 1` bits for a symbol.
The constants `C` and `v₀` (how large v must be) are chosen after it and may depend on `c` and on
the automaton; `a` and `e` depend on neither.
The proof applies Lemma lem:runnet (Nc.G.start for the value, Nc.Dl.init_count for the units of a
node), then the clauses of Theorem thm:tree on the tower itself: `tree_towers` gives the tower,
`tower_sizes` its sizes in powers of v, `tree_value` the value (in `prop_pieces_identity`) and
`tree_slp` the program (in `prop_pieces_program`); the nodes are called heavy as printed. -/
theorem prop_pieces {h : ℕ} [NeZero h]
    (VL : VLaws A (cNear (h := h)) (dNear (h := h)) (2 ^ ee h)) (h3 : 3 ≤ h)
    (hgain : 4 * (1 + 8 * VL.C₁) ≤ h) :
    ∃ a e : ℕ, 300 ≤ e ∧ ∀ (Γ S Q : Type) [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
      [Fintype Q] [DecidableEq Q] (mu : Nc.Letter S Unit Γ → Matrix Q Q A) {c : ℕ}
      (cb : Option Γ → Fin c → Bool), 0 < c → Function.Injective cb →
      ∃ C v₀ : ℕ, ∀ v, v₀ ≤ v → ∃ K, v ^ e ≤ K ∧ K ≤ C * v ^ e ∧
        ∀ T k, v ^ a ≤ T → 2 ≤ k → k ≤ v ^ 64 →
          Nonempty (PieceCut (kindList A ((univ : Finset VL.Di).toList.map VL.L))
            mu cb v K T k C) := by
  classical
  have he2 : 2 ≤ ee h := by
    unfold Nc.Tower.ee
    have : 3 * 2 ≤ h * (h - 1) := Nat.mul_le_mul h3 (by omega)
    omega
  obtain ⟨ct, htow⟩ := tree_towers VL h3 hgain
  generalize he : 300 * ee h + 64 = e
  generalize ha' : 42 * e + 391 = a'
  refine ⟨a' + e + 3, e, by omega, fun Γ S Q _ _ _ _ _ _ mu c cb hc0 hcb => ?_⟩
  generalize hσ : Fintype.card S + 1 = σ
  generalize hbV : 8 * (a' + 2) = bV
  generalize hbY : 9 * bV + 2 = bY
  generalize hCop : (4 + (2 * ct * ct + 1 + ct) * ct) * 8 = cCop
  generalize hEe : (e + 2) ^ 7 = Ee
  generalize hcm : 1 + 8 * (ct * (2 * ct + 1) ^ 7) = cm
  generalize hW : 8 * cCop * (ct + 4) * cKap ct * (4 * c + 5) * Ee +
      8 * cm * Ee * (4 * c + 4) + 4 = W
  generalize hC : W + (1 + ct + 2 ^ ee h * (2 * ct + 1) * (e + 2)) + 17 * bY + c + 16 +
      (4 * c + 4) = C
  refine ⟨C, 8 * c + 2 * σ + ct + 25, fun v hv => ?_⟩
  have hv1 : 1 ≤ v := by omega
  refine ⟨v ^ e, le_rfl, Nat.le_mul_of_pos_left _ (by omega), fun T k hT hk hk' => ?_⟩
  generalize hK : v ^ e = K
  have vp : ∀ {x y}, x ≤ y → v ^ x ≤ v ^ y := fun h => Nat.pow_le_pow_right hv1 h
  have hK0 : 0 < K := hK ▸ Nat.pow_pos hv1
  have hMv : K + K ≤ v ^ (e + 1) := by
    rw [pow_succ, hK]
    calc K + K = K * 2 := (Nat.mul_two K).symm
      _ ≤ K * v := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨ub, hub⟩ : ∃ ub, ub = T / v ^ a' := ⟨_, rfl⟩
  obtain ⟨load, hload⟩ : ∃ l, l = 2 * ((T + (K + K) * σ) * c / ub + (K + K)) := ⟨_, rfl⟩
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := pieces_numbers (σ := σ) hc0 (by omega) (by omega)
    (by omega) hMv (by omega) hT hub hload
  have hload1 : 1 ≤ load := (Nat.le_add_left 1 _).trans b6
  obtain ⟨J, m, Uu, Tw, Rt, FL, hct, hX1, hX2, hm1, hm2, hUu⟩ := htow (K + K) (by omega)
  have hH := hct.toTHypR
  have hcpos := hct.c_pos
  have hAX : K + K ≤ Fintype.card (Tw.X 0) := hX1
  obtain ⟨ch⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (K + K)) (β := Tw.X 0)
    (by rwa [Fintype.card_fin])
  obtain ⟨Pl⟩ := exists_place Tw ch
  have hJX := two_pow_le (T := Tw) (le_trans (by norm_num) hct.three) hct.bot_pos
  have hdep : J + 1 ≤ (2 * ct + 1) * lg (K + K) :=
    depth_le hJX (hX2.trans (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨U1, hU1⟩ :
      ∃ U1, U1 = capB ct m (Fintype.card (Tw.X 0)) load load * (ct + ct) + 1 := ⟨_, rfl⟩
  -- the sizes of the tower in powers of `v`
  obtain ⟨hdead_le, hU1V, hBd, hB2, hYhY⟩ := tower_sizes (Pl := Pl) hct hX1 hX2 hm1 hm2 hUu
    (by omega) hMv (show 7 * e + 13 ≤ a' by omega) b5 hU1
  rw [hbV] at hU1V hBd hB2 hYhY
  rw [hbY] at hBd hB2 hYhY
  have hdead_ub : v ^ (42 * e + 91) * v ^ 300 * ub ≤ T := by
    rw [← pow_add, Nat.mul_comm, hub]
    exact (Nat.mul_le_mul_left _ (vp (by omega))).trans (Nat.div_mul_le_self _ _)
  set Y := v ^ bY with hY
  -- loads and logarithms
  set Yh := (ct + 4) * (h * kbar FL Uu (K + K) load) + 1 with hYh
  have hYh0 : 0 < Yh := Nat.succ_pos _
  have htot : ∀ (n : Dl.NN K load) (o : (sys Rt FL Pl).N → Fin U1),
      ∑ p, treeUp Rt FL Pl n o p ≤ Yh := fun n o =>
    (tree_up_total hH n o).trans (by
      have := Nat.mul_le_mul_right (h * kbar FL Uu (K + K) load) (show 4 ≤ ct + 4 by omega)
      omega)
  have hnode : ∀ (n : Dl.NN K load) (o : (sys Rt FL Pl).N → Fin U1) p,
      (treeUp Rt FL Pl n o p +
        ∑ q ∈ univ.filter (fun q => q ≠ Pl.pt none ∧ treePar Rt FL Pl n o q = p),
          treeUp Rt FL Pl n o q) * v ^ 300 ≤ Yh := fun n o p =>
    (tree_up_node hH hct.pq hct.pow ((by
        rw [← pow_mul]
        exact (vp (show 300 * ee h ≤ e by omega)).trans (by omega) :
          (v ^ 300) ^ ee h ≤ K + K).trans hX1)
      n o hct.b_le hct.bot p).trans (by
        have := Nat.mul_le_mul_right (h * kbar FL Uu (K + K) load) (show ct + 1 ≤ ct + 4 by omega)
        omega)
  have hupY : ∀ (n : Dl.NN K load) (o : (sys Rt FL Pl).N → Fin U1) p,
      treeUp Rt FL Pl n o p ≤ Y := fun n o p =>
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ p)).trans (htot n o)).trans hYhY
  obtain ⟨g1, g2, g3, tab, htab⟩ := prop_pieces_program Rt FL Pl ct Yh k
    (le_trans (by omega) (Nat.le_self_pow (show bY ≠ 0 by omega) v)) hBd hB2
    (b5.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))) (hU1V.trans (vp (by omega)))
    hBd.j hupY
  have hNM : Fintype.card (NM Rt ch FL) = Fintype.card (sys Rt FL Pl).N :=
    Fintype.card_congr eN.symm
  have hN_Y : Fintype.card (sys Rt FL Pl).N ≤ Y := by rw [← hNM]; exact hBd.nm
  have hNd_Y : Fintype.card (Nd Tw) ≤ Y := hBd.nd
  have hMv_Y : Fintype.card (Mv Rt ch FL) ≤ Y := hBd.mv
  have hk64 : k ≤ v ^ 300 := hk'.trans (vp (by norm_num))
  have hkM : k ≤ 4 * (K + K) := by
    have : v ^ 64 ≤ K := hK ▸ vp (by omega)
    omega
  generalize hL : lg v = L
  have hL2 : 2 ≤ L := hL ▸ lg_two (by omega)
  have hlgK : lg (K + K) ≤ (e + 2) * L := by
    have h1 : K + K < 2 ^ ((e + 1) * L) := by
      calc K + K ≤ v ^ (e + 1) := hMv
        _ < (2 ^ L) ^ (e + 1) :=
          Nat.pow_lt_pow_left (hL ▸ Nat.lt_pow_succ_log_self (by norm_num) v) (by omega)
        _ = 2 ^ ((e + 1) * L) := by rw [← pow_mul, Nat.mul_comm]
    have h2 : Nat.log 2 (K + K) < (e + 1) * L := Nat.log_lt_of_lt_pow (by omega) h1
    have e1 : (e + 2) * L = (e + 1) * L + L := by ring
    unfold lg
    omega
  have hPL : lg (K + K) ^ 7 ≤ Ee * L ^ 7 := by
    rw [← hEe, ← mul_pow]
    exact Nat.pow_le_pow_left hlgK 7
  have hWC : ∀ X, X ≤ W * L ^ 7 * (K * T) → X ≤ K * T * lg v ^ C := fun X hX => by
    rw [hL, Nat.mul_comm (K * T)]
    exact hX.trans (Nat.mul_le_mul_right _ (const_mul_pow_le hL2 (by omega)))
  have hYub : Yh * ub ≤ 2 * (ct + 4) * cKap ct * (4 * c + 5) * Ee * L ^ 7 * (K * T) := by
    have hk2 : h * kbar FL Uu (K + K) load + 1 ≤
        2 * ct * kapB ct m (Fintype.card (Tw.X 0)) load := by
      have h1 : h * kbar FL Uu (K + K) load ≤ ct * kapB ct m (Fintype.card (Tw.X 0)) load :=
        Nat.mul_le_mul hct.h_le (kbar_kapB hct hm1 hUu hAX)
      have hkp : 1 ≤ ct * kapB ct m (Fintype.card (Tw.X 0)) load := by
        unfold kapB
        exact Nat.mul_pos hcpos (Nat.mul_pos hcpos
          (Nat.mul_pos (Nat.mul_pos hm1 (by omega)) (by omega)))
      calc h * kbar FL Uu (K + K) load + 1
          ≤ ct * kapB ct m (Fintype.card (Tw.X 0)) load +
            ct * kapB ct m (Fintype.card (Tw.X 0)) load := Nat.add_le_add h1 hkp
        _ = 2 * ct * kapB ct m (Fintype.card (Tw.X 0)) load := by ring
    have hkap := kapB_tree (N := load) hX2 hm2 hdep
    have hYh_le : Yh ≤
        (ct + 4) * (cKap ct * (lg (K + K) ^ 7 * (K + K) * (load + (K + K) ^ 2))) := by
      have h1 : Yh ≤ (ct + 4) * (h * kbar FL Uu (K + K) load + 1) := by
        rw [hYh, Nat.mul_add, Nat.mul_one]; omega
      exact h1.trans (Nat.mul_le_mul_left _ (hk2.trans hkap))
    calc Yh * ub
        ≤ (ct + 4) * cKap ct * (lg (K + K) ^ 7 * (K + K) * (load * ub + (K + K) ^ 2 * ub)) := by
          linarith only [Nat.mul_le_mul_right ub hYh_le,
            show (ct + 4) * (cKap ct * (lg (K + K) ^ 7 * (K + K) * (load + (K + K) ^ 2))) * ub =
              (ct + 4) * cKap ct * (lg (K + K) ^ 7 * (K + K) * (load * ub + (K + K) ^ 2 * ub)) by
              ring]
      _ ≤ (ct + 4) * cKap ct * (Ee * L ^ 7 * (K + K) * ((4 * c + 4) * T + T)) := by gcongr
      _ = _ := by ring
  have h18m : 1 + 8 * m ≤ cm * Ee * L ^ 7 := by
    have h1 : 1 ≤ lg (K + K) ^ 7 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc 1 + 8 * m ≤ lg (K + K) ^ 7 + 8 * (ct * ((2 * ct + 1) ^ 7 * lg (K + K) ^ 7)) :=
          Nat.add_le_add h1 (Nat.mul_le_mul_left _ (m_le hm2 hdep))
      _ = cm * lg (K + K) ^ 7 := by rw [← hcm]; ring
      _ ≤ cm * (Ee * L ^ 7) := Nat.mul_le_mul_left _ hPL
      _ = _ := by ring
  have hKT : T ≤ K * T := Nat.le_mul_of_pos_left _ hK0
  have hL1 : 1 ≤ L ^ 7 := Nat.one_le_pow _ _ (by omega)
  have hCop_le :
      (4 + (2 * Fintype.card Tw.Nr * FL.G₁ + 1 + ct) * Fintype.card FL.Di) * 8 ≤ cCop := by
    rw [← hCop]
    have := hct.nr_le; have := hct.g_le; have := hct.di_le
    gcongr
  refine ⟨{
    ub := ub
    ub_pos := b1
    U0 := load
    load := load
    unit_le := ⟨b2, ?_⟩
    A' := extra Tw (K + K)
    E := Fintype.card (Mv Rt ch FL)
    U1 := U1
    U1_pos := by rw [hU1]; exact Nat.succ_pos _
    num := pieceNum (T := Tw) (K := K) ct k
    D := Y ^ 4
    steps := Y ^ 17
    sys := sys Rt FL Pl
    plan := Tow.plan Rt FL Pl load load U1
    cap := capN FL load Uu (K + K) load
    ok := plan_ok_cap hH
    grp := fun n o => pieceFin Rt FL Pl ct Yh k n o
    tab := tab
    tab_valid := htab
    digits := ⟨g1, g2, g3, Nat.one_lt_pow (by norm_num) (Nat.one_lt_pow (by omega) (by omega))⟩
    kinds_mem := fun r => ?_
    outcomes_le := hN_Y.trans (vp (by omega))
    num_le := ?_
    blocks_le := fun n o _ _ g => ?_
    cut_le := fun n o hn hg g => ?_
    all_le := fun n o hn hg g => ?_
    steps_le := ?_
    value := fun i e' u ℓ' hℓ hu => ?_ }⟩
  · rw [hL, Nat.mul_comm T]
    refine b3.trans (Nat.mul_le_mul_right _
      (le_trans (le_of_eq (by simp))
        (const_mul_pow_le (e := 0) hL2 (show 4 * c + 4 + 0 ≤ C by omega))))
  · have hk' : (sys Rt FL Pl).kind r.1 ∈ relay A :: (univ : Finset VL.Di).toList.map VL.L := by
      change kindM FL (eE Rt FL r.1) ∈ _
      rcases eE Rt FL r.1 with y | l
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hct.mem _)
    exact List.mem_flatMap.2 ⟨_, hk', List.mem_map.2 ⟨r.2, by simp, rfl⟩⟩
  · refine (min_le_left _ _).trans ?_
    rw [hL]
    have hdepL : J + 1 ≤ (2 * ct + 1) * (e + 2) * L := by
      calc J + 1 ≤ (2 * ct + 1) * lg (K + K) := hdep
        _ ≤ (2 * ct + 1) * ((e + 2) * L) := Nat.mul_le_mul_left _ hlgK
        _ = _ := by ring
    have h1 : 1 + ct + 2 ^ ee h * ((J + 1) * k) ≤
        (1 + ct + 2 ^ ee h * (2 * ct + 1) * (e + 2)) * L * k := by
      have hLk : 1 ≤ L * k := Nat.mul_pos (by omega) (by omega)
      calc 1 + ct + 2 ^ ee h * ((J + 1) * k) ≤
            (1 + ct) * (L * k) + 2 ^ ee h * ((2 * ct + 1) * (e + 2) * L * k) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ hLk)
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hdepL))
        _ = _ := by ring
    calc 1 + ct + 2 ^ ee h * ((J + 1) * k) ≤
          (1 + ct + 2 ^ ee h * (2 * ct + 1) * (e + 2)) * L ^ 1 * k := by simpa using h1
      _ ≤ L ^ C * k := Nat.mul_le_mul_right _ (const_mul_pow_le hL2 (by omega))
      _ = k * L ^ C := Nat.mul_comm _ _
  · refine (piece_blocks hYh0 hct.bot (htot n o) (by omega) hkM g).trans ?_
    linarith only [Nat.mul_le_mul_right K (show 8 ≤ C by omega)]
  · refine hWC _ ?_
    have h1 := piece_cut hYh0 hct.bot (htot n o) (by omega) hn hg hct.sl_le hCop_le (hnode n o)
      (hdead_le o) g
    have h3 : v ^ 300 ≤ K := hK ▸ vp (by omega)
    grw [mul_right_comm, h1]
    refine le_of_eq_of_le (by ring : _ = cCop * (Yh * ub) +
      (1 + 8 * m) * (load * ub) * v ^ 300 + 3 * (v ^ (42 * e + 91) * v ^ 300 * ub)) ?_
    grw [hdead_ub, hYub, h18m, b3, h3]
    have hW1 :
        2 * cCop * (ct + 4) * cKap ct * (4 * c + 5) * Ee + cm * Ee * (4 * c + 4) + 3 ≤ W := by
      rw [← hW]
      refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (by omega)
      · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))))
      · calc cm * Ee * (4 * c + 4) = 1 * cm * Ee * (4 * c + 4) := by ring
          _ ≤ 8 * cm * Ee * (4 * c + 4) := by gcongr; omega
    have hT1 : T ≤ L ^ 7 * (K * T) := hKT.trans (Nat.le_mul_of_pos_left _ hL1)
    linarith only [Nat.mul_le_mul_right (L ^ 7 * (K * T)) hW1, Nat.mul_le_mul_left 3 hT1]
  · refine hWC _ ?_
    have h1 := piece_all hYh0 hct.bot (htot n o) (by omega) hn hg hct.sl_le hCop_le (hnode n o)
      (hdead_le o) hk64 hkM g
    have h2 : v ^ (42 * e + 91) * k * ub ≤ T :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk64)).trans hdead_ub
    grw [mul_right_comm, h1]
    refine le_of_eq_of_le (by ring : _ = 4 * cCop * (Yh * ub) +
      8 * K * (1 + 8 * m) * (load * ub) + 4 * (v ^ (42 * e + 91) * k * ub)) ?_
    grw [h2, hYub, h18m, b3]
    have hT1 : T ≤ L ^ 7 * (K * T) := hKT.trans (Nat.le_mul_of_pos_left _ hL1)
    rw [← hW]
    linarith only [Nat.mul_le_mul_left 4 hT1]
  · have hYC : Y ≤ v ^ C := vp (by omega)
    refine ⟨?_, ?_, (by rw [card_party Pl]; exact hNd_Y.trans hYC), hMv_Y.trans hYC,
      b5.trans (vp (by omega)), hU1V.trans (vp (by omega))⟩
    · rw [hY, ← pow_mul]; exact vp (by omega)
    · rw [hY, ← pow_mul]; exact vp (by omega)
  · have hU : (T + (Fintype.card S + 1)) * c / ub + 1 ≤ load := by rwa [hσ]
    rw [Nc.G.start hcb hc0 b1 hU (sys Rt FL Pl).np i e' u hℓ hu]
    refine Finset.sum_congr rfl fun q _ => if_congr Iff.rfl ?_ rfl
    refine Finset.sum_congr rfl fun ρ _ => if_congr Iff.rfl ?_ rfl
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : ∀ p, ∑ d, ((n p d).val + (n d p).val) ≤ load
    · rw [if_pos hn]
      exact prop_pieces_identity hH b1 (capN_capB hct hm1 hUu hAX)
        (fun d => hct.len _ (hct.mem d)) hcpos hU1 mu cb q _ ρ n fun o =>
        pieceFin Rt FL Pl ct Yh k n o
    · rw [if_neg hn]
      push Not at hn
      obtain ⟨p, hp⟩ := hn
      unfold posVal
      refine Finset.sum_eq_zero fun y _ => ?_
      split_ifs
      swap
      · rfl
      refine Finset.prod_eq_zero (mem_univ p) ?_
      by_contra h0
      rw [Nc.G.tabInit_eq] at h0
      obtain ⟨R0, -, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
      obtain ⟨C0, -, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
      split_ifs at h4 with h5
      swap
      · exact h4 rfl
      have := Nc.Dl.init_count (fun κ => (Nc.Cut.length_parts_le _ _ _).trans hℓ) h5 h4
      rw [hσ, ← hload] at this
      exact absurd this (not_le.2 hp)

end Paper
