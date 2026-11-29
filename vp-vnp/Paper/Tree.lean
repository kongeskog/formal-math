/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Nc.Tower.Tower
import Nc.Tow.Cst
import Paper.Laws

/-!
# The paper, section "Networks are sums of thin trees": the parts of Theorem thm:tree

For numbers of units between pairs of nodes, the moves of the tower plan rewrite a product of
initial tables, one for every node, as a sum, over good outcomes, of products over the pieces of
a tree on the nodes.

The theorem itself is not stated in this file. It provides its parts for one tower: the tree
(`treePar`, `treeUp`, `cur_tree`), the value `tree_value` for any family of initial tables, the
program `tree_slp` of the plan, the parents and the loads, the bounds (`tree_up_node`,
`tree_up_total`, `thm_tree_copies`), and the towers of all sizes `tree_towers`. They are applied
one by one in the proof of Proposition prop:pieces in Paper/Pieces.lean.
-/

set_option linter.unusedSectionVars false

namespace Paper

open Finset Nc Nc.G Nc.Tow Nc.Vp Unc
open Nc.Tower (U x NN ee JJ tower SL2 gen XX npair npair_sym)
open NS1 (lg)

section Build

variable {F : Type} [CommRing F] {h b J m Uu AA A' N U1 : ℕ} {T : Tower h b J} (R : Routes T m Uu)
  {ch : Fin AA ↪ T.X 0} (FL : FlagLaws F T) (Pl : Place T ch A') {lhat : ℕ}

/-- The stage of a node of the tree. -/
def ndStage : Nd T → ℕ
  | none => J + 1
  | some s => s.1.1

/-- The parent of a node of the tree. -/
noncomputable def ndPar (Lf : ∀ j, T.Ed j → ℕ) : Nd T → Nd T
  | none => none
  | some s => parN Lf s.1.1 s.2

theorem ndStage_par (Lf : ∀ j, T.Ed j → ℕ) {ν : Nd T} (hν : ν ≠ none) :
    ndStage (ndPar Lf ν) = ndStage ν + 1 := by
  rcases ν with _ | ⟨j, c⟩
  · exact absurd rfl hν
  · show ndStage (parN Lf j.1 c) = j.1 + 1
    unfold parN
    split_ifs with hj
    · rfl
    · have := j.2
      show J + 1 = j.1 + 1
      omega

theorem card_ndChildren (Lf : ∀ j, T.Ed j → ℕ) [DecidableEq (Nd T)] {ν : Nd T} (hν : ν ≠ none) :
    (univ.filter fun μ : Nd T => μ ≠ none ∧ ndPar Lf μ = ν).card ≤ b := by
  rcases nd_cases ν with rfl | ⟨i, hi, c', rfl⟩
  · exact absurd rfl hν
  rcases i with _ | j
  · refine le_of_eq_of_le (card_eq_zero.2 (filter_false_of_mem fun μ _ hμ => ?_)) (Nat.zero_le _)
    have := ndStage_par Lf hμ.1
    rw [hμ.2] at this
    exact absurd this.symm (Nat.succ_ne_zero _)
  · refine le_trans ?_ (card_children (Lf := Lf) (j := j) (by omega) c')
    refine le_trans (card_le_card ?_) (card_image_le (f := fun c : T.X j => nd (by omega) c))
    intro μ hμ
    obtain ⟨-, hμ1, hμ2⟩ := mem_filter.1 hμ
    have hs := ndStage_par Lf hμ1
    rw [hμ2] at hs
    rcases nd_cases μ with rfl | ⟨i, hi', c, rfl⟩
    · exact absurd rfl hμ1
    have e : i = j := by
      simp only [ndStage, nd] at hs
      omega
    subst e
    refine mem_image.2 ⟨c, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    have h2 : parN Lf i c = nd hi c' := hμ2
    unfold parN at h2
    rw [dif_pos hi, nd_inj] at h2
    exact h2

theorem card_ndRoot (Lf : ∀ j, T.Ed j → ℕ) [DecidableEq (Nd T)] :
    (univ.filter fun μ : Nd T => μ ≠ none ∧ ndPar Lf μ = none).card ≤ Fintype.card (T.X J) := by
  rw [← card_univ (α := T.X J)]
  refine le_trans (card_le_card ?_) (card_image_le (f := fun c : T.X J => nd le_rfl c))
  intro μ hμ
  obtain ⟨-, hμ1, hμ2⟩ := mem_filter.1 hμ
  rcases nd_cases μ with rfl | ⟨i, hi', c, rfl⟩
  · exact absurd rfl hμ1
  have h2 : parN Lf i c = none := hμ2
  unfold parN at h2
  split_ifs at h2 with hi
  · exact absurd h2 nd_ne_none
  · have e : i = J := by omega
    subst e
    exact mem_image.2 ⟨c, mem_univ _, rfl⟩

theorem ndStage_eq_top {ν : Nd T} : ndStage ν = J + 1 ↔ ν = none := by
  rcases ν with _ | ⟨j, c⟩
  · simp [ndStage]
  · have := j.2
    simp [ndStage]
    omega

/-- The parent of a party. -/
noncomputable def treePar (n : Fin AA → Fin AA → Fin (N + 1)) (o : (sys R FL Pl).N → Fin U1)
    (p : Fin (AA + A')) : Fin (AA + A') :=
  Pl.pt (ndPar (lev (load N (nn n) (oo o))) (Pl.pt.symm p))

/-- The load at a party: the number of units between it and its parent. -/
noncomputable def treeUp (n : Fin AA → Fin AA → Fin (N + 1)) (o : (sys R FL Pl).N → Fin U1) (p : Fin (AA + A')) : ℕ :=
  onN (fb (lev (load N (nn n) (oo o)))) 0 (Pl.pt.symm p)

variable {R FL Pl}

theorem valid_of (n : Fin AA → Fin AA → Fin (N + 1)) (h : ∀ a, ∑ c, ((n a c).1 + (n c a).1) ≤ N) : Valid N (nn n) := by
  intro a
  refine le_trans (Finset.sum_le_sum fun c _ => ?_) (h a)
  split_ifs
  · exact Nat.zero_le _
  · exact le_rfl

/-- Every unit of the end is dead or lies between a chamber and its parent. -/
theorem cur_tree {n : Fin AA → Fin AA → Fin (N + 1)}
    (hv : Valid N (nn n)) {o : (sys R FL Pl).N → Fin U1} (hg : ∀ x, (plan R FL Pl N N U1).good n o x)
    {u : Un R FL Pl N U1} (hu : u ∈ (plan R FL Pl N N U1).cur n o (Fintype.card (Mv R ch FL)))
    (hd : u ∉ deadU N o) (hloop : hold0 (sys R FL Pl).np u ≠ hold1 (sys R FL Pl).np u) :
    ∃ s : Σ j : Fin (J + 1), T.X j,
      s(hold0 (sys R FL Pl).np u, hold1 (sys R FL Pl).np u) =
        s(Pl.pt (some s), treePar R FL Pl n o (Pl.pt (some s))) := by
  classical
  have hp : ∀ mv, GoodMv N (nn n) (oo o) mv := fun mv => by
    have h1 : GoodMv N (nn n) (oo o) (eE R FL ((eE R FL).symm mv)) := hg ((eE R FL).symm mv)
    rwa [Equiv.apply_symm_apply] at h1
  obtain ⟨hseen, hal⟩ := cur_end hu
  cases u with
  | init a c kk =>
    exfalso
    have hkn := mem_seen_init.1 hseen
    have hdone : tgB R ch a c kk = .done := hal ⟨hv, hkn⟩
    have hne : a ≠ c := fun e => by
      subst e
      exact hloop rfl
    unfold tgB at hdone
    rw [if_neg hne] at hdone
    split_ifs at hdone with hs
    exact (edgeO_hold (R := R) (ch := ch) (AA := AA) (m := m) (c := ch a) (c' := ch c)
      (γ := gam ch a kk) (s := 0)
      (R.pl_pos (fun e => hne (ch.injective e)) _)).1 hdone
  | new ν kk =>
    have hko := mem_seen_new.1 hseen
    have halv : alv N (nn n) (oo o) (eN ν) = (o ν).1 := by
      rw [alv_good _ (hp _)]
      unfold oo
      rw [Equiv.symm_apply_apply]
    have hlt : kk.1 < (o ν).1 := by
      by_contra hge
      refine hd (mem_image.2 ⟨ν, mem_univ _, ?_⟩)
      rw [Fin.le_def] at hko
      have e : kk = o ν := Fin.ext (by omega)
      rw [e]
    have hA : AlU N n o (Uid.new ν kk : Un R FL Pl N U1) := by
      change kk.1 < alv N (nn n) (oo o) (eN ν)
      rw [halv]
      exact hlt
    have hdone : tgM (eN ν).1 (eN ν).2 = .done := hal hA
    have e0 : hold0 (sys R FL Pl).np (Uid.new ν kk : Un R FL Pl N U1) =
        Pl.pt (partM (eN ν).1 ((kindM FL (eN ν).1).cnEnd (eN ν).2 false)) :=
      np_eq R FL Pl ν false
    have e1 : hold1 (sys R FL Pl).np (Uid.new ν kk : Un R FL Pl N U1) =
        Pl.pt (partM (eN ν).1 ((kindM FL (eN ν).1).cnEnd (eN ν).2 true)) :=
      np_eq R FL Pl ν true
    rw [e0, e1]
    have hal' : alv N (nn n) (oo o) (eN ν) ≠ 0 := by omega
    revert hdone hal'
    generalize eN ν = w
    intro hdone hal'
    rcases w with ⟨⟨x, hx⟩ | l, β⟩
    · have hnum : num N (nn n) (oo o) (.inl ⟨x, hx⟩) ≠ 0 := by
        have := alv_le_num (lhat := N) (n := nn n) (o := oo o) (FL := FL) ⟨x, hx⟩ β
        omega
      obtain ⟨j, hj, c, h2⟩ := done_hold hx (β := β) hdone hnum
      refine ⟨⟨⟨j, Nat.lt_succ_of_le hj⟩, c⟩, ?_⟩
      have h3 : s(partM (.inl ⟨x, hx⟩) ((kindM FL (.inl ⟨x, hx⟩)).cnEnd β false),
          partM (.inl ⟨x, hx⟩) ((kindM FL (.inl ⟨x, hx⟩)).cnEnd β true)) =
          s(nd hj c, parN (lev (load N (nn n) (oo o))) j c) := h2
      have h4 := congrArg (Sym2.map Pl.pt) h3
      simp only [Sym2.map_mk] at h4
      rw [h4, treePar, Equiv.symm_apply_apply]
      rfl
    · simp [tgM] at hdone

end Build

section Good

variable {F : Type} [CommRing F] {h b J m Uu AA A' N U1 ℓ : ℕ} {T : Tower h b J} {R : Routes T m Uu}
  {ch : Fin AA ↪ T.X 0} {FL : FlagLaws F T} {Pl : Place T ch A'}

/-- "Every possible outcome is good, by Theorem thm:laws(b), the triangle inequality over the tℓ layers, and λ ≥ 1." -/
theorem thm_tree_poss_good (hℓ : 0 < ℓ) (n : Fin AA → Fin AA → Fin (N + 1)) (o : (sys R FL Pl).N → Fin U1)
    (x : Fin (Fintype.card (Mv R ch FL))) (hp : (Tow.plan R FL Pl N N U1).Poss n o ℓ x) :
    (Tow.plan R FL Pl N N U1).good n o x := by
  refine poss_good hℓ ?_
  obtain ⟨ι, hι⟩ := hp
  refine ⟨ι, fun ν => ?_⟩
  have h1 : (eN (Pl := Pl)).symm ⟨eE R FL x, ν⟩ = ⟨x, ν⟩ := by
    rw [Equiv.symm_apply_eq]
    rfl
  unfold oo
  rw [h1]
  exact hι ν

end Good

section Program

variable {F : Type} [CommRing F] {h b J m Uu AA A' U0 U1 : ℕ} {T : Tower h b J}
variable {R : Routes T m Uu} {ch : Fin AA ↪ T.X 0} {FL : FlagLaws F T} {Pl : Place T ch A'} {lhat : ℕ}
variable {Inp ι : Type} {Dd Y p : ℕ} {inp : ι → Inp → Fin Dd} {H : Set (Inp → ℕ)}
variable {nI : Inp → Fin AA → Fin AA → Fin (U0 + 1)} {oI : Inp → (sys R FL Pl).N → Fin U1}

/-- The program of the tower plan, with the parents and the loads. -/
theorem tree_slp (hA : Alph Dd Y) (hB : Bnd R ch FL U0 U1 Y) (hB2 : Bnd2 R FL Pl U0 U1 Y)
    (hS : SlpN inp p H) (hn : ∀ a c, (fun x => ((nI x a c : Fin (U0 + 1)) : ℕ)) ∈ H)
    (ho : ∀ ν, (fun x => ((oI x ν : Fin U1) : ℕ)) ∈ H) (lhat : ℕ) :
    ∃ H', SlpN inp (p + Y ^ 16) H' ∧ Units nI oI lhat H' ∧
      HostOk (fun x => load lhat (nn (nI x)) (oo (oI x))) H' ∧
      (∀ (j : ℕ) (_ : j ≤ J) (c : T.X j),
        (fun x => fb (lev (load lhat (nn (nI x)) (oo (oI x)))) j c) ∈ H') ∧
      ∀ a c, (fun x => ((nI x a c : Fin (U0 + 1)) : ℕ)) ∈ H' := by
  have hR : Rng (nX nI) (oX oI : Inp → NM R ch FL → ℕ) U0 U1 := rng
  have hS0 : SY inp Y p 0 H := by
    unfold SY
    rw [Nat.zero_mul, Nat.add_zero]
    exact hS
  have hb0 : Base (nX nI) (oX oI : Inp → NM R ch FL → ℕ) H := ⟨hn, fun ν => ho _⟩
  obtain ⟨H1, s1, f1⟩ := after_stage hA hB hR hS0 hb0
  obtain ⟨H2, s2, u2, f2⟩ := units_stage hA hB hB2 s1 f1
  obtain ⟨H3, s3, u3, f3⟩ :=
    host_stage (L := fun x => load lhat (nX nI x) (oX oI x)) hA hB s2
    (fun j i => u2 (f1.isMin j i))
  obtain ⟨H4, s4, u4, f4⟩ := fb_stage (L := fun x => load lhat (nX nI x) (oX oI x)) hA hB
    (fun x τ => ld_le (hR.n x) (hR.o x) _ τ) s3 (fun τ => u3 (u2 (f1.load τ)))
  refine ⟨H4, ?_, (f2.weaken u3).weaken u4, fun j hj c c' => u4 (f3 j hj c c'), f4,
    fun a c => u4 (u3 (u2 (f1.n a c)))⟩
  refine SlpN.le hA.zero_lt ?_ s4
  have h3 := hA.three
  have h4 : 0 + 11 + 8 * Y + 5 + 1 + 1 ≤ Y ^ 4 := by
    have e1 : Y ^ 4 = Y ^ 3 * Y := by ring
    have e2 : 3 ^ 3 ≤ Y ^ 3 := Nat.pow_le_pow_left h3 3
    have e3 : 3 ^ 3 * Y ≤ Y ^ 3 * Y := Nat.mul_le_mul_right _ e2
    omega
  have h5 : (0 + 11 + 8 * Y + 5 + 1 + 1) * Y ^ 12 ≤ Y ^ 16 := by
    grw [h4, ← pow_add]
  exact Nat.add_le_add_left h5 p

/-- Parents are computed: the indicator of "q is the parent of p". -/
theorem par_computed {U0' : ℕ} {n' : Inp → Fin AA → Fin AA → Fin (U0' + 1)} {o' : Inp → (sys R FL Pl).N → Fin U1}
    (hH : HostOk (fun x => load U0' (nn (n' x)) (oo (o' x))) H)
    (a q : Fin (AA + A')) :
    (ind fun x => treePar R FL Pl (n' x) (o' x) a = q) ∈ H ∪ {(fun _ => 0), (fun _ => 1)} := by
  classical
  have hconst : ∀ P : Prop, (ind fun _ : Inp => P) ∈ H ∪ {(fun _ => 0), (fun _ => 1)} := by
    intro P
    by_cases hP : P
    · refine Or.inr (Or.inr (funext fun x => ?_))
      exact ind_true (P := fun _ : Inp => P) hP
    · refine Or.inr (Or.inl (funext fun x => ?_))
      exact ind_false (P := fun _ : Inp => P) hP
  rcases nd_cases (Pl.pt.symm a) with e | ⟨j, hj, c, e⟩
  · simp only [treePar, e, ndPar]
    exact hconst _
  simp only [treePar, e]
  by_cases hjJ : j < J
  · -- the parent of a node of stage `j` is of stage `j + 1`
    have hoff : ndStage (Pl.pt.symm q) ≠ j + 1 →
        ∀ x, ¬ (Pl.pt (ndPar (lev (load U0' (nn (n' x)) (oo (o' x))))
          (nd hj c)) = q) :=
      fun hq x hx => hq (by rw [← hx, Equiv.symm_apply_apply, ndStage_par _ nd_ne_none]; rfl)
    rcases nd_cases (Pl.pt.symm q) with eq | ⟨i, hi, c', eq⟩
    · have := hoff (by rw [eq]; simp only [ndStage]; omega)
      -- `this` makes the predicate `False` for every `x`; `hconst` closes it
      simp_all
    · by_cases hij : i = j + 1
      · subst hij
        refine Or.inl ?_
        have e2 : (fun x => Pl.pt (ndPar (lev (load U0' (nn (n' x)) (oo (o' x))))
            (nd hj c)) = q) =
            fun x => hostj (lev (load U0' (nn (n' x)) (oo (o' x)))) c = c' := by
          funext x
          rw [← Equiv.eq_symm_apply, eq]
          simp only [ndPar, nd, parN, dif_pos (show j + 1 ≤ J by omega)]
          simp
        rw [e2]
        exact hH j hjJ c c'
      · have := hoff (by rw [eq]; exact hij)
        -- `this` makes the predicate `False` for every `x`; `hconst` closes it
        simp_all
  · have e2 : (fun x => Pl.pt (ndPar (lev (load U0' (nn (n' x)) (oo (o' x))))
      (nd hj c)) = q) =
        fun _ => Pl.pt none = q := by
      funext x
      simp only [ndPar, nd, parN, dif_neg (show ¬ j + 1 ≤ J by omega)]
    rw [e2]
    exact hconst _

end Program

section Numbers

theorem lg_two {M : ℕ} (hM : 2 ≤ M) : 2 ≤ lg M := by
  unfold lg
  have := Nat.log_pos (b := 2) (by norm_num) hM
  omega

/-- A constant times a power is a higher power. -/
theorem const_mul_pow_le {L : ℕ} (hL : 2 ≤ L) {k e C : ℕ} (h : k + e ≤ C) : k * L ^ e ≤ L ^ C := by
  grw [← Nat.pow_le_pow_right (by omega) h, pow_add, ← Nat.pow_le_pow_left hL k,
    ← Nat.lt_two_pow_self]

/-- The constant in front of the bounds for loads. -/
def cKap (c : ℕ) : ℕ := 2 * c * (c * (c * (2 * c + 1) ^ 7 * c * (1 + 2 * c ^ 2)))

theorem kapB_tree {c m X M J N : ℕ} (hX : X ≤ c * M) (hm : m ≤ c * (J + 1) ^ 7) (hJ : J + 1 ≤ (2 * c + 1) * lg M) :
    2 * c * kapB c m X N ≤ cKap c * (lg M ^ 7 * M * (N + M ^ 2)) := by
  have h1 : N + 2 * X ^ 2 ≤ (1 + 2 * c ^ 2) * (N + M ^ 2) := by
    have : X ^ 2 ≤ (c * M) ^ 2 := Nat.pow_le_pow_left hX 2
    nlinarith
  unfold kapB
  calc 2 * c * (c * (m * X * (N + 2 * X ^ 2))) ≤
      2 * c * (c * (c * ((2 * c + 1) ^ 7 * lg M ^ 7) * (c * M) * ((1 + 2 * c ^ 2) * (N + M ^ 2)))) := by
        have := m_le hm hJ
        gcongr
    _ = _ := by unfold cKap; ring

end Numbers

section Lemmas

variable {F : Type} [CommRing F] {h b J m Uu AA A' N U1 ℓ c : ℕ} {T : Tower h b J}
  {R : Routes T m Uu} {ch : Fin AA ↪ T.X 0} {FL : FlagLaws F T} {Pl : Place T ch A'}

open Classical in
/-- The children of a node are few. -/
theorem card_treeChildren (n : Fin AA → Fin AA → Fin (N + 1)) (o : (sys R FL Pl).N → Fin U1)
    (q : Fin (AA + A')) :
    (univ.filter fun p => p ≠ Pl.pt none ∧ treePar R FL Pl n o p = q).card ≤
      (if q = Pl.pt none then Fintype.card (T.X J) else b) := by
  obtain ⟨ν, rfl⟩ := Pl.pt.surjective q
  have h1 : (univ.filter fun p => p ≠ Pl.pt none ∧ treePar R FL Pl n o p = Pl.pt ν).card ≤
      (univ.filter fun μ : Nd T => μ ≠ none ∧
        ndPar (lev (load N (nn n) (oo o))) μ = ν).card := by
    refine card_le_card_of_injOn Pl.pt.symm ?_ Pl.pt.symm.injective.injOn
    intro p hp
    obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 hp)
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun e => h1 ?_, Pl.pt.injective h2⟩)
    rw [← Equiv.apply_symm_apply Pl.pt p, e]
  by_cases hν : ν = none
  · subst hν
    rw [if_pos rfl]
    exact h1.trans (card_ndRoot _)
  · rw [if_neg fun e => hν (Pl.pt.injective e)]
    exact h1.trans (card_ndChildren _ hν)

open Classical in
/-- The loads at one node, with the gain `g` of the tower. -/
theorem tree_up_node (hH : THypR FL) {r g : ℕ} (hr : 2 ≤ r) (hbr : b ≤ 2 ^ r)
    (hg : g ^ r ≤ Fintype.card (T.X 0)) (n : Fin AA → Fin AA → Fin (N + 1))
    (o : (sys R FL Pl).N → Fin U1) (hb : b ≤ c) (hX : Fintype.card (T.X J) ≤ c)
    (p : Fin (AA + A')) :
    (treeUp R FL Pl n o p + ∑ q ∈ univ.filter (fun q => q ≠ Pl.pt none ∧ treePar R FL Pl n o q = p),
      treeUp R FL Pl n o q) * g ≤ (c + 1) * (h * kbar FL Uu AA N) := by
  have h1 : ∀ q, treeUp R FL Pl n o q * g ≤ h * kbar FL Uu AA N := fun q => by
    rcases nd_cases (Pl.pt.symm q) with e | ⟨j, hj, x, e⟩
    · simp [treeUp, e, onN]
    · simp only [treeUp, e, onN_nd]
      exact fb_mul_le hH hr hbr hg j hj x
  rw [add_mul, Finset.sum_mul, add_mul, one_mul, add_comm]
  refine Nat.add_le_add ((Finset.sum_le_sum fun q _ => h1 q).trans ?_) (h1 p)
  rw [Finset.sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  have := card_treeChildren n o p
  split_ifs at this <;> omega

/-- All loads. -/
theorem tree_up_total (hH : THypR FL) (n : Fin AA → Fin AA → Fin (N + 1))
    (o : (sys R FL Pl).N → Fin U1) :
    ∑ p, treeUp R FL Pl n o p ≤ 4 * (h * kbar FL Uu AA N) := by
  rw [← Equiv.sum_comp Pl.pt]
  simp only [treeUp, Equiv.symm_apply_apply]
  rw [Fintype.sum_option]
  simp only [onN, Nat.zero_add]
  rw [Fintype.sum_sigma, Fin.sum_univ_eq_sum_range
    (fun j => ∑ x : T.X j, fb (lev (load N (nn n) (oo o))) j x) (J + 1)]
  exact sum_fb_le hH

/-- The loads at a chamber and below its children are those at the party and its children. -/
theorem onN_le_up (n : Fin AA → Fin AA → Fin (N + 1)) (o : (sys R FL Pl).N → Fin U1) (P : Nd T) :
    onN (fun j x => 8 * fb (LfO N n o) j x + 3 * chF (LfO N n o) j x)
        (∑ e : T.Ed J, LfO N n o J e) P ≤
      8 * (treeUp R FL Pl n o (Pl.pt P) + ∑ q ∈ univ.filter (fun q => q ≠ Pl.pt none ∧
        treePar R FL Pl n o q = Pl.pt P), treeUp R FL Pl n o q) := by
  classical
  have kids : ∀ (j : ℕ) (hj : j ≤ J) (s : Finset (T.X j)),
      (∀ x ∈ s, parN (LfO N n o) j x = P) →
      ∑ x ∈ s, fb (LfO N n o) j x ≤ ∑ q ∈ univ.filter (fun q => q ≠ Pl.pt none ∧
        treePar R FL Pl n o q = Pl.pt P), treeUp R FL Pl n o q := by
    intro j hj s hs
    have e1 : ∀ x, treeUp R FL Pl n o (Pl.pt (nd hj x)) = fb (LfO N n o) j x := fun x => by
      simp only [treeUp, Equiv.symm_apply_apply, onN_nd]

    rw [← Finset.sum_congr rfl fun x _ => e1 x,
      ← Finset.sum_image (f := treeUp R FL Pl n o) (g := fun x => Pl.pt (nd hj x))
        (fun x _ x' _ e => nd_inj.1 (Pl.pt.injective e))]
    refine Finset.sum_le_sum_of_subset fun q hq => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hq
    refine mem_filter.2 ⟨mem_univ _, fun e => nd_ne_none (Pl.pt.injective e), ?_⟩
    simp only [treePar, Equiv.symm_apply_apply]
    exact congrArg Pl.pt (hs x hx)
  rcases nd_cases P with rfl | ⟨j, hj, x, rfl⟩
  · have h1 := kids J le_rfl univ fun x _ => by
      unfold parN
      rw [dif_neg (by omega)]
    have h2 := T.sum_bet (LfO N n o J)
    have h3 : ∑ x, fb (LfO N n o) J x = ∑ x, T.bet (LfO N n o J) x := rfl
    simp only [onN]
    omega
  · rw [onN_nd]
    have e1 : treeUp R FL Pl n o (Pl.pt (nd hj x)) = fb (LfO N n o) j x := by
      simp only [treeUp, Equiv.symm_apply_apply, onN_nd]

    rw [e1]
    rcases j with _ | j
    · simp only [chF]
      omega
    · have h1 : chF (LfO N n o) (j + 1) x ≤ _ :=
        le_trans (le_of_eq (by rw [chF, chs, Finset.sum_filter]))
          (kids j (by omega) (univ.filter fun y => hostj (LfO N n o) y = x)
            fun y hy => by
            unfold parN
            rw [dif_pos hj, (mem_filter.1 hy).2])
      omega

open Classical in
/-- **Paper: proof of Theorem thm:tree, Bounds.** The Lean form of "At no time does a node hold more than a constant times
the units that it has in the end ...": relays leave copies here, so what a node ever holds, zeros in slots included, is at
most a constant times the loads at it and its children, plus (1+8m)N at a given node (m bounds the words) and twice the
dead units at it. -/
theorem thm_tree_copies {n : Fin AA → Fin AA → Fin (N + 1)}
    (hv : ∀ a, ∑ c, ((n a c).1 + (n c a).1) ≤ N) {o : (sys R FL Pl).N → Fin U1}
    (hg : ∀ x, (Tow.plan R FL Pl N N U1).good n o x) {Sm : ℕ} (hSm : ∀ d, Fintype.card (FL.L d).Sl ≤ Sm)
    (p : Fin (AA + A')) :
    ((Plan.seenAt n o (Fintype.card (Mv R ch FL))).filter
        (Holds (hold0 (sys R FL Pl).np) (hold1 (sys R FL Pl).np) p)).card +
        ∑ r' ∈ univ.filter (fun r' : (sys R FL Pl).R => (sys R FL Pl).rp r' = p),
          (1 + Fintype.card (((sys R FL Pl).kind r'.1).SlAt r'.2)) * (Tow.plan R FL Pl N N U1).num n o r'.1 ≤
      (4 + (2 * Fintype.card T.Nr * FL.G₁ + 1 + Sm) * Fintype.card FL.Di) * 8 * (treeUp R FL Pl n o p +
          ∑ q ∈ univ.filter (fun q => q ≠ Pl.pt none ∧ treePar R FL Pl n o q = p),
            treeUp R FL Pl n o q) +
        (if (p : ℕ) < AA then (1 + 8 * m) * N else 0) +
        2 * ((deadU N o).filter
          (Holds (hold0 (sys R FL Pl).np) (hold1 (sys R FL Pl).np) p)).card := by
  have hgd : ∀ mv, GoodMv N (nn n) (oo o) mv := fun mv => by
    have h1 : GoodMv N (nn n) (oo o) (eE R FL ((eE R FL).symm mv)) := hg ((eE R FL).symm mv)
    rwa [Equiv.apply_symm_apply] at h1
  obtain ⟨P, rfl⟩ := Pl.pt.surjective p
  have h0 := held_node_le
    hgd hSm (ℓf := N) P (fun a _ => hv a)
  have h2 : isB ch P * (N + 8 * m * N) ≤ if ((Pl.pt P : Fin (AA + A')) : ℕ) < AA then (1 + 8 * m) * N else 0 := by
    unfold isB
    split_ifs with e1 e2 e2
    · exact le_of_eq (by ring)
    · obtain ⟨a, rfl⟩ := e1
      exact absurd (by rw [Pl.pt_base]; exact a.2) e2
    · simp
    · simp
  have h3 : chanN R FL Pl (Pl.pt P) ≤
      2 * ((deadU N o).filter
        (Holds (hold0 (sys R FL Pl).np) (hold1 (sys R FL Pl).np) (Pl.pt P))).card := by
    unfold deadU chanN
    rw [Finset.filter_image, card_image_of_injective _ (fun ν ν' e => (Uid.new.inj e).1), card_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ => ?_
    rw [Fintype.sum_bool]
    by_cases e : Holds (hold0 (sys R FL Pl).np) (hold1 (sys R FL Pl).np) (Pl.pt P)
        (Uid.new ν (o ν) : Un R FL Pl N U1)
    · rw [if_pos e]
      split_ifs <;> omega
    · rw [if_neg e, if_neg fun h => e (Or.inr h.symm), if_neg fun h => e (Or.inl h.symm)]
      exact Nat.zero_le _
  have h4 := onN_le_up n o P
  rw [Finset.sum_filter]
  refine le_trans h0 ?_
  calc _ ≤ _ + _ + _ := Nat.add_le_add (Nat.add_le_add h2 h3) (Nat.mul_le_mul_left _ h4)
    _ = _ := by ring

open Classical in
/-- The network is the sum of the networks on trees. Here the network is any family `init` of
initial tables, one for every node, such that `init a` depends only on the contents of the given
units and is zero unless every given unit at `a` has a content. The value of the starting
position with the product of these tables is the sum, over good outcomes `o` and over the
contents of the units that are current at the end and cut by the grouping `grp o` of the nodes,
of the product of the values of the groups. -/
theorem tree_value (hH : THypR FL) (hℓ : 1 ≤ ℓ) {cap : ℕ} (hcap : capN FL N Uu AA N ≤ cap)
    (hlen : ∀ d, (FL.L d).Le c ∧ (FL.L d).lam ≤ c) (hc : 1 ≤ c) (hU1 : U1 = cap * (c + c) + 1)
    {n : Fin AA → Fin AA → Fin (N + 1)} {num : ℕ}
    (init : Fin (AA + A') → (Uid AA N (sys R FL Pl).N U1 → UW ℓ) → F)
    (hcongr : ∀ a {y y'}, (∀ b d k, y (.init b d k) = y' (.init b d k)) → init a y = init a y')
    (hne : ∀ a y, init a y ≠ 0 → ∀ id ∈ seen0 (N := (sys R FL Pl).N) (U1 := U1) n,
      Holds (hold0 (sys R FL Pl).np) (hold1 (sys R FL Pl).np) a id → y id ≠ none)
    (grp : ((sys R FL Pl).N → Fin U1) → Fin (AA + A') → Fin num) :
    posVal (hold0 (sys R FL Pl).np) (hold1 (sys R FL Pl).np) (none : UW ℓ)
        (seen0 (N := (sys R FL Pl).N) (U1 := U1) n) (seen0 n) (fun y => ∏ p, init p (y p)) =
      ∑ o : (sys R FL Pl).N → Fin U1, if ∀ x, (Tow.plan R FL Pl N N U1).good n o x then
        ∑ w ∈ Common (none : UW ℓ) (cutUnits (hold0 (sys R FL Pl).np) (hold1 (sys R FL Pl).np)
          (grp o) ((Tow.plan R FL Pl N N U1).cur n o (Fintype.card (Mv R ch FL)))), ∏ g,
          groupVal (hold0 (sys R FL Pl).np) (hold1 (sys R FL Pl).np) none
            (Plan.seenAt n o (Fintype.card (Mv R ch FL)))
            ((Tow.plan R FL Pl N N U1).cur n o (Fintype.card (Mv R ch FL))) (grp o)
            (fun a => partyTab (Tow.plan R FL Pl N N U1) n o (init a) a) g w
      else 0 := by
  have hok : (Tow.plan R FL Pl N N U1).Ok (capN FL N Uu AA N) := plan_ok_cap hH
  have hgood : ∀ n o x, (Tow.plan R FL Pl N N U1).Poss n o ℓ x →
      (Tow.plan R FL Pl N N U1).good n o x := fun n o x => thm_tree_poss_good hℓ n o x
  have hkl : ∀ x, ((sys R FL Pl).kind x).Le c ∧ ((sys R FL Pl).kind x).lam ≤ c := by
    intro x
    change (kindM FL (eE R FL x)).Le c ∧ (kindM FL (eE R FL x)).lam ≤ c
    rcases eE R FL x with y | l
    · exact ⟨⟨fun _ _ => hc⟩, Nat.zero_le _⟩
    · exact hlen _
  have hU1' : ∀ x, capN FL N Uu AA N * (c + ((sys R FL Pl).kind x).lam) + 1 ≤ U1 := by
    intro x
    rw [hU1]
    exact Nat.add_le_add_right (Nat.mul_le_mul hcap (Nat.add_le_add_left (hkl x).2 c)) 1
  rw [Paper.thm_tree_moves hok hℓ hgood (m := fun _ => c) (fun x => (hkl x).1) (by omega) hU1' n
    init (fun a _ _ h => hcongr a h) hne]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases hg : ∀ x, (Tow.plan R FL Pl N N U1).good n o x
  · rw [if_pos hg, if_pos hg, posVal_groups _ _ _ _ _ (grp o)]
  · rw [if_neg hg, if_neg hg]

end Lemmas

section Towers

/-- More generous routes. -/
def _root_.Nc.Tow.Routes.mono {h b J m Uu m' Uu' : ℕ} {T : Tower h b J} (R : Routes T m Uu)
    (hm : m ≤ m')
    (hU : Uu ≤ Uu') : Routes T m' Uu' where
  rt := R.rt
  walk := R.walk
  len c c' := (R.len c c').trans hm
  use e := (R.use e).trans hU

/-- "Take the least n ≥ 1 with M ≤ |G_n|; so |G_n| = O(M)": towers of all sizes from the
tower construction, whose sizes, bottom and words of bounded length give the size, the bottom and the routes. -/
theorem tree_towers {A : Type} [CommRing A] {h : ℕ} [NeZero h]
    (VL : VLaws A (cNear (h := h)) (dNear (h := h)) (2 ^ ee h)) (h3 : 3 ≤ h)
    (hgain : 4 * (1 + 8 * VL.C₁) ≤ h) :
    ∃ c, ∀ y, 1 ≤ y → ∃ (J m Uu : ℕ) (T : Tower h (2 ^ ee h) J) (_ : Routes T m Uu)
      (FL : FlagLaws A T),
      TCst FL ((univ : Finset VL.Di).toList.map VL.L) c (ee h) ∧
      y ≤ Fintype.card (T.X 0) ∧ Fintype.card (T.X 0) ≤ c * y ∧ 1 ≤ m ∧ m ≤ c * (J + 1) ^ 7 ∧
      Uu ≤ 2 * Fintype.card (T.X 0) * m := by
  classical
  have h2 : 2 ≤ h := by omega
  obtain ⟨C, hC⟩ := Nc.Tower.exists_diam h h2 h3
  have hee2 : 2 ≤ ee h := by
    unfold Nc.Tower.ee
    have : 3 * 2 ≤ h * (h - 1) := Nat.mul_le_mul h3 (by omega)
    omega
  have heeh : ee h ≤ h ^ 2 - 1 := by
    unfold Nc.Tower.ee
    have h4 : h * (h - 1) ≤ h * h := Nat.mul_le_mul_left _ (by omega)
    have h5 : h ^ 2 = h * h := by ring
    have h6 : 9 ≤ h * h := Nat.mul_le_mul h3 h3
    omega
  let S : ℕ := Nat.card (SL2 h)
  let g : ℕ → ℕ := fun n => Nat.card (Nc.Tower.G h n)
  have hg0 : ∀ n, g (n + 1) = g n * 2 ^ (h ^ 2 - 1) := fun n => Nc.Tower.card_G_succ
  have hg1 : ∀ n, 0 < g n := fun n => Nat.card_pos
  have hS : 0 < S := Nat.card_pos
  obtain ⟨c, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15⟩ : ∃ c : ℕ, h ≤ c ∧ 2 ^ ee h ≤ c ∧ 3 ≤ c ∧
      Fintype.card (NN h) ≤ c ∧ VL.G₁ ≤ c ∧ Fintype.card VL.Di ≤ c ∧ Fintype.card (Sym2 (U h)) ≤ c ∧
      ∑ d, Fintype.card (VL.L d).Sl ≤ c ∧ ∑ d, ∑ i, ∑ ν, (VL.L d).len i ν ≤ c ∧ ∑ d, (VL.L d).lam ≤ c ∧
      2 * h + 4 * VL.C₁ * VL.a₁ ≤ c ∧ S * 2 ^ ee h ≤ c ∧ g 0 ≤ c ∧ 2 ^ (h ^ 2 - 1) ≤ c ∧
      C + 1 ≤ c := by
    let l : List ℕ := [h, 2 ^ ee h, 3, Fintype.card (NN h), VL.G₁, Fintype.card VL.Di, Fintype.card (Sym2 (U h)),
      ∑ d, Fintype.card (VL.L d).Sl, ∑ d, ∑ i, ∑ ν, (VL.L d).len i ν, ∑ d, (VL.L d).lam,
      2 * h + 4 * VL.C₁ * VL.a₁, S * 2 ^ ee h, g 0, 2 ^ (h ^ 2 - 1), C + 1]
    have hl : ∀ a ∈ l, a ≤ l.sum := fun a ha => List.single_le_sum (fun _ _ => Nat.zero_le _) a ha
    refine ⟨l.sum, hl _ ?_, hl _ ?_, hl _ ?_, hl _ ?_, hl _ ?_, hl _ ?_, hl _ ?_, hl _ ?_, hl _ ?_, hl _ ?_, hl _ ?_,
      hl _ ?_, hl _ ?_, hl _ ?_, hl _ ?_⟩ <;> simp only [l, List.mem_cons, true_or, or_true]
  refine ⟨c, fun y hy => ?_⟩
  -- the least size
  have hg2 : ∀ n, 2 ^ n ≤ g n := by
    intro n
    induction n with
    | zero => exact hg1 0
    | succ n ih =>
      rw [hg0, pow_succ]
      exact Nat.mul_le_mul ih (Nat.le_self_pow (by omega) 2)
  have hex : ∃ n, y ≤ g n := ⟨y, (Nat.lt_two_pow_self).le.trans (hg2 y)⟩
  let n := Nat.find hex
  have hn1 : y ≤ g n := Nat.find_spec hex
  have hn2 : g n ≤ c * y := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0]
      exact k13.trans (Nat.le_mul_of_pos_right _ hy)
    · obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have h4 : ¬ y ≤ g k := Nat.find_min hex (by
        show k < n
        omega)
      rw [hk, hg0, mul_comm c y]
      exact Nat.mul_le_mul (by omega) k14
  have hnJ : n ≤ JJ h n := by
    unfold Nc.Tower.JJ
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    exact Nat.mul_le_mul_right _ heeh
  obtain ⟨R⟩ := Nc.Tower.exists_routes h2 (hC n)
  have hX0' : Fintype.card (XX h n 0) = g n := by
    simpa [g, Nat.card_eq_fintype_card] using Nc.Tower.card_XX (h := h) (n := n) (Nat.zero_le _)
  have hX0 : Fintype.card ((tower h n h2).X 0) = g n := hX0'
  have hXJ0 : 0 < Fintype.card ((tower h n h2).X (JJ h n)) :=
    Fintype.card_pos_iff.2 ⟨((QuotientGroup.mk 1 : XX h n (JJ h n)))⟩
  refine ⟨JJ h n, (C + 1) * (n + 1) ^ 7, 2 * Fintype.card ((tower h n h2).X 0) * ((C + 1) * (n + 1) ^ 7),
    tower h n h2, R.mono (Nat.mul_le_mul_right _ (by omega)) ?_, VL, ?_, ?_, ?_, ?_, ?_, le_rfl⟩
  · rw [hX0, hX0', ← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  · have hlaw : ∀ d : VL.Di, VL.L d ∈ (univ : Finset VL.Di).toList.map VL.L := fun d =>
      List.mem_map.2 ⟨d, Finset.mem_toList.2 (mem_univ d), rfl⟩
    refine ⟨⟨hgain, (Nat.pow_le_pow_right two_pos hee2).trans' (by norm_num)⟩, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, hXJ0, k11, hee2, le_rfl, hlaw, ?_⟩
    · exact k1
    · exact k2
    · refine (Fintype.card_congr (Equiv.refl _)).le.trans (?_ : Fintype.card (NN h) ≤ c)
      exact k4
    · exact k5
    · refine (Fintype.card_congr (Equiv.refl _)).le.trans (?_ : Fintype.card VL.Di ≤ c)
      exact k6
    · refine (Fintype.card_congr (Equiv.refl _)).le.trans (?_ : Fintype.card (Sym2 (U h)) ≤ c)
      exact k7
    · intro d
      have h4 : Fintype.card (VL.L d).Sl ≤ ∑ d, Fintype.card (VL.L d).Sl :=
        Finset.single_le_sum (f := fun d => Fintype.card (VL.L d).Sl) (fun _ _ => Nat.zero_le _) (mem_univ d)
      exact h4.trans k8
    · exact (Nc.Tower.card_XJ h n h2).le.trans k12
    · intro L hL
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 hL
      refine ⟨⟨fun i ν => ?_⟩, ?_⟩
      · have h4 : (VL.L d).len i ν ≤ ∑ ν, (VL.L d).len i ν :=
          Finset.single_le_sum (f := fun ν => (VL.L d).len i ν) (fun _ _ => Nat.zero_le _) (mem_univ ν)
        have h5 : ∑ ν, (VL.L d).len i ν ≤ ∑ i, ∑ ν, (VL.L d).len i ν :=
          Finset.single_le_sum (f := fun i => ∑ ν, (VL.L d).len i ν) (fun _ _ => Nat.zero_le _) (mem_univ i)
        have h6 : ∑ i, ∑ ν, (VL.L d).len i ν ≤ ∑ d, ∑ i, ∑ ν, (VL.L d).len i ν :=
          Finset.single_le_sum (f := fun d => ∑ i, ∑ ν, (VL.L d).len i ν) (fun _ _ => Nat.zero_le _) (mem_univ d)
        exact h4.trans (h5.trans (h6.trans k9))
      · have h4 : (VL.L d).lam ≤ ∑ d, (VL.L d).lam :=
          Finset.single_le_sum (f := fun d => (VL.L d).lam) (fun _ _ => Nat.zero_le _) (mem_univ d)
        exact h4.trans k10
  · rw [hX0]; exact hn1
  · rw [hX0]; exact hn2
  · exact Nat.mul_pos (by omega) (by positivity)
  · exact Nat.mul_le_mul k15 (Nat.pow_le_pow_left (by omega) 7)

end Towers

end Paper
