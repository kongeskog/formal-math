/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import NS1.Deal

/-!
# The interpreter of steps and templates
-/

set_option linter.unusedSectionVars false

namespace NS1

open _root_.NS1.Tree Nc.Grp

variable {A : Type} [CommRing A] {θ : List Bool → A}

/-- The values of a trie. -/
def gets (W : Tree) : List Bool → Tree := fun p => tget p W

theorem gets_nil : gets .nil = fun _ => .nil := funext tget_nil

theorem gets_tset (W : Tree) (p : List Bool) (v : Tree) :
    gets (tset p v W) = Function.update (gets W) p v :=
  funext ((show RepW W (gets W) from fun _ => rfl).set p v)

theorem gets_assign (W o : Tree) : gets (assignT W o) = assignS (gets W) o :=
  funext ((show RepW W (gets W) from fun _ => rfl).assign o)

theorem size_tget_le : ∀ (p : List Bool) (t : Tree), (tget p t).size ≤ t.size
  | [], t => size_hd_le t
  | true :: p, t => (size_tget_le p _).trans ((size_tl_le _).trans (size_tl_le t))
  | false :: p, t => (size_tget_le p _).trans ((size_hd_le _).trans (size_tl_le t))

theorem len_le_size : ∀ t : Tree, t.len ≤ t.size
  | .nil => Nat.zero_le _
  | .cons _ b => by have := len_le_size b; simp only [len, size]; omega

/-- Choosing and making the assignments of an option costs no more than the options are large. -/
theorem sum_opts_le : ∀ t : Tree,
    20 * t.toList.length +
      (t.toList.map fun o => (o.toList.map fun y => 60 * y.hd.len + 80).sum).sum ≤ 100 * t.size
  | .nil => Nat.zero_le _
  | .cons o t => by
    have h : ∀ o : Tree, (o.toList.map fun y => 60 * y.hd.len + 80).sum ≤ 80 * o.size := fun o => by
      induction o with
      | nil => exact Nat.zero_le _
      | cons y o _ ih =>
        have := (len_le_size y.hd).trans (size_hd_le y)
        simp only [toList, List.map_cons, List.sum_cons, size]
        omega
    have := h o
    have := sum_opts_le t
    simp only [toList, List.map_cons, List.sum_cons, List.length_cons, size]
    omega

/-- Read a value, stopping where the trie ends. The argument is `(this program, (path, trie))`. -/
def getT : Fm := .ite (.tl (.tl .id))
  (.ite (.hd (.tl .id))
    (.ite (.hd (.hd (.tl .id)))
      (.run (.hd .id) (.cons (.hd .id) (.cons (.tl (.hd (.tl .id))) (.tl (.tl (.tl (.tl .id)))))))
      (.run (.hd .id) (.cons (.hd .id) (.cons (.tl (.hd (.tl .id))) (.hd (.tl (.tl (.tl .id))))))))
    (.hd (.tl (.tl .id))))
  (.tl (.tl .id))

theorem getT_gives (p t : Tree) :
    Gives θ getT (.cons getT.code (.cons p t)) (tget p.path t) (30 * t.size) := by
  induction p generalizing t with
  | nil =>
    cases t with
    | nil => exact ((Gives.id _).tl.tl.ite_false (Gives.id _).tl.tl).mono (by simp [size])
    | cons v w =>
      exact ((Gives.id _).tl.tl.ite_true (by simp)
        ((Gives.id _).tl.hd.ite_false (Gives.id _).tl.tl.hd)).mono (by simp only [size]; omega)
  | cons a p _ ih =>
    cases t with
    | nil =>
      rw [tget_nil]
      exact ((Gives.id _).tl.tl.ite_false (Gives.id _).tl.tl).mono (by simp [size])
    | cons v w =>
      have h1 := size_hd_le w
      have h2 := size_tl_le w
      by_cases ha : a = .nil
      · subst ha
        refine Does.mono (Gives.ite_true (Gives.id _).tl.tl (by simp)
          (Gives.ite_true (Gives.id _).tl.hd (by simp)
          (Gives.ite_false (Gives.id _).tl.hd.hd (Does.self
            ((Gives.id _).hd.cons ((Gives.id _).tl.hd.tl.cons (Gives.id _).tl.tl.tl.hd))
            (ih _))))) ?_
        simp only [size, tl_cons]; omega
      · have e : tget (Tree.cons a p).path (.cons v w) = tget p.path w.tl := by
          simp [path, ha, tget]
        rw [e]
        refine Does.mono (Gives.ite_true (Gives.id _).tl.tl (by simp)
          (Gives.ite_true (Gives.id _).tl.hd (by simp)
          (Gives.ite_true (Gives.id _).tl.hd.hd (by simpa using ha) (Does.self
            ((Gives.id _).hd.cons ((Gives.id _).tl.hd.tl.cons (Gives.id _).tl.tl.tl.tl))
            (ih _))))) ?_
        simp only [size, tl_cons]; omega

/-- Read a value of a table: `p` gives the path, `t` the table. -/
def getTF (p t : Fm) : Fm := app getT.code (.cons (.quote getT.code) (.cons p t))

theorem getTF_gives {pf tf : Fm} {x p t : Tree} {cp ct : ℕ} (hp : Gives θ pf x p cp)
    (ht : Gives θ tf x t ct) :
    Gives θ (getTF pf tf) x (tget p.path t) (cp + ct + 30 * t.size + 10) :=
  (Gives.lett (Gives.cons (Gives.quote _ _) (Gives.cons hp ht)) (getT_gives p t)).mono (by omega)

/-- Steps. -/
inductive DStep where
  /-- choose an option (a list of assignments) from `opts` -/
  | pick (opts : Tree)
  /-- `dst := φ (value of p, value of q)` -/
  | op (p q dst : List Bool) (φ : Tree)
  /-- if the value of `p` equals `t`: guess a bit list for `dst` -/
  | bits (p : List Bool) (t : Tree) (dst : List Bool)
  /-- reject unless the value of `p` equals `t` -/
  | check (p : List Bool) (t : Tree)

namespace DStep

/-- As a tree. -/
def tree : DStep → Tree
  | pick opts => .cons (num 0) opts
  | op p q dst φ => .cons (num 1) (.cons (ofBits p) (.cons (ofBits q) (.cons (ofBits dst) φ)))
  | bits p t dst => .cons (num 2) (.cons (ofBits p) (.cons t (ofBits dst)))
  | check p t => .cons (num 3) (.cons (ofBits p) t)

/-- The states after the step; `m` is the length of guessed bit lists. -/
def exec (m : ℕ) : DStep → (List Bool → Tree) → List (List Bool → Tree)
  | pick opts, σ => opts.toList.map fun o => assignS σ o
  | op p q dst φ, σ => [Function.update σ dst (tget (σ q).path (tget (σ p).path φ))]
  | bits p t dst, σ =>
    if σ p = t then (allBits m).map fun u => Function.update σ dst (ofBits u.reverse) else [σ]
  | check p t, σ => if σ p = t then [σ] else []

/-- A bound for the cost. `mb`: the number of digits of `m`. -/
def cost (m mb : ℕ) : DStep → (List Bool → Tree) → ℕ
  | pick opts, _ => 130 * opts.size + 150
  | op p q dst φ, _ => 30 * p.length + 30 * q.length + 60 * dst.length + 60 * φ.size + 200
  | bits p t dst, σ => 30 * p.length + 60 * t.size + 60 * dst.length +
      (if σ p = t then (m + 1) * (60 * mb + 100) else 0) + 200
  | check p t, _ => 30 * p.length + 60 * t.size + 150

/-- A step that guesses no bits costs no more than it is large, whatever the state. -/
theorem cost_le {st : DStep} (h : ∀ p t dst, st ≠ bits p t dst) (m mb : ℕ) (σ : List Bool → Tree) :
    st.cost m mb σ ≤ 130 * st.tree.size + 200 := by
  cases st with
  | bits p t dst => exact absurd rfl (h p t dst)
  | pick opts => simp only [cost, tree, size, num]; omega
  | op p q dst φ =>
    have := len_ofBits p ▸ len_le_size (ofBits p)
    have := len_ofBits q ▸ len_le_size (ofBits q)
    have := len_ofBits dst ▸ len_le_size (ofBits dst)
    simp only [cost, tree, size, num]; omega
  | check p t =>
    have := len_ofBits p ▸ len_le_size (ofBits p)
    simp only [cost, tree, size, num]; omega

theorem tree_inj {st st' : DStep} (h : st.tree = st'.tree) : st = st' := by
  have hob : ∀ {a b : List Bool}, ofBits a = ofBits b → a = b := fun {a b} h => by
    rw [← path_ofBits a, h, path_ofBits b]
  cases st <;> cases st' <;> simp [tree, num] at h
  · rw [h]
  · obtain ⟨h1, h2, h3, h4⟩ := h
    rw [hob h1, hob h2, hob h3, h4]
  · obtain ⟨h1, h2, h3⟩ := h
    rw [hob h1, h2, hob h3]
  · obtain ⟨h1, h2⟩ := h
    rw [hob h1, h2]

end DStep

/-- The program of a step; the argument is `(step, trie)`; `n` is the length of guessed bit lists,
in binary. -/
def dstepF (n : List Bool) : Fm := .ite (.hd (.hd .id))
  (.ite (.tl (.hd (.hd .id)))
    (.ite (.tl (.tl (.hd (.hd .id))))
      -- check
      (.ite (eqF (.tl (.tl (.hd .id))) (getF (.hd (.tl (.hd .id))) (.tl .id))) (.tl .id) .fail)
      -- bits
      (.ite (eqF (.hd (.tl (.tl (.hd .id)))) (getF (.hd (.tl (.hd .id))) (.tl .id)))
        (lett (.cons .id (bitsF n))
          (setF (.tl (.tl (.tl (.hd (.hd .id))))) (.tl .id) (.tl (.hd .id))))
        (.tl .id)))
    -- op
    (setF (.hd (.tl (.tl (.tl (.hd .id)))))
      (getTF (getF (.hd (.tl (.tl (.hd .id)))) (.tl .id))
        (getTF (getF (.hd (.tl (.hd .id))) (.tl .id)) (.tl (.tl (.tl (.tl (.hd .id)))))))
      (.tl .id)))
  -- pick
  (lett (.cons .id (pickF (.tl (.hd .id)))) (assignF (.tl .id) (.tl (.hd .id))))

theorem dstepF_does (n : List Bool) (st : DStep) (W : Tree) : ∃ Q,
    Does θ (dstepF n) (.cons st.tree W) Q (st.cost (KT.val n) n.length (gets W)) ∧
    (∀ q ∈ Q, gets q.2 ∈ st.exec (KT.val n) (gets W)) ∧
    ∀ Φ : (List Bool → Tree) → A,
      wsum Q (fun o => Φ (gets o)) = ((st.exec (KT.val n) (gets W)).map Φ).sum := by
  cases st with
  | check p t =>
    have hg : Gives θ (getF (.hd (.tl (.hd .id))) (.tl .id))
        (.cons (DStep.check p t).tree W) (tget p W) (4 + 2 + 30 * p.length + 20) := by
      have := getF_gives (Gives.id (θ := θ) (.cons (DStep.check p t).tree W)).hd.tl.hd
        (Gives.id _).tl
      simp only [DStep.tree, hd_cons, tl_cons, path_ofBits, len_ofBits] at this ⊢
      exact this
    have he := eqF_gives (Gives.id (θ := θ) (.cons (DStep.check p t).tree W)).hd.tl.tl hg
    rw [show (Tree.cons (DStep.check p t).tree W).hd.tl.tl = t from rfl] at he
    by_cases h : tget p W = t
    · have hb : bit (decide (t = tget p W)) ≠ .nil := by simp [h, bit, one]
      refine ⟨[(1, W)], ((Does.ite_true (Gives.id _).hd.hd (by simp [DStep.tree, num])
        (Does.ite_true (Gives.id _).hd.hd.tl (by simp [DStep.tree, num])
        (Does.ite_true (Gives.id _).hd.hd.tl.tl (by simp [DStep.tree, num])
        (Does.ite_true he hb (Gives.id _).tl))))).mono (by simp only [DStep.cost]; omega),
        fun q hq => by rw [List.mem_singleton] at hq; subst hq; simp [DStep.exec, gets, h],
        fun Φ => by simp [DStep.exec, gets, h]⟩
    · have hb : bit (decide (t = tget p W)) = .nil := by simp [Ne.symm h, bit]
      rw [hb] at he
      refine ⟨[], ((Does.ite_true (Gives.id _).hd.hd (by simp [DStep.tree, num])
        (Does.ite_true (Gives.id _).hd.hd.tl (by simp [DStep.tree, num])
        (Does.ite_true (Gives.id _).hd.hd.tl.tl (by simp [DStep.tree, num])
        (Does.ite_false he (Does.fail _)))))).mono (by simp only [DStep.cost]; omega),
        by simp, fun Φ => by simp [DStep.exec, gets, h]⟩
  | bits p t dst =>
    have hg : Gives θ (getF (.hd (.tl (.hd .id))) (.tl .id))
        (.cons (DStep.bits p t dst).tree W) (tget p W) (4 + 2 + 30 * p.length + 20) := by
      have := getF_gives (Gives.id (θ := θ) (.cons (DStep.bits p t dst).tree W)).hd.tl.hd
        (Gives.id _).tl
      simp only [DStep.tree, hd_cons, tl_cons, path_ofBits, len_ofBits] at this ⊢
      exact this
    have he := eqF_gives (Gives.id (θ := θ) (.cons (DStep.bits p t dst).tree W)).hd.tl.tl.hd hg
    rw [show (Tree.cons (DStep.bits p t dst).tree W).hd.tl.tl.hd = t from rfl] at he
    by_cases h : tget p W = t
    · have hb : bit (decide (t = tget p W)) ≠ .nil := by simp [h, bit, one]
      obtain ⟨Q, d, h1, h2⟩ := bitsF_does (θ := θ) n (.cons (DStep.bits p t dst).tree W)
      have hs : ∀ q ∈ Q, Does θ (setF (.tl (.tl (.tl (.hd (.hd .id))))) (.tl .id) (.tl (.hd .id)))
          (.cons (.cons (DStep.bits p t dst).tree W) q.2) [(1, tset dst q.2 W)]
          (6 + 2 + 3 + 60 * dst.length + 30) := fun q _ => by
        have := setF_gives (Gives.id (θ := θ) (.cons (.cons (DStep.bits p t dst).tree W)
          q.2)).hd.hd.tl.tl.tl (Gives.id _).tl (Gives.id _).hd.tl
        simp only [DStep.tree, hd_cons, tl_cons, path_ofBits, len_ofBits] at this ⊢
        exact this
      refine ⟨_, ((Does.ite_true (Gives.id _).hd.hd (by simp [DStep.tree, num])
        (Does.ite_true (Gives.id _).hd.hd.tl (by simp [DStep.tree, num])
        (Does.ite_false (Gives.id _).hd.hd.tl.tl
        (Does.ite_true he hb (Does.letk (R := fun o => [(1, tset dst o W)]) d hs)))))).mono
        (by simp only [DStep.cost, gets, h, if_true]; omega), fun q hq => ?_, fun Φ => ?_⟩
      · obtain ⟨q1, hq1, r, hr, e, -⟩ := mem_bindW hq
        rw [List.mem_singleton] at hr; subst hr
        obtain ⟨u, hu, hu'⟩ := h1 q1 hq1
        rw [e, gets_tset, hu']
        simp only [DStep.exec, gets, h, if_true]
        exact List.mem_map.2 ⟨u, hu, rfl⟩
      · rw [wsum_bindW]
        simp only [wsum_cons, wsum_nil, one_mul, add_zero, gets_tset]
        rw [h2 fun o => Φ (Function.update (gets W) dst o)]
        simp [DStep.exec, gets, h, Function.comp_def]
    · have hb : bit (decide (t = tget p W)) = .nil := by simp [Ne.symm h, bit]
      rw [hb] at he
      refine ⟨[(1, W)], ((Does.ite_true (Gives.id _).hd.hd (by simp [DStep.tree, num])
        (Does.ite_true (Gives.id _).hd.hd.tl (by simp [DStep.tree, num])
        (Does.ite_false (Gives.id _).hd.hd.tl.tl (Does.ite_false he (Gives.id _).tl))))).mono
        (by simp only [DStep.cost, gets, h, if_false]; omega),
        fun q hq => by rw [List.mem_singleton] at hq; subst hq; simp [DStep.exec, gets, h],
        fun Φ => by simp [DStep.exec, gets, h]⟩
  | op p q dst φ =>
    have hp : Gives θ (getF (.hd (.tl (.hd .id))) (.tl .id))
        (.cons (DStep.op p q dst φ).tree W) (tget p W) (4 + 2 + 30 * p.length + 20) := by
      have := getF_gives (Gives.id (θ := θ) (.cons (DStep.op p q dst φ).tree W)).hd.tl.hd
        (Gives.id _).tl
      simp only [DStep.tree, hd_cons, tl_cons, path_ofBits, len_ofBits] at this ⊢
      exact this
    have hq : Gives θ (getF (.hd (.tl (.tl (.hd .id)))) (.tl .id))
        (.cons (DStep.op p q dst φ).tree W) (tget q W) (5 + 2 + 30 * q.length + 20) := by
      have := getF_gives (Gives.id (θ := θ) (.cons (DStep.op p q dst φ).tree W)).hd.tl.tl.hd
        (Gives.id _).tl
      simp only [DStep.tree, hd_cons, tl_cons, path_ofBits, len_ofBits] at this ⊢
      exact this
    have hφ := getTF_gives hq
      (getTF_gives hp (Gives.id (θ := θ) (.cons (DStep.op p q dst φ).tree W)).hd.tl.tl.tl.tl)
    have hs := setF_gives (Gives.id (θ := θ) (.cons (DStep.op p q dst φ).tree W)).hd.tl.tl.tl.hd
      hφ (Gives.id _).tl
    simp only [DStep.tree, hd_cons, tl_cons, path_ofBits, len_ofBits] at hs
    refine ⟨[(1, tset dst (tget (tget q W).path (tget (tget p W).path φ)) W)],
      (Does.ite_true (Gives.id _).hd.hd (by simp [num])
        (Does.ite_false (Gives.id _).hd.hd.tl hs)).mono ?_,
      fun r hr => by rw [List.mem_singleton] at hr; subst hr; simp [DStep.exec, gets_tset, gets],
      fun Φ => by simp [DStep.exec, gets_tset, gets]⟩
    have := size_tget_le (tget p W).path φ
    simp only [DStep.cost]; omega
  | pick opts =>
    have hl : Gives θ (.tl (.hd .id)) (.cons (DStep.pick opts).tree W) (listT opts.toList) 3 := by
      rw [listT_toList]
      exact (Gives.id (θ := θ) (.cons (DStep.pick opts).tree W)).hd.tl
    have hpk := pickF_does hl
    have hs : ∀ q ∈ opts.toList.map fun x => ((1 : A), x),
        Does θ (assignF (.tl .id) (.tl (.hd .id))) (.cons (.cons (DStep.pick opts).tree W) q.2)
          [(1, assignT W q.2)]
          (2 + 3 + (opts.toList.map fun o => (o.toList.map fun y => 60 * y.hd.len + 80).sum).sum +
            20) := fun q hq => by
      obtain ⟨o, ho', rfl⟩ := List.mem_map.1 hq
      refine (assignF_gives (Gives.id _).tl (Gives.id _).hd.tl).mono ?_
      have := List.single_le_sum (l := opts.toList.map fun o =>
        (o.toList.map fun y => 60 * y.hd.len + 80).sum)
        (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨o, ho', rfl⟩)
      simp only [tl_cons]; omega
    refine ⟨_, (Does.ite_false (Gives.id _).hd.hd
      (Does.letk (R := fun o => [(1, assignT W o)]) hpk hs)).mono ?_, fun r hr => ?_, fun Φ => ?_⟩
    · have h1 := sum_opts_le opts
      simp only [DStep.cost]; omega
    · obtain ⟨q1, hq1, r', hr', e, -⟩ := mem_bindW hr
      rw [List.mem_singleton] at hr'; subst hr'
      obtain ⟨o, ho', rfl⟩ := List.mem_map.1 hq1
      rw [e, gets_assign]
      exact List.mem_map.2 ⟨o, ho', rfl⟩
    · rw [wsum_bindW]
      simp only [wsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero,
        gets_assign, DStep.exec, List.map_map, Function.comp_def]

/-- The states after a list of steps. -/
def execAll (m : ℕ) : List DStep → (List Bool → Tree) → List (List Bool → Tree)
  | [], σ => [σ]
  | st :: sts, σ => (st.exec m σ).flatMap (execAll m sts)

theorem sum_execAll_cons (m : ℕ) (st : DStep) (sts : List DStep) (σ : List Bool → Tree)
    (Φ : (List Bool → Tree) → A) :
    ((execAll m (st :: sts) σ).map Φ).sum =
      ((st.exec m σ).map fun σ' => ((execAll m sts σ').map Φ).sum).sum := by
  rw [execAll, sum_flatMap_map]

theorem execAll_append (m : ℕ) (sts sts' : List DStep) (σ : List Bool → Tree) :
    execAll m (sts ++ sts') σ = (execAll m sts σ).flatMap (execAll m sts') := by
  induction sts generalizing σ with
  | nil => simp [execAll]
  | cons st sts ih =>
    rw [List.cons_append, execAll, execAll, List.flatMap_assoc]
    exact List.flatMap_congr fun σ' _ => ih σ'

/-- All steps: `w` gives the trie. -/
def dstepsF (n : List Bool) (sts : List DStep) (w : Fm) : Fm :=
  foldF (dstepF n) w (.quote (listT (sts.map DStep.tree)))

theorem dstepsF_does (n : List Bool) (sts : List DStep) {wf : Fm} {x W : Tree} {cw : ℕ}
    (hw : Gives θ wf x W cw) {I : List DStep → (List Bool → Tree) → Prop} {c : DStep → ℕ}
    (hI : ∀ st sts' σ, I (st :: sts') σ → st.cost (KT.val n) n.length σ ≤ c st ∧
      ∀ σ' ∈ st.exec (KT.val n) σ, I sts' σ') (hW : I sts (gets W)) : ∃ Q,
    Does θ (dstepsF n sts wf) x Q (cw + (sts.map fun st => c st + 30).sum + 30) ∧
    (∀ q ∈ Q, gets q.2 ∈ execAll (KT.val n) sts (gets W)) ∧
    ∀ Φ : (List Bool → Tree) → A,
      wsum Q (fun o => Φ (gets o)) = ((execAll (KT.val n) sts (gets W)).map Φ).sum := by
  choose f hf1 hf2 hf3 using fun st W => dstepF_does (θ := θ) n st W
  classical
  let F : Tree → Tree → List (A × Tree) := fun t W =>
    if h : ∃ st : DStep, st.tree = t then f h.choose W else []
  have hF' : ∀ (st : DStep) W, F st.tree W = f st W := fun st W => by
    have h : ∃ st' : DStep, st'.tree = st.tree := ⟨st, rfl⟩
    rw [show F st.tree W = f h.choose W from dif_pos h, DStep.tree_inj h.choose_spec]
  have hsum : ∀ (sts : List DStep) (W : Tree) (Φ : (List Bool → Tree) → A),
      wsum (foldL F (sts.map DStep.tree) W) (fun o => Φ (gets o)) =
        ((execAll (KT.val n) sts (gets W)).map Φ).sum := fun sts => by
    induction sts with
    | nil => intro W Φ; simp [foldL, execAll]
    | cons st sts ih =>
      intro W Φ
      rw [List.map_cons, foldL, wsum_bindW, sum_execAll_cons, ← hf3 st W, hF']
      exact wsum_congr fun q _ => ih q.2 Φ
  have hmem : ∀ (sts : List DStep) (W : Tree), ∀ q ∈ foldL F (sts.map DStep.tree) W,
      gets q.2 ∈ execAll (KT.val n) sts (gets W) := fun sts => by
    induction sts with
    | nil =>
      intro W q hq
      simp only [List.map_nil, foldL, List.mem_singleton] at hq
      subst hq; simp [execAll]
    | cons st sts ih =>
      intro W q hq
      rw [List.map_cons, foldL] at hq
      obtain ⟨q1, hq1, r, hr, e, -⟩ := mem_bindW hq
      rw [hF'] at hq1
      rw [e, execAll, List.mem_flatMap]
      exact ⟨_, hf2 st W q1 hq1, ih q1.2 r hr⟩
  let d : Tree → ℕ := fun t => if h : ∃ st : DStep, st.tree = t then c h.choose else 0
  have hd : ∀ st : DStep, d st.tree = c st := fun st => by
    have h : ∃ st' : DStep, st'.tree = st.tree := ⟨st, rfl⟩
    rw [show d st.tree = c h.choose from dif_pos h, DStep.tree_inj h.choose_spec]
  have hfold := foldF_does (f := F) (xs := sts.map DStep.tree) (d := d)
    (Inv := fun ys W => ∃ sts' : List DStep, ys = sts'.map DStep.tree ∧ I sts' (gets W)) hw
    (Gives.quote (θ := θ) (listT (sts.map DStep.tree)) x) (step := dstepF n) (by
      rintro t ys W - ⟨sts', h1, h2⟩
      cases sts' with
      | nil => simp at h1
      | cons st sts' =>
        rw [List.map_cons, List.cons.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨h3, h4⟩ := hI st sts' _ h2
        rw [hF', hd]
        exact ⟨(hf1 st W).mono h3, fun q hq => ⟨sts', rfl, h4 _ (hf2 st W q hq)⟩⟩) ⟨sts, rfl, hW⟩
  refine ⟨_, hfold.mono ?_, hmem sts W, hsum sts W⟩
  rw [List.map_map]
  have e : (sts.map ((fun x => d x + 30) ∘ DStep.tree)) = sts.map fun st => c st + 30 :=
    List.map_congr_left fun st _ => by simp only [Function.comp_apply, hd]
  rw [e]; omega

section Templates

/-- Templates. -/
inductive Tm where
  /-- a fixed tree -/
  | c (t : Tree)
  /-- the value at a path -/
  | get (p : List Bool)
  /-- a node -/
  | cons (a b : Tm)
  /-- `a` if the value at `p` is `t`, else `b` -/
  | ifeq (p : List Bool) (t : Tree) (a b : Tm)
  /-- prepend the head of `a` (if nonempty) to `b` -/
  | consSome (a b : Tm)

namespace Tm

/-- As a tree. -/
def tree : Tm → Tree
  | c t => .cons (num 0) t
  | get p => .cons (num 1) (ofBits p)
  | cons a b => .cons (num 2) (.cons a.tree b.tree)
  | ifeq p t a b => .cons (num 3) (.cons (ofBits p) (.cons t (.cons a.tree b.tree)))
  | consSome a b => .cons (num 4) (.cons a.tree b.tree)

theorem tree_inj : ∀ {a b : Tm}, a.tree = b.tree → a = b := by
  have hob : ∀ {u v : List Bool}, ofBits u = ofBits v → u = v := fun {u v} h => by
    rw [← path_ofBits u, h, path_ofBits v]
  intro a
  induction a with
  | c t => intro b h; cases b <;> simp [tree, num] at h; rw [h]
  | get p => intro b h; cases b <;> simp [tree, num] at h; rw [hob h]
  | cons a1 a2 ih1 ih2 =>
    intro b h; cases b <;> simp [tree, num] at h; rw [ih1 h.1, ih2 h.2]
  | ifeq p t a1 a2 ih1 ih2 =>
    intro b h; cases b <;> simp [tree, num] at h; rw [hob h.1, h.2.1, ih1 h.2.2.1, ih2 h.2.2.2]
  | consSome a1 a2 ih1 ih2 =>
    intro b h; cases b <;> simp [tree, num] at h; rw [ih1 h.1, ih2 h.2]

/-- Fill in the values. -/
def expand (σ : List Bool → Tree) : Tm → Tree
  | c t => t
  | get p => σ p
  | cons a b => .cons (a.expand σ) (b.expand σ)
  | ifeq p t a b => if σ p = t then a.expand σ else b.expand σ
  | consSome a b => match a.expand σ with
    | .nil => b.expand σ
    | .cons x _ => .cons x (b.expand σ)

/-- The cost (independent of the state). -/
def cost : Tm → ℕ
  | c _ => 20
  | get p => 30 * p.length + 50
  | cons a b => a.cost + b.cost + 100
  | ifeq p t a b => 30 * p.length + 60 * t.size + a.cost + b.cost + 200
  | consSome a b => a.cost + b.cost + 120

/-- The cost of any template is unconditionally linear in its size. -/
theorem cost_le : ∀ t : Tm, t.cost ≤ 200 * t.tree.size
  | c t => by simp only [cost, tree, size, num]; omega
  | get p => by
    have := len_ofBits p ▸ len_le_size (ofBits p)
    simp only [cost, tree, size, num]; omega
  | cons a b => by
    have := cost_le a; have := cost_le b
    simp only [cost, tree, size, num]; omega
  | ifeq p t a b => by
    have := len_ofBits p ▸ len_le_size (ofBits p)
    have := cost_le a; have := cost_le b
    simp only [cost, tree, size, num]; omega
  | consSome a b => by
    have := cost_le a; have := cost_le b
    simp only [cost, tree, size, num]; omega

/-- By how much the values that the expansion reads are larger than `B`, in all. -/
def excess (σ : List Bool → Tree) (B : ℕ) : Tm → ℕ
  | get p => (σ p).size - B
  | cons a b => a.excess σ B + b.excess σ B
  | ifeq p t a b => if σ p = t then a.excess σ B else b.excess σ B
  | consSome a b => a.excess σ B + b.excess σ B
  | c _ => 0

/-- The size of an expansion is linear in the size of the template: a value that is read counts
with `B`, and with what it has more. -/
theorem size_expand_le (σ : List Bool → Tree) (B : ℕ) :
    ∀ t : Tm, (t.expand σ).size ≤ t.tree.size * (B + 1) + t.excess σ B
  | c t => by
    have := Nat.le_mul_of_pos_right t.size (Nat.le_add_left 1 B)
    simp only [expand, tree, size, num, excess, Nat.add_mul]; omega
  | get p => by simp only [expand, tree, size, num, excess, Nat.add_mul, Nat.one_mul]; omega
  | cons a b => by
    have := size_expand_le σ B a; have := size_expand_le σ B b
    simp only [expand, tree, size, num, excess, Nat.add_mul, Nat.one_mul]; omega
  | ifeq p t a b => by
    have := size_expand_le σ B a; have := size_expand_le σ B b
    simp only [expand, tree, size, num, excess, Nat.add_mul]; split_ifs <;> omega
  | consSome a b => by
    have ha := size_expand_le σ B a; have hb := size_expand_le σ B b
    simp only [expand, tree, size, num, excess, Nat.add_mul]
    cases hx : a.expand σ with
    | nil => rw [hx] at ha; dsimp only; omega
    | cons x y => rw [hx] at ha; simp only [size] at ha ⊢; omega

end Tm

/-- Recursive call of the expansion. -/
def tmRec (t : Fm) : Fm := .run (.hd .id) (.cons (.hd .id) (.cons t (.tl (.tl .id))))

/-- The program that fills in templates. The argument is `(this program, (template, trie))`. -/
def tmB : Fm := .ite (.hd (.hd (.tl .id)))
  (.ite (.tl (.hd (.hd (.tl .id))))
    (.ite (.tl (.tl (.hd (.hd (.tl .id)))))
      (.ite (.tl (.tl (.tl (.hd (.hd (.tl .id))))))
        (lett (.cons (tmRec (.hd (.tl (.hd (.tl .id))))) (tmRec (.tl (.tl (.hd (.tl .id))))))
          (.ite (.hd .id) (.cons (.hd (.hd .id)) (.tl .id)) (.tl .id)))
        (.ite (eqF (.hd (.tl (.tl (.hd (.tl .id)))))
            (getF (.hd (.tl (.hd (.tl .id)))) (.tl (.tl .id))))
          (tmRec (.hd (.tl (.tl (.tl (.hd (.tl .id)))))))
          (tmRec (.tl (.tl (.tl (.tl (.hd (.tl .id)))))))))
      (.cons (tmRec (.hd (.tl (.hd (.tl .id))))) (tmRec (.tl (.tl (.hd (.tl .id)))))))
    (getF (.tl (.hd (.tl .id))) (.tl (.tl .id))))
  (.tl (.hd (.tl .id)))

theorem tmRec_gives {t : Fm} {x s W o : Tree} {ct d : ℕ}
    (ht : Gives θ t (.cons tmB.code (.cons x W)) s ct)
    (h : Gives θ tmB (.cons tmB.code (.cons s W)) o d) :
    Gives θ (tmRec t) (.cons tmB.code (.cons x W)) o (ct + d + 15) :=
  (Does.self ((Gives.id _).hd.cons (Gives.cons ht (Gives.id _).tl.tl)) h).mono (by omega)

theorem tmB_gives (t : Tm) (W : Tree) :
    Gives θ tmB (.cons tmB.code (.cons t.tree W)) (t.expand (gets W)) t.cost := by
  induction t with
  | c t =>
    exact ((Gives.id _).tl.hd.hd.ite_false (Gives.id _).tl.hd.tl).mono (by simp [Tm.cost])
  | get p =>
    have hg := getF_gives (Gives.id (θ := θ) (.cons tmB.code (.cons (Tm.get p).tree W))).tl.hd.tl
      (Gives.id _).tl.tl
    simp only [Tm.tree, hd_cons, tl_cons, path_ofBits, len_ofBits] at hg
    refine ((Gives.id _).tl.hd.hd.ite_true (by simp [num])
      ((Gives.id _).tl.hd.hd.tl.ite_false hg)).mono ?_
    simp only [Tm.cost]; omega
  | cons a b iha ihb =>
    have ha := tmRec_gives
      (Gives.id (θ := θ) (.cons tmB.code (.cons (Tm.cons a b).tree W))).tl.hd.tl.hd iha
    have hb := tmRec_gives
      (Gives.id (θ := θ) (.cons tmB.code (.cons (Tm.cons a b).tree W))).tl.hd.tl.tl ihb
    refine ((Gives.id _).tl.hd.hd.ite_true (by simp [Tm.tree, num])
      ((Gives.id _).tl.hd.hd.tl.ite_true (by simp [Tm.tree, num])
      ((Gives.id _).tl.hd.hd.tl.tl.ite_false (Gives.cons ha hb)))).mono ?_
    simp only [Tm.cost]; omega
  | ifeq p t a b iha ihb =>
    have ha := tmRec_gives
      (Gives.id (θ := θ) (.cons tmB.code (.cons (Tm.ifeq p t a b).tree W))).tl.hd.tl.tl.tl.hd iha
    have hb := tmRec_gives
      (Gives.id (θ := θ) (.cons tmB.code (.cons (Tm.ifeq p t a b).tree W))).tl.hd.tl.tl.tl.tl ihb
    have hg := getF_gives
      (Gives.id (θ := θ) (.cons tmB.code (.cons (Tm.ifeq p t a b).tree W))).tl.hd.tl.hd
      (Gives.id _).tl.tl
    simp only [Tm.tree, hd_cons, tl_cons, path_ofBits, len_ofBits] at hg
    have he := eqF_gives
      (Gives.id (θ := θ) (.cons tmB.code (.cons (Tm.ifeq p t a b).tree W))).tl.hd.tl.tl.hd hg
    rw [show (Tree.cons tmB.code (.cons (Tm.ifeq p t a b).tree W)).tl.hd.tl.tl.hd = t from rfl]
      at he
    have hc : (Tm.ifeq p t a b).cost = 30 * p.length + 60 * t.size + a.cost + b.cost + 200 := rfl
    change Gives θ tmB _ (if tget p W = t then a.expand (gets W) else b.expand (gets W)) _
    by_cases h : tget p W = t
    · rw [if_pos h]
      have hb' : bit (decide (t = tget p W)) ≠ .nil := by simp [h, bit, one]
      refine ((Gives.id _).tl.hd.hd.ite_true (by simp [Tm.tree, num])
        ((Gives.id _).tl.hd.hd.tl.ite_true (by simp [Tm.tree, num])
        ((Gives.id _).tl.hd.hd.tl.tl.ite_true (by simp [Tm.tree, num])
        ((Gives.id _).tl.hd.hd.tl.tl.tl.ite_false (Gives.ite_true he hb' ha))))).mono ?_
      rw [hc]; omega
    · rw [if_neg h]
      have hb' : bit (decide (t = tget p W)) = .nil := by simp [Ne.symm h, bit]
      rw [hb'] at he
      refine ((Gives.id _).tl.hd.hd.ite_true (by simp [Tm.tree, num])
        ((Gives.id _).tl.hd.hd.tl.ite_true (by simp [Tm.tree, num])
        ((Gives.id _).tl.hd.hd.tl.tl.ite_true (by simp [Tm.tree, num])
        ((Gives.id _).tl.hd.hd.tl.tl.tl.ite_false (Gives.ite_false he hb))))).mono ?_
      rw [hc]; omega
  | consSome a b iha ihb =>
    have ha := tmRec_gives
      (Gives.id (θ := θ) (.cons tmB.code (.cons (Tm.consSome a b).tree W))).tl.hd.tl.hd iha
    have hb := tmRec_gives
      (Gives.id (θ := θ) (.cons tmB.code (.cons (Tm.consSome a b).tree W))).tl.hd.tl.tl ihb
    have hbody : Gives θ (.ite (.hd .id) (.cons (.hd (.hd .id)) (.tl .id)) (.tl .id))
        (.cons (a.expand (gets W)) (b.expand (gets W))) ((Tm.consSome a b).expand (gets W)) 10 := by
      simp only [Tm.expand]
      cases a.expand (gets W) with
      | nil => exact ((Gives.id _).hd.ite_false (Gives.id _).tl).mono (by omega)
      | cons x y =>
        exact ((Gives.id _).hd.ite_true (by simp)
          (Gives.cons (Gives.id _).hd.hd (Gives.id _).tl)).mono (by omega)
    refine ((Gives.id _).tl.hd.hd.ite_true (by simp [Tm.tree, num])
      ((Gives.id _).tl.hd.hd.tl.ite_true (by simp [Tm.tree, num])
      ((Gives.id _).tl.hd.hd.tl.tl.ite_true (by simp [Tm.tree, num])
      ((Gives.id _).tl.hd.hd.tl.tl.tl.ite_true (by simp [Tm.tree, num])
      (Gives.lett (Gives.cons ha hb) hbody))))).mono ?_
    simp only [Tm.cost]; omega

/-- Fill in a template: `t` gives the template, `w` the trie. -/
def tmF (t w : Fm) : Fm := app tmB.code (.cons (.quote tmB.code) (.cons t w))

theorem tmF_gives {tf wf : Fm} {x W : Tree} {ct cw : ℕ} {t : Tm} (ht : Gives θ tf x t.tree ct)
    (hw : Gives θ wf x W cw) :
    Gives θ (tmF tf wf) x (t.expand (gets W)) (ct + cw + t.cost + 10) :=
  (Gives.lett (Gives.cons (Gives.quote _ _) (Gives.cons ht hw)) (tmB_gives t W)).mono (by omega)

/-- Fill in all templates of a list. -/
def tmsF (ts : List Tm) (w : Fm) : Fm :=
  mapF (tmF (.tl .id) (.hd .id)) w (.quote (listT (ts.map Tm.tree)))

theorem tmsF_gives {wf : Fm} {x W : Tree} {cw c : ℕ} {ts : List Tm} (hw : Gives θ wf x W cw)
    (hc : ∀ t ∈ ts, t.cost ≤ c) :
    Gives θ (tmsF ts wf) x (listT (ts.map fun t => t.expand (gets W)))
      (cw + ts.length * (c + 60) + 30) := by
  classical
  let g : Tree → Tree := fun y =>
    if h : ∃ t : Tm, t.tree = y then h.choose.expand (gets W) else .nil
  have hall : ∀ t : Tm, g t.tree = t.expand (gets W) := fun t => by
    have h : ∃ t' : Tm, t'.tree = t.tree := ⟨t, rfl⟩
    rw [show g t.tree = h.choose.expand (gets W) from dif_pos h, Tm.tree_inj h.choose_spec]
  have := mapF_gives (step := tmF (.tl .id) (.hd .id)) (g := g) (d := fun _ => c + 20)
    (xs := ts.map Tm.tree) hw (Gives.quote (θ := θ) (listT (ts.map Tm.tree)) x) (fun y hy => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
      rw [hall t]
      refine (tmF_gives (t := t) (Gives.id _).tl (Gives.id _).hd).mono ?_
      have := hc t ht
      omega)
  rw [List.map_map] at this
  have e : ts.map (g ∘ Tm.tree) = ts.map fun t => t.expand (gets W) :=
    List.map_congr_left fun t _ => hall t
  rw [e] at this
  refine this.mono ?_
  rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_map]
  have e2 : ts.length * (c + 20 + 40) = ts.length * (c + 60) := by ring
  omega

end Templates

end NS1
