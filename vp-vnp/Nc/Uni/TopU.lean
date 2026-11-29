/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Nc.Uni.EvThm3

/-!
# The universal machine: input and result
-/

set_option linter.unusedSectionVars false

namespace Nc.Uni

open Finset NS1

variable {A : Type} [CommRing A] {θ : List Bool → A} {supp : Finset (List Bool)}

/-- The word of a tree: brackets in preorder. -/
def word : Tree → List Bool
  | .nil => [false]
  | .cons a b => true :: (word a ++ word b)

/-- A step that reads a bracket. -/
theorem bstep {σ : St supp} (hσ : OKs σ) (hm : σ.mode = .P) (b : Bool) {rest : List Bool}
    (hi : σ.inp = b :: rest) {d : SD (Nm supp)} (h0 : step supp .P .N b = some d)
    {S : A} {B : ℤ} (h : Mach.SumTo (UM θ supp) (nx σ d 0 0 0) S (B - 1)) :
    Mach.SumTo (UM θ supp) σ S B := by
  let r : Ru supp := ⟨(.P, .N, b), by simp [h0]⟩
  have hfire : ∀ st' : (UM θ supp).Step, Mach.Fire σ st' ↔ st' = (r, envOf σ 0 0 0) := fun st' => by
    rw [fire_iff hσ (by rw [hm]; change (.N, ![σ.regs 0, 0, 0, 0]) ∈ _; rw [hσ.r0]; exact hσ.nil),
      hm, hi]
    constructor
    · rcases st' with ⟨⟨⟨m', k', b'⟩, hb'⟩, env⟩
      rintro ⟨hs, hk, hr, he⟩
      change m' = .P at hs; change k' = .N at hk; subst m' k'
      have hbb : b' = b := by
        cases b' <;> exact (List.cons_prefix_cons.1 hr).1
      subst hbb
      exact Prod.ext (Subtype.ext rfl) he
    · rintro rfl
      refine ⟨rfl, rfl, ?_, rfl⟩
      cases b <;> exact List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩
  have h9 := Mach.SumTo.one (P := UM θ supp) (by rw [hm]; simp [UM]) (r, envOf σ 0 0 0) hfire
    (by rwa [nxt_eq h0])
  have hw : (UM θ supp).wt r = 1 := rfl
  rw [hw, one_mul] at h9
  exact h9.mono (by omega)

/-- **Reading a tree.** -/
theorem parse {S : A} (a : Tree) : ∀ (B : ℤ) (σ : St supp) (k : ℕ) (rest : List Bool), OKs σ →
    σ.mode = .P → σ.regs 1 = k → σ.inp = word a ++ rest → KS θ supp .PR σ.heap k rest a S B →
    Mach.SumTo (UM θ supp) σ S (B + 3 * a.size) := by
  induction a with
  | nil =>
    intro B σ k rest hσ hm h1 hi hk
    refine bstep hσ hm false (rest := rest) hi rfl ?_
    refine (hk (nx σ (mkSD .PR 0 1 0 0 (rd := some false)) 0 0 0) 0 (hσ.nx _ _ _ _)
      rfl hσ.r0 h1 (heap_nx _ _ _ _ _) (by simp [nx, hi, word]) rfl).mono ?_
    simp only [Tree.size]; push_cast; linarith
  | cons a b iha ihb =>
    intro B σ k rest hσ hm h1 hi hk
    have hi' : σ.inp = true :: (word a ++ (word b ++ rest)) := by rw [hi]; simp [word]
    refine bstep hσ hm true hi' rfl ?_
    set σ1 := nx σ (mkSD .P 8 0 0 0 .PA 1 0 0 (some true)) 0 0 0
    refine (iha (B + 3 * b.size + 2) σ1 (σ.n + 1) (word b ++ rest) (hσ.nx _ _ _ _) rfl rfl
      (by simp [σ1, nx, hi']) fun σ2 v ok2 hm2 h21 h22 hh2 hi2 hv => ?_).mono ?_
    · refine step1 ok2 hm2 h22 (hh2 (new_nx σ _ 0 0 0)) rfl rfl rfl rfl ?_
      subst h21
      refine (ihb (B + 1)
        (nx σ2 (mkSD .P 8 0 0 0 .PB 1 5) (σ.regs 1) (σ.regs 0) (σ.regs 0))
        (σ2.n + 1) rest (ok2.nx _ _ _ _) rfl rfl hi2
        fun σ4 v' ok4 hm4 h41 h42 hh4 hi4 hv' => ?_).mono (by linarith)
      refine step1 ok4 hm4 h42 (hh4 (new_nx σ2 _ (σ.regs 1) (σ.regs 0) (σ.regs 0)))
        rfl rfl rfl rfl ?_
      subst h41
      refine (hk (nx σ4 (mkSD .PR 8 6 0 0 .C 5 1) (σ2.regs 1) (σ.regs 1) (σ2.regs 0))
        (σ4.n + 1) (ok4.nx _ _ _ _) rfl rfl h1
        (fun _ hc => heap_nx _ _ _ _ _ (hh4 (heap_nx _ _ _ _ _ (hh2 (heap_nx _ _ _ _ _ hc)))))
        hi4 ⟨σ2.regs 1, σ4.regs 1, σ4.regs 0, new_nx σ4 _ (σ2.regs 1) (σ.regs 1) (σ2.regs 0),
          ((hv.mono (heap_nx _ _ _ _ _)).mono hh4).mono (heap_nx _ _ _ _ _),
          hv'.mono (heap_nx _ _ _ _ _)⟩).mono (by linarith)
    · simp only [Tree.size]; push_cast; linarith

variable (supp) in
/-- The first state. -/
def σ0 (z : Tree) : St supp := ⟨.S0, fun _ => 0, [(.N, ![0, 0, 0, 0])], 0, word z⟩

theorem ok_σ0 (z : Tree) : OKs (σ0 supp z) := by
  refine ⟨by simp [σ0], ?_, ?_, rfl⟩
  · intro c hc
    simp only [σ0, List.mem_singleton] at hc
    subst hc
    exact le_rfl
  · intro c hc c' hc' _
    simp only [σ0, List.mem_singleton] at hc hc'
    rw [hc, hc']

theorem closed_σ0 (z : Tree) : Mach.Closed (σ0 supp z) := by
  refine ⟨?_, ?_, fun _ => le_rfl⟩
  · intro c hc i
    simp only [σ0, List.mem_singleton] at hc
    subst hc
    fin_cases i <;> exact le_rfl
  · intro j hj
    have : j = 0 := Nat.le_zero.1 hj
    subst this
    exact ⟨(.N, ![0, 0, 0, 0]), by simp [σ0], rfl⟩

/-- The end of a run. -/
theorem KS_halt {H : List (Rec Kd)} {k : ℕ} (hk : ((.HT, ![k, 0, 0, 0]) : Rec Kd) ∈ H) (o : Tree) :
    KS θ supp .R H k [] o 1 1 := by
  intro σ v ok hm h1 h2 hh hi hv
  refine step1 ok hm h2 (hh hk) rfl rfl rfl rfl ?_
  exact (Mach.SumTo.halt (P := UM θ supp) (σ := nx σ (mkSD .Z 0 0 0 0) 0 0 0)
    rfl hi src_ne).mono (by norm_num)

theorem pv_eq (z : Tree) : pv θ z = tot (fun _ => 1) (evl θ (Fm.ofTree z.hd) z.tl) := by
  simp [pv, tot, pval]

/-- After the tree has been read. -/
theorem KS_eval (hθ : ∀ q, q ∉ supp → θ q = 0) {τ : ℕ} {z : Tree} (h : Plain θ τ z)
    {H : List (Rec Kd)} {k j s0 s1 : ℕ} (hj : ((.PE, ![j, k, s0, s1]) : Rec Kd) ∈ H)
    (hk : ((.HT, ![k, 0, 0, 0]) : Rec Kd) ∈ H) :
    KS θ supp .PR H j [] z (pv θ z) (Cc supp * τ + 3) := by
  intro σ3 v ok3 hm3 h31 h32 hh3 hi3 hv
  have hev := evOK (supp := supp) hθ h.1.ev
  refine step1 ok3 hm3 h32 (hh3 hj) rfl rfl rfl rfl ?_
  subst h31
  set σ4 := nx σ3 (mkSD .S2 1 5 0 0) k s0 s1
  have ok4 : OKs σ4 := ok3.nx _ _ _ _
  obtain ⟨p, q, s, hrec4, hp', hq'⟩ := (hv.mono (heap_nx σ3 _ k s0 s1)).load ok4
  have hh4 : H ⊆ σ4.heap := fun _ hc => heap_nx _ _ _ _ _ (hh3 hc)
  generalize decide (z ≠ .nil) = b at hrec4
  refine step1 ok4 rfl rfl hrec4 (by cases b <;> rfl) (by cases b <;> rfl) rfl
    (by cases b <;> rfl) ?_
  rw [pv_eq z]
  refine (hev (nx σ4 (mkSD .E 5 6 2 0) p q s)
    ⟨ok4.nx _ _ _ _, rfl, ⟨z.hd, hp'.mono (heap_nx _ _ _ _ _), rfl⟩,
    hq'.mono (heap_nx _ _ _ _ _)⟩ (fun _ => 1) (fun _ => 1) (Cc supp * τ + 1) fun r hr => ?_).mono
    (by linarith)
  refine ⟨?_, ?_⟩
  · rw [show (nx σ4 (mkSD .E 5 6 2 0) p q s).inp = [] from hi3]
    exact KS_halt (heap_nx _ _ _ _ _ (hh4 hk)) _
  · have hC := Cc_ge (supp := supp)
    have h9 : (r.cost : ℤ) ≤ τ := by exact_mod_cast h.2 r hr
    have h10 : Cc supp * r.cost ≤ Cc supp * τ := mul_le_mul_of_nonneg_left h9 (by linarith)
    linarith

/-- **The universal machine.** -/
theorem sum_machine (hθ : ∀ q, q ∉ supp → θ q = 0) {τ : ℕ} {z : Tree} (h : Plain θ τ z) :
    Mach.SumTo (UM θ supp) (σ0 supp z) (pv θ z) (3 * z.size + Cc supp * τ + 10) := by
  have ok := ok_σ0 (supp := supp) z
  refine step1 ok rfl rfl ok.nil rfl rfl rfl rfl ?_
  set σ1 := nx (σ0 supp z) (mkSD .S1 8 0 0 0 .HT) 0 0 0
  have ok1 : OKs σ1 := ok.nx _ _ _ _
  refine step1 ok1 rfl rfl ok1.nil rfl rfl rfl rfl ?_
  refine (parse z (Cc supp * τ + 3) _ (σ1.n + 1) [] (ok1.nx _ _ _ _) rfl rfl
    (by simp [σ1, σ0, nx]) (KS_eval hθ h (new_nx σ1 _ 0 0 0)
      (heap_nx _ _ _ _ _ (new_nx (σ0 supp z) _ 0 0 0)))).mono (by linarith)

end Nc.Uni
