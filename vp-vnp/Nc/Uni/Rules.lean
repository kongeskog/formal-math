/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Nc.Uni.PM
import NS1.Accel

/-!
# The rules and determinism of the universal machine
-/

set_option linter.unusedSectionVars false

namespace Nc.Uni

open Finset

/-- Kinds of records: nil, cons, garbage, frames. -/
inductive Kd where
  | N | C | G | HT | PE | PA | PB | HD | TL | CO1 | CO2 | IT | RU1 | RU2 | TH
  deriving DecidableEq

instance : Fintype Kd :=
  ⟨{.N, .C, .G, .HT, .PE, .PA, .PB, .HD, .TL, .CO1, .CO2, .IT, .RU1, .RU2, .TH},
    fun x => by cases x <;> simp⟩

/-- The prefixes of the names. -/
def pre (supp : Finset (List Bool)) : Finset (List Bool) :=
  supp.biUnion fun q => q.inits.toFinset

theorem mem_pre {supp : Finset (List Bool)} {p : List Bool} :
    p ∈ pre supp ↔ ∃ q ∈ supp, p <+: q := by
  simp [pre]

/-- Prefixes of names. -/
abbrev Nm (supp : Finset (List Bool)) := {p : List Bool // p ∈ pre supp}

/-- Modes. -/
inductive Md (N : Type) where
  | S0 | S1 | S2 | P | PR | E | D (j : Fin 11) | K (k : Kd) | R | HT (tl : Bool)
  | I | IB (b : Bool) | TH (p : N) | TB (p : N) | Z
  deriving DecidableEq, Fintype

/-- Cons or nil. -/
def kb (b : Bool) : Kd := if b then .C else .N

/-- The register that is loaded depends on the mode only. -/
def laM {N : Type} : Md N → Fin 5
  | .S0 | .S1 | .P => 0
  | .PR | .R => 2
  | _ => 1

/-- The output data of a step (register 0 is always preserved). -/
structure SD (N : Type) where
  dst : Md N
  rd : Option Bool := none
  ak : Kd := .G
  af : Fin 3 → Fin 9 := ![0, 0, 0]
  dr : Fin 4 → Fin 9

/-- Shorthand for a step output. -/
abbrev mkSD {N : Type} (dst : Md N) (d1 d2 d3 d4 : Fin 9) (ak : Kd := .G)
    (f0 f1 f2 : Fin 9 := 0) (rd : Option Bool := none) : SD N :=
  ⟨dst, rd, ak, ![f0, f1, f2], ![d1, d2, d3, d4]⟩

/-- Shorthand for `some (mkSD ...)`. -/
abbrev sd {N : Type} (dst : Md N) (d1 d2 d3 d4 : Fin 9) (ak : Kd := .G)
    (f0 f1 f2 : Fin 9 := 0) (rd : Option Bool := none) : Option (SD N) :=
  some (mkSD dst d1 d2 d3 d4 ak f0 f1 f2 rd)

/-- The transition function of the universal machine: `(mode, loaded kind, branch) ↦ step`.
Only `.P` (input bit) and `.D 7` (nondeterministic guess) use `branch = true`. -/
def step (supp : Finset (List Bool)) : Md (Nm supp) → Kd → Bool → Option (SD (Nm supp))
  | .S0, .N, false => sd .S1 8 0 0 0 .HT
  | .S1, .N, false => sd .P 8 0 0 0 .PE 1
  | .P, .N, false => sd .PR 0 1 0 0 (rd := some false)
  | .P, .N, true => sd .P 8 0 0 0 .PA 1 (rd := some true)
  | .PR, .PA, false => sd .P 8 0 0 0 .PB 1 5
  | .PR, .PB, false => sd .PR 8 6 0 0 .C 5 1
  | .PR, .PE, false => sd .S2 1 5 0 0
  | .S2, .N, false | .S2, .C, false => sd .E 5 6 2 0
  | .E, .N, false => sd .R 1 3 0 0
  | .E, .C, false => sd (.D 0) 5 6 2 3
  | .D j, .C, false => if h : j.1 < 10 then sd (.D ⟨j.1 + 1, by omega⟩) 6 2 3 4 else none
  | .D 0, .N, false => sd .R 2 4 0 0
  | .D 1, .N, false => sd .R 3 4 0 0
  | .D 2, .N, false => sd .E 2 3 8 0 .HD 4
  | .D 3, .N, false => sd .E 2 3 8 0 .TL 4
  | .D 4, .N, false => sd (.K .CO1) 2 3 4 0
  | .D 5, .N, false => sd (.K .IT) 2 3 4 0
  | .D 6, .N, false => sd (.K .RU1) 2 3 4 0
  | .D 7, .N, false => sd .R 0 4 0 0
  | .D 7, .N, true => sd .R 8 4 0 0 .C
  | .D 9, .N, false => sd .E 2 3 8 0 .TH 4
  | .K k, .N, false | .K k, .C, false => sd .E 5 2 8 0 k 6 2 3
  | .R, .HD, false => sd (.HT false) 1 5 0 0
  | .R, .TL, false => sd (.HT true) 1 5 0 0
  | .HT tl, .N, false | .HT tl, .C, false => sd .R (if tl then 6 else 5) 2 0 0
  | .R, .CO1, false => sd .E 5 6 8 0 .CO2 1 7
  | .R, .CO2, false => sd .R 8 6 0 0 .C 5 1
  | .R, .IT, false => sd .I 1 5 6 7
  | .I, .C, false => sd (.IB true) 2 3 4 0
  | .I, .N, false => sd (.IB false) 2 3 4 0
  | .IB b, .N, false | .IB b, .C, false => sd .E (if b then 5 else 6) 2 3 0
  | .R, .RU1, false => sd .E 5 6 8 0 .RU2 1 7
  | .R, .RU2, false => sd .E 5 1 6 0
  | .R, .HT, false => sd .Z 0 0 0 0
  | .R, .TH, false => if h : [] ∈ pre supp then sd (.TH ⟨[], h⟩) 1 5 0 0 else none
  | .TH p, .N, false => sd .R 0 2 0 0
  | .TH p, .C, false => sd (.TB p) 5 6 2 0
  | .TB p, .C, false => if h : p.1 ++ [true] ∈ pre supp then sd (.TH ⟨_, h⟩) 2 3 0 0 else none
  | .TB p, .N, false => if h : p.1 ++ [false] ∈ pre supp then sd (.TH ⟨_, h⟩) 2 3 0 0 else none
  | _, _, _ => none

/-- Rules of the universal machine: the graph of `step`. -/
abbrev Ru (supp : Finset (List Bool)) :=
  {x : Md (Nm supp) × Kd × Bool // (step supp x.1 x.2.1 x.2.2).isSome}

/-- The step data of a rule. -/
def sdOf {supp : Finset (List Bool)} (r : Ru supp) : SD (Nm supp) :=
  (step supp r.1.1 r.1.2.1 r.1.2.2).get r.2

variable {A : Type} [CommRing A]

/-- The weight of a step: `θ p` when finishing a name lookup, `1` otherwise. -/
def wtM (θ : List Bool → A) {supp : Finset (List Bool)} : Md (Nm supp) → Kd → A
  | .TH p, .N => θ p.1
  | _, _ => 1

variable (θ : List Bool → A) (supp : Finset (List Bool))

/-- The universal machine. -/
noncomputable def UM : Mach A (Md (Nm supp)) Kd where
  Rl := Ru supp
  fR := Fintype.ofFinite _
  dR := Classical.decEq _
  src r := r.1.1
  dst r := (sdOf r).dst
  rd r := (sdOf r).rd
  lk r := r.1.2.1
  la r := laM r.1.1
  ak r := (sdOf r).ak
  af r := (sdOf r).af
  dr r := Matrix.vecCons 0 (sdOf r).dr
  wt r := wtM θ r.1.1 r.1.2.1
  m0 := .S0
  mh := .Z
  kN := .N

variable {θ supp}

theorem src_ne (r : Ru supp) : (UM θ supp).src r ≠ .Z := by
  obtain ⟨⟨m, k, b⟩, hr⟩ := r
  intro h
  change m = .Z at h
  subst h
  cases k <;> cases b <;> exact Bool.false_ne_true hr

/-- States of the universal machine. -/
abbrev St (supp : Finset (List Bool)) := Mach.State (M := Md (Nm supp)) (K := Kd)

/-- A heap that can be used. -/
structure OKs (σ : St supp) : Prop where
  nil : ((.N, ![0, 0, 0, 0]) : Rec Kd) ∈ σ.heap
  le : ∀ c ∈ σ.heap, c.2 0 ≤ σ.n
  fn : ∀ c ∈ σ.heap, ∀ c' ∈ σ.heap, c.2 0 = c'.2 0 → c = c'
  r0 : σ.regs 0 = 0

/-- The values of the variables. -/
def envOf (σ : St supp) (p q s : ℕ) : Fin 9 → ℕ :=
  ![σ.regs 0, σ.regs 1, σ.regs 2, σ.regs 3, σ.regs 4, p, q, s, σ.n + 1]

/-- The state after applying step data `d`. -/
def nx (σ : St supp) (d : SD (Nm supp)) (p q s : ℕ) : St supp where
  mode := d.dst
  regs i := envOf σ p q s (Matrix.vecCons 0 d.dr i)
  heap := σ.heap ++ [(d.ak, ![σ.n + 1, envOf σ p q s (d.af 0),
    envOf σ p q s (d.af 1), envOf σ p q s (d.af 2)])]
  n := σ.n + 1
  inp := σ.inp.drop d.rd.toList.length

theorem nxt_eq {σ : St supp} {md : Md (Nm supp)} {κ : Kd} {b : Bool} {d : SD (Nm supp)}
    (h : step supp md κ b = some d) (p q s : ℕ) :
    Mach.nxt (P := UM θ supp) σ (⟨(md, κ, b), by simp [h]⟩, envOf σ p q s) = nx σ d p q s := by
  simp [Mach.nxt, nx, Mach.al, UM, sdOf, h, envOf]

theorem OKs.nx {σ : St supp} (hσ : OKs σ) (d : SD (Nm supp)) (p q s : ℕ) :
    OKs (nx σ d p q s) := by
  refine ⟨List.mem_append_left _ hσ.nil, fun c hc => ?_, fun c hc c' hc' e => ?_, hσ.r0⟩
  · rcases List.mem_append.1 hc with hc | hc
    · exact (hσ.le c hc).trans (Nat.le_succ _)
    · rw [List.mem_singleton] at hc; subst hc; exact le_rfl
  · rcases List.mem_append.1 hc with hc | hc <;> rcases List.mem_append.1 hc' with hc' | hc'
    · exact hσ.fn c hc c' hc' e
    · rw [List.mem_singleton] at hc'; subst hc'
      have := hσ.le c hc; change c.2 0 = σ.n + 1 at e; omega
    · rw [List.mem_singleton] at hc; subst hc
      have := hσ.le c' hc'; change σ.n + 1 = c'.2 0 at e; omega
    · rw [List.mem_singleton] at hc hc'; rw [hc, hc']

theorem heap_nx (σ : St supp) (d : SD (Nm supp)) (p q s : ℕ) :
    σ.heap ⊆ (nx σ d p q s).heap :=
  fun _ hc => List.mem_append_left _ hc

/-- The record that is allocated is in the heap. -/
theorem new_nx (σ : St supp) (d : SD (Nm supp)) (p q s : ℕ) :
    (d.ak, ![σ.n + 1, envOf σ p q s (d.af 0), envOf σ p q s (d.af 1),
      envOf σ p q s (d.af 2)]) ∈ (nx σ d p q s).heap :=
  List.mem_append_right _ (List.mem_singleton_self _)

/-- The possible steps. -/
theorem fire_iff {σ : St supp} (hσ : OKs σ) {κ : Kd} {p q s : ℕ}
    (hrec : (κ, ![σ.regs (laM σ.mode), p, q, s]) ∈ σ.heap) (st : (UM θ supp).Step) :
    Mach.Fire σ st ↔ st.1.1.1 = σ.mode ∧ st.1.1.2.1 = κ ∧
      (sdOf st.1).rd.toList <+: σ.inp ∧ st.2 = envOf σ p q s := by
  constructor
  · intro hf
    have hs : st.1.1.1 = σ.mode := hf.src
    have h0 : (Mach.ld st).2 0 = σ.regs (laM σ.mode) := by
      change st.2 (rv (laM st.1.1.1)) = _
      rw [hf.regs, hs]
    have h1 := hσ.fn _ hf.load _ hrec h0
    have h2 := congrArg Prod.fst h1
    have h3 := fun i => congrFun (congrArg Prod.snd h1) i
    refine ⟨hs, h2, hf.read, funext (Mach.env_cases _ (fun j => ?_) (h3 1) (h3 2) (h3 3) hf.fresh)⟩
    rw [hf.regs]
    fin_cases j <;> rfl
  · rintro ⟨hs, hk, hr, he⟩
    have hregs : ∀ j, st.2 (rv j) = σ.regs j := fun j => by rw [he]; fin_cases j <;> rfl
    refine ⟨hs, hregs, by rw [he]; rfl, ?_, hr⟩
    have : Mach.ld st = (κ, ![σ.regs (laM σ.mode), p, q, s]) := by
      refine Prod.ext hk ?_
      change ![st.2 (rv (laM st.1.1.1)), st.2 5, st.2 6, st.2 7] = _
      rw [hregs, hs, he]; rfl
    rw [this]
    exact hrec

/-- A forced deterministic step. -/
theorem sumTo_step {σ : St supp} (hσ : OKs σ) {md : Md (Nm supp)} (hm : σ.mode = md) {κ : Kd}
    {v p q s : ℕ} (hv : σ.regs (laM md) = v) (hrec : (κ, ![v, p, q, s]) ∈ σ.heap)
    {d : SD (Nm supp)} (h0 : step supp md κ false = some d)
    (h1 : step supp md κ true = none) (hrd : d.rd = none) {S : A} {B : ℤ}
    (h : Mach.SumTo (UM θ supp) (nx σ d p q s) S B) :
    Mach.SumTo (UM θ supp) σ (wtM θ md κ * S) (B + 1) := by
  subst hm hv
  let r : Ru supp := ⟨(σ.mode, κ, false), by simp [h0]⟩
  refine Mach.SumTo.one (P := UM θ supp) (src_ne (θ := θ) r) (r, envOf σ p q s) (fun st' => ?_) ?_
  · rw [fire_iff hσ hrec]
    constructor
    · rcases st' with ⟨⟨⟨m', k', b⟩, hb⟩, env⟩
      rintro ⟨hs, hk, -, he⟩
      change m' = σ.mode at hs; change k' = κ at hk; subst m' k'
      refine Prod.ext (Subtype.ext ?_) he
      cases b
      · rfl
      · change (step supp σ.mode κ true).isSome = true at hb
        rw [h1] at hb; simp at hb
    · rintro rfl
      refine ⟨rfl, rfl, ?_, rfl⟩
      simp [sdOf, r, h0, hrd]
  · rwa [nxt_eq h0]

/-- A forced step with weight `1` and budget `B` (decremented by 1). -/
theorem step1 {σ : St supp} (hσ : OKs σ) {md : Md (Nm supp)} (hm : σ.mode = md) {κ : Kd}
    {v p q s : ℕ} (hv : σ.regs (laM md) = v) (hrec : (κ, ![v, p, q, s]) ∈ σ.heap)
    {d : SD (Nm supp)} (h0 : step supp md κ false = some d)
    (h1 : step supp md κ true = none) (hrd : d.rd = none) (hwt : wtM θ md κ = 1) {S : A} {B : ℤ}
    (h : Mach.SumTo (UM θ supp) (nx σ d p q s) S (B - 1)) :
    Mach.SumTo (UM θ supp) σ S B := by
  have h2 := sumTo_step hσ hm hv hrec h0 h1 hrd h
  rw [hwt, one_mul] at h2
  exact h2.mono (by omega)

/-- No rule applies. -/
theorem sumTo_stuck {σ : St supp} (hσ : OKs σ) {md : Md (Nm supp)} (hm : σ.mode = md) {κ : Kd}
    {v p q s : ℕ} (hv : σ.regs (laM md) = v) (hrec : (κ, ![v, p, q, s]) ∈ σ.heap)
    (h0 : step supp md κ false = none) (h1 : step supp md κ true = none)
    (hz : md ≠ .Z) (B : ℤ) : Mach.SumTo (UM θ supp) σ 0 B := by
  subst hm hv
  refine Mach.SumTo.none hz (fun st hf => ?_) B
  rcases st with ⟨⟨⟨m', k', b⟩, hb⟩, env⟩
  rw [fire_iff hσ hrec] at hf
  obtain ⟨hs, hk, -, -⟩ := hf
  change m' = σ.mode at hs; change k' = κ at hk; subst m' k'
  cases b
  · change (step supp σ.mode κ false).isSome = true at hb; rw [h0] at hb; simp at hb
  · change (step supp σ.mode κ true).isSome = true at hb; rw [h1] at hb; simp at hb

end Nc.Uni
