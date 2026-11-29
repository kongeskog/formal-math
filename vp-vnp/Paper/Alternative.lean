/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Paper.Curvature
import Nc.Flag.Para
import Nc.Flag.Cases

/-!
# The paper, section "Flat or contracting"

The definitions, then the steps of the proof of Theorem thm:alt. The theorem itself, "one of the
two cases occurs", is the case split in `approx_rate_closed` (Paper/Approximate). The paper's
n_a(W) = |a, a+W|² is `nn w a W`, its B_a(W, W') is `BB w a W W'`, and D(r)² is `meanSq w r`.
-/

namespace Paper

open Finset Filter Topology Nc.Price Nc.Flag

variable {K : Type} [Field K] {μ : ℕ} {w : Mt μ → Mt μ → ℝ}

/-! ## Definitions -/

/-- The mean of |a, a+W|² over all matrices a and all matrices W of rank r: the square of the paper's D(r). -/
noncomputable def meanSq (w : Mt μ → Mt μ → ℝ) (r : ℕ) : ℝ :=
  (∑ a : Mt μ, ∑ W ∈ (univ : Finset (Mt μ)).filter (fun W => W.rank = r), w a (a + W) ^ 2) /
    ((Fintype.card (Mt μ) : ℝ) * ((univ : Finset (Mt μ)).filter (fun W => W.rank = r)).card)

/-- The paper's D(r). -/
noncomputable def distAtRank (w : Mt μ → Mt μ → ℝ) (r : ℕ) : ℝ := √(meanSq w r)

theorem meanSq_nonneg (w : Mt μ → Mt μ → ℝ) (r : ℕ) : 0 ≤ meanSq w r :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- The flat case: "all finite subsets of all Euclidean spaces, with their metrics, are prices". -/
def Flat (K : Type) [Field K] : Prop := CaseOne K

/-- The contracting case: "there are an integer μ ≥ 2 and a real s with 1 ≤ s, s² < μ, such that D(μ) ≤ sD(1) for all
prices on Mat_μ(F₂)". -/
def Contracting (K : Type) [Field K] : Prop :=
  ∃ (μ : ℕ) (s : ℝ), 2 ≤ μ ∧ 1 ≤ s ∧ s ^ 2 < μ ∧
    ∀ w : Mt μ → Mt μ → ℝ, IsPrice K w → distAtRank w μ ≤ s * distAtRank w 1

/-! ## Matrices of one rank -/

/-- Multiplication by invertible matrices keeps the rank. -/
theorem rank_units (p q : GLM (Fin μ)) (W : Mt μ) : ((p : Mt μ) * W * (q : Mt μ)).rank = W.rank := by
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).1 q.isUnit),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).1 p.isUnit)]

theorem rank_dg (S : Finset (Fin μ)) : (dg S : Mt μ).rank = S.card := by
  rw [dg, Matrix.rank_diagonal, Fintype.card_subtype]
  congr 1
  ext i
  simp

/-- The sum of f(p·dg(S)·q)² over all invertible p and q (this is `DM f (dg S)`), divided by the number of these pairs, is the
mean of f(W)² over the matrices W of rank |S|. -/
theorem card_mul_DM (f : Mt μ → ℝ) (S : Finset (Fin μ)) :
    (((univ : Finset (Mt μ)).filter fun W => W.rank = S.card).card : ℝ) * DM f (dg S) =
      (Fintype.card (GLM (Fin μ)) : ℝ) ^ 2 *
        ∑ W ∈ (univ : Finset (Mt μ)).filter (fun W => W.rank = S.card), f W ^ 2 := by
  have h1 : ∀ W ∈ (univ : Finset (Mt μ)).filter (fun W => W.rank = S.card), DM f W = DM f (dg S) := by
    intro W hW
    obtain ⟨p, q, T, rfl⟩ := exists_factor W
    rw [mem_filter, rank_units, rank_dg] at hW
    rw [DM_mul, DM_dg_congr f hW.2]
  have h2 : ∀ p q : GLM (Fin μ), ∑ W ∈ (univ : Finset (Mt μ)).filter (fun W => W.rank = S.card),
      f ((p : Mt μ) * W * (q : Mt μ)) ^ 2 =
        ∑ W ∈ (univ : Finset (Mt μ)).filter (fun W => W.rank = S.card), f W ^ 2 := by
    intro p q
    rw [sum_filter, sum_filter]
    let E : Mt μ ≃ Mt μ := (Units.mulLeft p).trans (Units.mulRight q)
    refine Eq.trans (sum_congr rfl fun W _ => ?_) (Equiv.sum_comp E fun W => if W.rank = S.card then f W ^ 2 else 0)
    show _ = if ((p : Mt μ) * W * (q : Mt μ)).rank = S.card then f ((p : Mt μ) * W * (q : Mt μ)) ^ 2 else 0
    rw [rank_units]
  rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl h1]
  unfold DM
  rw [sum_comm, sum_congr rfl fun p _ => sum_comm, sum_congr rfl fun p _ => sum_congr rfl fun q _ => h2 p q]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

theorem rank_X (p q : GLM (Fin μ)) (S : Finset (Fin μ)) : (X p q S).rank = S.card := by
  rw [X, rank_units, rank_dg]

/-- The number of the triples (p, q, a). -/
noncomputable def frames (μ : ℕ) : ℝ := (Fintype.card (GLM (Fin μ)) : ℝ) ^ 2 * Fintype.card (Mt μ)

theorem frames_pos (μ : ℕ) : 0 < frames μ := by
  unfold frames
  positivity

/-- For uniform invertible p and q the matrix p·dg(S)·q is uniform of rank |S|. -/
theorem MD_eq_meanSq (w : Mt μ → Mt μ → ℝ) (S : Finset (Fin μ)) : MD w (dg S) = frames μ * meanSq w S.card := by
  have hn : (0 : ℝ) < ((univ : Finset (Mt μ)).filter fun W => W.rank = S.card).card := by
    exact_mod_cast card_pos.2 ⟨dg S, mem_filter.2 ⟨mem_univ _, rank_dg S⟩⟩
  rw [frames, meanSq, ← mul_div_assoc, eq_div_iff (by positivity), MD, sum_mul, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have h := card_mul_DM (fun M => w a (a + M)) S
  linear_combination (Fintype.card (Mt μ) : ℝ) * h

theorem exists_disjoint_card {i j : ℕ} (hij : i + j ≤ μ) :
    ∃ S T : Finset (Fin μ), Disjoint S T ∧ S.card = i ∧ T.card = j := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin μ))) (n := i) (by simp; omega)
  obtain ⟨T, hT, hT'⟩ := exists_subset_card_eq (s := (univ \ S : Finset (Fin μ))) (n := j)
    (by rw [card_sdiff_of_subset (subset_univ _)]; simp; omega)
  exact ⟨S, T, disjoint_of_subset_right hT disjoint_sdiff, hS, hT'⟩

theorem meanSq_smul (w : Mt μ → Mt μ → ℝ) (c : ℝ) (r : ℕ) :
    meanSq (fun a b => c * w a b) r = c ^ 2 * meanSq w r := by
  unfold meanSq
  simp only [mul_pow, ← mul_sum, mul_div_assoc]

theorem continuous_meanSq (r : ℕ) : Continuous fun w : Mt μ → Mt μ → ℝ => meanSq w r := by
  unfold meanSq
  refine Continuous.div_const (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun W _ => ?_) _
  exact (continuous_apply_apply _ _).pow 2

/-! ## The proof of Theorem thm:alt: equality -/

/-- "Every price is pulled back from the metric of a CAT(0) space, by Proposition prop:space." So Lemma lem:toolkit (b)
holds in every price: the squared diagonals of a quadrangle add up to at most its squared sides, and if there is
equality, opposite sides are equal. -/
theorem thm_alt_quadrangle {V : Type} {w : V → V → ℝ} (hw : IsPrice K w) (x v y u : V) :
    w x v ^ 2 + w y u ^ 2 ≤ w x y ^ 2 + w y v ^ 2 + w v u ^ 2 + w x u ^ 2 ∧
    (w x v ^ 2 + w y u ^ 2 = w x y ^ 2 + w y v ^ 2 + w v u ^ 2 + w x u ^ 2 → w x y = w v u ∧ w y v = w x u) := by
  obtain ⟨Y, _, _, f, -, hf⟩ := prop_space hw
  simp only [← hf]
  exact (lem_toolkit_b (f x) (f v) (f y) (f u)).2

theorem defect_nonneg (hw : IsPrice K w) (a W W' : Mt μ) : 0 ≤ defect w a W W' := by
  have := (thm_alt_quadrangle hw a (a + W + W') (a + W) (a + W')).1
  unfold defect
  linarith

/-- "Let (W, W') be a random transversal pair of ranks i, j, i+j ≤ μ, and let a be uniform and independent of it; then W, W',
W+W' are uniform of ranks i, j, i+j. Both diagonals of a, a+W, a+W+W', a+W' have difference W+W'." The random pair is
(p·dg(S)·q, p·dg(T)·q) for disjoint sets S, T of i and j indices and uniform invertible p, q; that the three matrices are
uniform is `MD_eq_meanSq`. The statement is the consequence: the sum over p, q and a of the squared sides minus the squared
diagonals is the number of the (p, q, a) times 2(D(i)² + D(j)² − D(i+j)²). -/
theorem thm_alt_mean_defect (hw : IsPrice K w) {S T : Finset (Fin μ)} (h : Disjoint S T) :
    ∑ p : GLM (Fin μ), ∑ q : GLM (Fin μ), ∑ a, defect w a (X p q S) (X p q T) =
      2 * frames μ * (meanSq w S.card + meanSq w T.card - meanSq w (S.card + T.card)) := by
  rw [sum_all_defect hw.symm h, MD_eq_meanSq, MD_eq_meanSq, MD_eq_meanSq, card_union_of_disjoint h]
  ring

/-- "By Lemma lem:toolkit (b), D(i+j)² ≤ D(i)² + D(j)²", for i + j ≤ μ. -/
theorem thm_alt_subadditive (hw : IsPrice K w) {i j : ℕ} (hij : i + j ≤ μ) :
    meanSq w (i + j) ≤ meanSq w i + meanSq w j := by
  obtain ⟨S, T, hd, rfl, rfl⟩ := exists_disjoint_card hij
  have h1 := thm_alt_mean_defect hw hd
  have h2 : 0 ≤ ∑ p : GLM (Fin μ), ∑ q : GLM (Fin μ), ∑ a, defect w a (X p q S) (X p q T) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => defect_nonneg hw _ _ _
  rw [h1] at h2
  have h3 := frames_pos μ
  by_contra hlt
  push Not at hlt
  nlinarith

theorem meanSq_zero (hw : IsPrice K w) : meanSq w 0 = 0 := by
  unfold meanSq
  rw [sum_eq_zero, zero_div]
  refine fun a _ => sum_eq_zero fun W hW => ?_
  obtain ⟨p, q, S, rfl⟩ := exists_X W
  rw [mem_filter, rank_X, card_eq_zero] at hW
  rw [hW.2, X_empty, add_zero, hw.self]
  norm_num

/-- D(r)² ≤ r·D(1)². -/
theorem meanSq_le (hw : IsPrice K w) {r : ℕ} (hr : r ≤ μ) : meanSq w r ≤ r * meanSq w 1 := by
  induction r with
  | zero => simp [meanSq_zero hw]
  | succ r ih =>
    have h1 := thm_alt_subadditive hw (i := r) (j := 1) hr
    have h2 := ih (by omega)
    push_cast
    linarith

/-- "Every distance is at most a constant, depending on μ, times D(1)." -/
theorem thm_alt_bounded (K : Type) [Field K] (μ : ℕ) :
    ∃ C : ℝ, ∀ w : Mt μ → Mt μ → ℝ, IsPrice K w → ∀ a b, w a b ≤ C * distAtRank w 1 := by
  set c : ℝ := (Fintype.card (Mt μ) : ℝ) * ((univ : Finset (Mt μ)).filter (fun W => W.rank = 1)).card with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨μ * √c, fun w hw a b => ?_⟩
  have hD : 0 ≤ distAtRank w 1 := Real.sqrt_nonneg _
  have hstep : ∀ (e R : Mt μ), R.rank = 1 → w e (e + R) ≤ √c * distAtRank w 1 := by
    intro e R hR
    have hpos : 0 < c := by
      have h1 : (0 : ℝ) < Fintype.card (Mt μ) := by exact_mod_cast Fintype.card_pos
      have h2 : (0 : ℝ) < ((univ : Finset (Mt μ)).filter (fun W => W.rank = 1)).card := by
        exact_mod_cast card_pos.2 ⟨R, mem_filter.2 ⟨mem_univ _, hR⟩⟩
      positivity
    have h1 : w e (e + R) ^ 2 ≤ ∑ a : Mt μ, ∑ W ∈ (univ : Finset (Mt μ)).filter (fun W => W.rank = 1),
        w a (a + W) ^ 2 := by
      refine le_trans ?_ (single_le_sum (f := fun a => ∑ W ∈ (univ : Finset (Mt μ)).filter (fun W => W.rank = 1),
        w a (a + W) ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ e))
      exact single_le_sum (f := fun W => w e (e + W) ^ 2) (fun _ _ => sq_nonneg _)
        (mem_filter.2 ⟨mem_univ _, hR⟩)
    have h2 : (∑ a : Mt μ, ∑ W ∈ (univ : Finset (Mt μ)).filter (fun W => W.rank = 1), w a (a + W) ^ 2) =
        c * meanSq w 1 := by
      rw [meanSq, ← hc, mul_div_cancel₀ _ hpos.ne']
    rw [distAtRank, ← Real.sqrt_mul hc0]
    exact Real.le_sqrt_of_sq_le (h1.trans h2.le)
  obtain ⟨p, q, S, hM⟩ := exists_X (a + b)
  have hS : ∀ S : Finset (Fin μ), w a (a + X p q S) ≤ S.card * (√c * distAtRank w 1) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [X_empty, hw.self]
    | insert i S hi ih =>
      have h2 := hw.triangle a (a + X p q S) (a + X p q S + X p q {i})
      have h4 := hstep (a + X p q S) (X p q {i}) (by rw [rank_X, card_singleton])
      rw [insert_eq, union_comm, X_union p q (by simpa using hi), ← add_assoc, card_union_of_disjoint (by simpa using hi),
        card_singleton]
      push_cast
      linarith
  have h2 := hS S
  rw [← hM, add_cancel_left] at h2
  have h3 : (S.card : ℝ) ≤ μ := by
    have := card_le_univ S
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  calc w a b ≤ S.card * (√c * distAtRank w 1) := h2
    _ ≤ μ * (√c * distAtRank w 1) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

/-- "A price with D(1) = 1 and D(μ)² = μ." -/
structure Extremal (K : Type) [Field K] (w : Mt μ → Mt μ → ℝ) : Prop where
  price : IsPrice K w
  one : meanSq w 1 = 1
  top : meanSq w μ = μ

/-- "As we are not in the contracting case, there are prices with D(μ) > sD(1) for every s < √μ. Every distance is at most
a constant, depending on μ, times D(1), so we may scale to D(1) = 1 and, by compactness, pass to a limit: a price with
D(1) = 1 and D(μ)² = μ." -/
theorem thm_alt_extremal (hK : ¬ Contracting K) (hμ : 2 ≤ μ) : ∃ w : Mt μ → Mt μ → ℝ, Extremal K w := by
  have hμ2 : (2 : ℝ) ≤ μ := by exact_mod_cast hμ
  obtain ⟨C, hC⟩ := thm_alt_bounded K μ
  have hstep : ∀ n : ℕ, ∃ w : Mt μ → Mt μ → ℝ, (IsPrice K w ∧ ∀ a b, w a b ≤ C) ∧
      meanSq w 1 = 1 ∧ (μ : ℝ) - 1 / ((n : ℝ) + 1) ≤ meanSq w μ := by
    intro n
    have hn : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hn0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    set t : ℝ := (μ : ℝ) - 1 / ((n : ℝ) + 1)
    have ht0 : 0 ≤ t := by linarith
    obtain ⟨w, hw, hlt⟩ : ∃ w : Mt μ → Mt μ → ℝ, IsPrice K w ∧ √t * distAtRank w 1 < distAtRank w μ := by
      by_contra hcon
      push Not at hcon
      refine hK ⟨μ, √t, hμ, ?_, ?_, hcon⟩
      · rw [Real.le_sqrt (by norm_num) ht0]
        linarith
      · rw [Real.sq_sqrt ht0]
        linarith
    rw [distAtRank, distAtRank, ← Real.sqrt_mul ht0,
      Real.sqrt_lt_sqrt_iff (mul_nonneg ht0 (meanSq_nonneg w 1))] at hlt
    set b := meanSq w 1 with hb
    have hb0 : 0 < b := by
      rcases (meanSq_nonneg w 1).eq_or_lt with h0 | h0
      · exfalso
        have h2 := meanSq_le hw (le_refl μ)
        have h0' : b = 0 := h0.symm
        rw [← h0, mul_zero] at h2
        rw [h0', mul_zero] at hlt
        linarith
      · exact h0
    have hc : (1 / √b) ^ 2 * b = 1 := by
      rw [div_pow, Real.sq_sqrt hb0.le]
      field_simp
    have hw' : IsPrice K fun a b' => 1 / √b * w a b' := hw.smul (one_div_nonneg.2 (Real.sqrt_nonneg b))
    have e1 : meanSq (fun a b' => 1 / √b * w a b') 1 = 1 := by rw [meanSq_smul, ← hb, hc]
    refine ⟨_, ⟨hw', fun a b' => ?_⟩, e1, ?_⟩
    · have := hC _ hw' a b'
      rwa [distAtRank, e1, Real.sqrt_one, mul_one] at this
    · rw [meanSq_smul]
      calc t = (1 / √b) ^ 2 * (t * b) := by rw [mul_left_comm, hc, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hlt.le (sq_nonneg _)
  choose W hW1 hW2 hW3 using hstep
  obtain ⟨w, hw, φ, hφ, hlim⟩ := (isCompact_isPrice_le fun _ _ : Mt μ => C).tendsto_subseq hW1
  have h1 : meanSq w 1 = 1 := by
    have h1 := ((continuous_meanSq (μ := μ) 1).tendsto w).comp hlim
    have h2 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (meanSq w 1)) := h1.congr fun n => hW2 (φ n)
    exact (tendsto_nhds_unique tendsto_const_nhds h2).symm
  refine ⟨w, hw.1, h1, le_antisymm ?_ ?_⟩
  · have := meanSq_le hw.1 (le_refl μ)
    rwa [h1, mul_one] at this
  · have h3 := ((continuous_meanSq (μ := μ) μ).tendsto w).comp hlim
    have h4 : Tendsto (fun n : ℕ => (μ : ℝ) - 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 ((μ : ℝ) - 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_sub _
    rw [sub_zero] at h4
    exact le_of_tendsto_of_tendsto' h4 h3 fun n => hW3 (φ n)

section

variable (hx : Extremal K w)
include hx

/-- "For it D(r)² = r for all r, as μ ≤ D(r)² + D(μ−r)²." -/
theorem thm_alt_ranks {r : ℕ} (hr : r ≤ μ) : meanSq w r = r := by
  have h1 := meanSq_le hx.price hr
  have h2 := meanSq_le hx.price (Nat.sub_le μ r)
  have h3 := thm_alt_subadditive hx.price (i := r) (j := μ - r) (by omega)
  rw [Nat.add_sub_cancel' hr, hx.top] at h3
  rw [hx.one, mul_one] at h1 h2
  rw [Nat.cast_sub hr] at h2
  linarith

/-- Equality holds for every `a` and every pair `X p q S`, `X p q T` with disjoint `S, T`. -/
theorem thm_alt_equality (p q : GLM (Fin μ)) {S T : Finset (Fin μ)} (hd : Disjoint S T) (a : Mt μ) :
    w a (a + X p q S) ^ 2 + w (a + X p q S) (a + X p q S + X p q T) ^ 2 +
      w (a + X p q S + X p q T) (a + X p q T) ^ 2 + w a (a + X p q T) ^ 2 =
      w a (a + X p q S + X p q T) ^ 2 + w (a + X p q S) (a + X p q T) ^ 2 := by
  have hq := hx.price
  have hc : S.card + T.card ≤ μ := by
    rw [← card_union_of_disjoint hd]
    simpa using card_le_univ (S ∪ T)
  have h4 := thm_alt_mean_defect hx.price hd
  rw [thm_alt_ranks hx hc, thm_alt_ranks hx (by omega : S.card ≤ μ),
    thm_alt_ranks hx (by omega : T.card ≤ μ)] at h4
  push_cast at h4
  rw [sub_self, mul_zero, sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => defect_nonneg hq _ _ _)] at h4
  have h5 := h4 p (mem_univ p)
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => defect_nonneg hq _ _ _)] at h5
  have h6 := h5 q (mem_univ q)
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => defect_nonneg hq _ _ _)] at h6
  have h7 := h6 a (mem_univ a)
  unfold defect at h7
  linarith

/-- Opposite sides of a quadrangle in one frame are equal: `n_{a + W'}(W) = n_a(W)`. -/
theorem thm_alt_opposite (p q : GLM (Fin μ)) {S T : Finset (Fin μ)} (hd : Disjoint S T)
    (a : Mt μ) : nn w (a + X p q T) (X p q S) = nn w a (X p q S) := by
  have h1 := ((thm_alt_quadrangle hx.price a (a + X p q S + X p q T) (a + X p q S)
    (a + X p q T)).2 (thm_alt_equality hx p q hd a).symm).1
  unfold nn
  rw [add_right_comm, hx.price.symm, ← h1]

/-- Squared diagonal formula: `|a+W, a+W'|² = 2n_a(W) + 2n_a(W') − n_a(W+W')`. -/
theorem thm_alt_diagonal (p q : GLM (Fin μ)) {S T : Finset (Fin μ)} (hd : Disjoint S T)
    (a : Mt μ) : w (a + X p q S) (a + X p q T) ^ 2 =
      2 * nn w a (X p q S) + 2 * nn w a (X p q T) - nn w a (X p q S + X p q T) := by
  have h1 := thm_alt_equality hx p q hd a
  have h2 := thm_alt_opposite hx p q hd.symm a
  have h3 := thm_alt_opposite hx p q hd a
  unfold nn at h2 h3 ⊢
  rw [add_right_comm, hx.price.symm] at h3
  rw [← add_assoc]
  linarith

/-! ## The proof of Theorem thm:alt: rank one -/

/-- Additivity of `B_a` on pairwise disjoint index sets in one frame. -/
theorem thm_alt_additive (p q : GLM (Fin μ)) {S₁ S₂ S₃ : Finset (Fin μ)}
    (h12 : Disjoint S₁ S₂) (h13 : Disjoint S₁ S₃) (h23 : Disjoint S₂ S₃) (a : Mt μ) :
    BB w a (X p q S₁) (X p q S₂ + X p q S₃) =
      BB w a (X p q S₁) (X p q S₂) + BB w a (X p q S₁) (X p q S₃) := by
  set M := X p q S₁
  set N := X p q S₂
  set P := X p q S₃
  have e1 := thm_alt_diagonal hx p q (disjoint_union_right.2 ⟨h12, h13⟩) (a + N)
  have e2 := thm_alt_diagonal hx p q (disjoint_union_right.2 ⟨h12.symm, h23⟩) a
  have e3 := thm_alt_diagonal hx p q (disjoint_union_left.2 ⟨h13, h23⟩) a
  rw [X_union p q h23] at e1
  rw [X_union p q h13] at e2
  rw [X_union p q h12] at e3
  have e4 := thm_alt_diagonal hx p q h23 a
  have e5 := thm_alt_opposite hx p q h12 a
  have f1 : nn w (a + N) (N + P) = w (a + N) (a + P) ^ 2 := by
    unfold nn
    rw [add_assoc, add_cancel_left]
  have f2 : nn w (a + N) (M + (N + P)) = w (a + N) (a + (M + P)) ^ 2 := by
    unfold nn
    congr 2
    rw [add_assoc]
    congr 1
    rw [add_left_comm M N P, add_cancel_left]
  have f3 : w (a + N + M) (a + N + (N + P)) = w (a + (M + N)) (a + P) := by
    congr 1
    · rw [add_assoc, add_comm N M]
    · rw [add_assoc, add_cancel_left]
  have f4 : N + (M + P) = M + N + P := by rw [add_left_comm, add_assoc]
  rw [f3, f2, f1, e2, e3, e4, e5, f4] at e1
  unfold BB
  rw [← add_assoc]
  linarith

/-- Reflection identity: `B_{a+V}(V, W') = −B_a(V, W')` for disjoint sets in one frame. -/
theorem thm_alt_reflect (p q : GLM (Fin μ)) {S T : Finset (Fin μ)} (hd : Disjoint S T)
    (a : Mt μ) : BB w (a + X p q S) (X p q S) (X p q T) = - BB w a (X p q S) (X p q T) := by
  have e1 := thm_alt_diagonal hx p q hd a
  have e2 := thm_alt_opposite hx p q hd.symm a
  have f1 : nn w (a + X p q S) (X p q S + X p q T) = w (a + X p q S) (a + X p q T) ^ 2 := by
    unfold nn
    rw [add_assoc, add_cancel_left]
  have f2 : nn w (a + X p q S) (X p q S) = nn w a (X p q S) := by
    unfold nn
    rw [add_assoc, madd_self, add_zero, hx.price.symm]
  unfold BB
  rw [f1, f2, e1, e2]
  ring

end

/-! ### Elementary transvections and frame invariance -/

theorem single_mul_ne {i j k l : Fin μ} (h : j ≠ k) :
    Matrix.single i j (1 : F2) * Matrix.single k l 1 = 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
  refine sum_eq_zero fun x _ => ?_
  by_cases hx : j = x
  · subst hx
    simp [h.symm]
  · simp [hx]

/-- Elementary transvection `1 + E_{i,j}` over `F2`, an involution in `GLM (Fin μ)`. -/
def tv (i j : Fin μ) (hij : i ≠ j) : GLM (Fin μ) :=
  have hsq : Matrix.transvection i j (1 : F2) * Matrix.transvection i j 1 = 1 := by
    simp only [Matrix.transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.one_mul, single_mul_ne hij.symm, add_zero]
    rw [add_assoc, madd_self, add_zero]
  ⟨Matrix.transvection i j 1, Matrix.transvection i j 1, hsq, hsq⟩

theorem tv_inv {i j : Fin μ} (hij : i ≠ j) : (tv i j hij)⁻¹ = tv i j hij := rfl

theorem tv_mul_self {i j : Fin μ} (hij : i ≠ j) : tv i j hij * tv i j hij = 1 :=
  mul_inv_cancel (tv i j hij)

theorem tv_mul_dg {i j : Fin μ} (hij : i ≠ j) {S : Finset (Fin μ)} (hj : j ∉ S) :
    (tv i j hij : Mt μ) * dg S = dg S := by
  rw [tv, Units.val_mk, Matrix.transvection, Matrix.add_mul, Matrix.one_mul]
  suffices Matrix.single i j (1 : F2) * dg S = 0 by rw [this, add_zero]
  ext a b
  simp only [dg, Matrix.mul_diagonal, Matrix.single_apply, Matrix.zero_apply,
    mul_ite, mul_one, mul_zero, ite_eq_right_iff]
  rintro hb ⟨rfl, rfl⟩
  exact absurd hb hj

theorem dg_mul_tv {i j : Fin μ} (hij : i ≠ j) {S : Finset (Fin μ)} (hi : i ∉ S) :
    dg S * (tv i j hij : Mt μ) = dg S := by
  rw [tv, Units.val_mk, Matrix.transvection, Matrix.mul_add, Matrix.mul_one]
  suffices dg S * Matrix.single i j (1 : F2) = 0 by rw [this, add_zero]
  ext a b
  simp only [dg, Matrix.diagonal_mul, Matrix.single_apply, Matrix.zero_apply,
    ite_mul, one_mul, zero_mul, ite_eq_right_iff]
  rintro ha ⟨rfl, rfl⟩
  exact absurd ha hi

theorem tv_mul_dg_pair {i j : Fin μ} (hij : i ≠ j) :
    (tv i j hij : Mt μ) * dg {i, j} = dg {i, j} * (tv i j hij : Mt μ) := by
  rw [tv, Units.val_mk, Matrix.transvection, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one]
  congr 1
  ext a b
  simp only [dg, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply,
    mem_insert, mem_singleton]
  by_cases h : i = a ∧ j = b <;> simp [h]

theorem X_tv_right (p q : GLM (Fin μ)) {i j : Fin μ} (hij : i ≠ j) {S : Finset (Fin μ)}
    (hj : j ∉ S) : X (p * tv i j hij) q S = X p q S := by
  rw [X, Units.val_mul, Matrix.mul_assoc (p : Mt μ), tv_mul_dg hij hj, X]

theorem X_tv_left (p q : GLM (Fin μ)) {i j : Fin μ} (hij : i ≠ j) {S : Finset (Fin μ)}
    (hi : i ∉ S) : X p (tv i j hij * q) S = X p q S := by
  rw [X, Units.val_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (p : Mt μ), dg_mul_tv hij hi, X]

theorem X_tv_pair_eq (p q : GLM (Fin μ)) {i j : Fin μ} (hij : i ≠ j) :
    X (p * tv i j hij) q {i, j} = X p (tv i j hij * q) {i, j} := by
  rw [X, X, Units.val_mul, Units.val_mul, Matrix.mul_assoc (p : Mt μ), tv_mul_dg_pair hij,
    ← Matrix.mul_assoc (p : Mt μ), Matrix.mul_assoc]

theorem X_tv_pair_conj (p q : GLM (Fin μ)) {i j : Fin μ} (hij : i ≠ j) :
    X (p * tv i j hij) (tv i j hij * q) {i, j} = X p q {i, j} := by
  rw [X_tv_pair_eq p (tv i j hij * q) hij, ← mul_assoc, tv_mul_self hij, one_mul]

theorem X_tv_swap (p q : GLM (Fin μ)) {i j : Fin μ} (hij : i ≠ j) :
    let s := tv i j hij * tv j i hij.symm * tv i j hij
    X (p * s) (s * q) {i} = X p q {j} := by
  intro s
  have dgs : ∀ k : Fin μ, (dg {k} : Mt μ) = Matrix.single k k 1 := fun k => by
    ext a b
    simp only [dg, Matrix.diagonal_apply, mem_singleton, Matrix.single_apply]
    rcases eq_or_ne a k with rfl | h
    · simp
    · simp [h, h.symm]
  have h1 : (s : Mt μ) * Matrix.single i i 1 = Matrix.single j i 1 := by
    simp only [s, tv, Units.val_mul, Matrix.transvection,
      Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.single_mul_single_same,
      single_mul_ne hij.symm, mul_one, add_zero]
    rw [add_comm (Matrix.single j i 1), add_cancel_left]
  have h2 : Matrix.single j i 1 * (s : Mt μ) = Matrix.single j j 1 := by
    have h2a : Matrix.single j i 1 * ((tv i j hij : Mt μ) * (tv j i hij.symm : Mt μ)) =
        Matrix.single j j 1 := by
      simp only [tv, Matrix.transvection, ← Matrix.mul_assoc, Matrix.mul_add,
        Matrix.add_mul, Matrix.single_mul_single_same,
        single_mul_ne hij, mul_one, zero_add]
      rw [add_right_comm, madd_self, zero_add]
    calc Matrix.single j i 1 * (s : Mt μ)
        = (Matrix.single j i 1 * ((tv i j hij : Mt μ) * (tv j i hij.symm : Mt μ))) *
            (tv i j hij : Mt μ) := by simp only [s, Units.val_mul, Matrix.mul_assoc]
      _ = dg {j} * (tv i j hij : Mt μ) := by rw [h2a, dgs]
      _ = Matrix.single j j 1 := by rw [dg_mul_tv hij (by simpa using hij), dgs]
  rw [X, X, Units.val_mul, Units.val_mul]
  calc (p : Mt μ) * (s : Mt μ) * dg {i} * ((s : Mt μ) * (q : Mt μ))
      = (p : Mt μ) * (((s : Mt μ) * Matrix.single i i 1) * (s : Mt μ)) * (q : Mt μ) := by
          rw [dgs]; simp only [Matrix.mul_assoc]
    _ = (p : Mt μ) * dg {j} * (q : Mt μ) := by rw [h1, h2, dgs]

/-- Every invertible matrix over `F2` is a product of elementary transvections `tv`. -/
theorem GLM_tv_ind {P : GLM (Fin μ) → Prop} (h1 : P 1)
    (hstep : ∀ p i j (hij : i ≠ j), P p → P (p * tv i j hij)) (p : GLM (Fin μ)) : P p := by
  obtain ⟨L, L', D, hM⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec (p : Mt μ)
  have hL : ∀ L : List (Matrix.TransvectionStruct (Fin μ) F2),
      ∃ u : GLM (Fin μ), (u : Mt μ) = (L.map Matrix.TransvectionStruct.toMatrix).prod ∧
        ∀ g, P g → P (g * u) := by
    intro L
    induction L with
    | nil => exact ⟨1, by simp, fun g hg => by simpa using hg⟩
    | cons t L ih =>
      obtain ⟨u, hu, hPu⟩ := ih
      have hc : ∀ a : F2, a = 0 ∨ a = 1 := by decide
      rcases hc t.c with h0 | h1c
      · refine ⟨u, ?_, hPu⟩
        rw [List.map_cons, List.prod_cons, Matrix.TransvectionStruct.toMatrix, h0,
          Matrix.transvection_zero, one_mul, hu]
      · refine ⟨tv t.i t.j t.hij * u, ?_, fun g hg => ?_⟩
        · rw [Units.val_mul, List.map_cons, List.prod_cons, hu,
            Matrix.TransvectionStruct.toMatrix, h1c]
          rfl
        · rw [← mul_assoc]
          exact hPu _ (hstep g t.i t.j t.hij hg)
  obtain ⟨u, hu, hPu⟩ := hL L
  obtain ⟨v, hv, hPv⟩ := hL L'
  rw [← hu, ← hv] at hM
  have hD : Matrix.diagonal D = 1 := by
    have hEq : ((u⁻¹ * p * v⁻¹ : GLM (Fin μ)) : Mt μ) = Matrix.diagonal D := by
      simp only [Units.val_mul, hM]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
        Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    have hd : IsUnit (∏ i, D i) := by
      rw [← Matrix.det_diagonal, ← hEq]
      exact (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : D i ≠ 0 := fun h0 => not_isUnit_zero (prod_eq_zero (mem_univ i) h0 ▸ hd)
      have h2 : ∀ a : F2, a ≠ 0 → a = 1 := by decide
      simp [h2 (D i) hne]
    · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  rw [hD, mul_one] at hM
  have hp : p = u * v := Units.ext hM
  rw [hp]
  exact hPv u (by simpa using hPu 1 h1)

/-- Elementary 2×2 transvection invariance: if `Φ` is additive on `{i}, {j}` in all frames sharing
`X p q S₀`, then `Φ` is unchanged by an elementary transvection `tv i j` on `q` or `p`. -/
theorem thm_alt_tv_inv {Φ : Mt μ → ℝ} {S₀ : Finset (Fin μ)} {p q : GLM (Fin μ)}
    {i j : Fin μ} (hij : i ≠ j) (hi : i ∉ S₀) (hj : j ∉ S₀)
    (hΦ : ∀ p' q' : GLM (Fin μ), X p' q' S₀ = X p q S₀ →
      Φ (X p' q' {i, j}) = Φ (X p' q' {i}) + Φ (X p' q' {j})) :
    Φ (X p (tv i j hij * q) {i}) = Φ (X p q {i}) ∧
      Φ (X (p * tv i j hij) q {j}) = Φ (X p q {j}) := by
  set T := tv i j hij
  have e1 := hΦ p q rfl
  have e2 := hΦ (p * T) (T * q) (by rw [X_tv_left _ _ hij hi, X_tv_right _ _ hij hj])
  have e3 := hΦ (p * T) q (X_tv_right p q hij hj)
  have e4 := hΦ p (T * q) (X_tv_left p q hij hi)
  have hji : j ∉ ({i} : Finset (Fin μ)) := by simpa using hij.symm
  have hij' : i ∉ ({j} : Finset (Fin μ)) := by simpa using hij
  rw [X_tv_pair_conj p q hij, X_tv_right p (T * q) hij hji, X_tv_left (p * T) q hij hij'] at e2
  rw [X_tv_right p q hij (S := {i}) hji] at e3
  rw [← X_tv_pair_eq p q hij, X_tv_left p q hij (S := {j}) hij'] at e4
  constructor <;> linarith

/-- `Φ` takes the same value at the units `i` and `j` of a frame, by the swap of `i` and `j`
as a product of three transvections. -/
theorem thm_alt_swap {Φ : Mt μ → ℝ} {S₀ : Finset (Fin μ)} {p q : GLM (Fin μ)}
    {i j : Fin μ} (hij : i ≠ j) (hi : i ∉ S₀) (hj : j ∉ S₀)
    (hΦ : ∀ p' q' : GLM (Fin μ), X p' q' S₀ = X p q S₀ →
      Φ (X p' q' {i, j}) = Φ (X p' q' {i}) + Φ (X p' q' {j})) :
    Φ (X p q {i}) = Φ (X p q {j}) := by
  set T₁ := tv i j hij
  set T₂ := tv j i hij.symm
  set s := T₁ * T₂ * T₁
  have hL : ∀ p' q', X p' q' S₀ = X p q S₀ → Φ (X p' (T₁ * q') {i}) = Φ (X p' q' {i}) :=
    fun p' q' hs => (thm_alt_tv_inv hij hi hj fun a b hab => hΦ a b (hab.trans hs)).1
  have hR : ∀ p' q', X p' q' S₀ = X p q S₀ → Φ (X (p' * T₂) q' {i}) = Φ (X p' q' {i}) := by
    intro p' q' hs
    refine (thm_alt_tv_inv hij.symm hj hi fun a b hab => ?_).2
    rw [pair_comm, hΦ a b (hab.trans hs), add_comm]
  have hs1 : X p (T₂ * (T₁ * q)) S₀ = X p q S₀ := by
    rw [X_tv_left _ _ hij.symm hj, X_tv_left _ _ hij hi]
  have hs2 : X (p * T₁) (s * q) S₀ = X p q S₀ := by
    rw [X_tv_right _ _ hij hj]
    simp only [s, mul_assoc]
    rw [X_tv_left _ _ hij hi, hs1]
  have hji : j ∉ ({i} : Finset (Fin μ)) := by simpa using hij.symm
  calc Φ (X p q {i})
      = Φ (X p (T₁ * q) {i}) := (hL p q rfl).symm
    _ = Φ (X p (T₂ * (T₁ * q)) {i}) := by rw [X_tv_left p (T₁ * q) hij.symm hji]
    _ = Φ (X p (s * q) {i}) := by
        simpa [s, mul_assoc] using (hL p (T₂ * (T₁ * q)) hs1).symm
    _ = Φ (X (p * T₁) (s * q) {i}) := by rw [X_tv_right p (s * q) hij hji]
    _ = Φ (X (p * T₁ * T₂) (s * q) {i}) := (hR (p * T₁) (s * q) hs2).symm
    _ = Φ (X (p * s) (s * q) {i}) := by
        rw [show p * s = p * T₁ * T₂ * T₁ from by simp [s, mul_assoc],
          X_tv_right (p * T₁ * T₂) (s * q) hij hji]
    _ = Φ (X p q {j}) := by rw [X_tv_swap p q hij]

section

variable (hx : Extremal K w) (hμ : 3 ≤ μ)
include hx hμ

/-- `B_a` vanishes on two different units `X p q {i}`, `X p q {j}` of one frame `(p, q)`. -/
theorem thm_alt_orthogonal (a : Mt μ) (p q : GLM (Fin μ)) {i j : Fin μ} (hij : i ≠ j) :
    BB w a (X p q {i}) (X p q {j}) = 0 := by
  have hcard : ({i, j} : Finset (Fin μ)).card < (univ : Finset (Fin μ)).card := by
    rw [card_univ, Fintype.card_fin]
    have := card_le_two (a := i) (b := j)
    omega
  obtain ⟨k, -, hk⟩ := exists_mem_notMem_of_card_lt_card hcard
  rw [mem_insert, mem_singleton, not_or] at hk
  have hki : k ≠ i := hk.1
  have hkj : k ≠ j := hk.2
  have eq_pair : ∀ (b : Mt μ) {r s t : Fin μ}, r ≠ s → r ≠ t → s ≠ t →
      BB w b (X p q {r}) (X p q {s}) = BB w b (X p q {r}) (X p q {t}) := by
    intro b r s t hrs hrt hst
    refine thm_alt_swap (Φ := BB w b (X p q {r})) (S₀ := {r}) hst (by simpa using hrs.symm)
      (by simpa using hrt.symm) fun p' q' hEq => ?_
    rw [← hEq, show ({s, t} : Finset (Fin μ)) = {s} ∪ {t} from rfl,
      X_union p' q' (by simpa using hst)]
    exact thm_alt_additive hx p' q' (by simpa using hrs) (by simpa using hrt)
      (by simpa using hst) b
  have h1 : ∀ b, BB w b (X p q {k}) (X p q {i}) = BB w b (X p q {i}) (X p q {j}) := fun b => by
    rw [BB_comm, eq_pair b hki.symm hij hkj]
  have h2 : ∀ b, BB w b (X p q {k}) (X p q {j}) = BB w b (X p q {i}) (X p q {j}) := fun b => by
    rw [BB_comm, eq_pair b hkj.symm hij.symm hki, BB_comm]
  have s1 := thm_alt_reflect hx p q (by simpa using hij : Disjoint ({i} : Finset (Fin μ)) {j}) a
  have s2 := thm_alt_reflect hx p q
    (by simpa using hij.symm : Disjoint ({j} : Finset (Fin μ)) {i}) (a + X p q {i})
  rw [BB_comm, BB_comm _ (X p q {j})] at s2
  have two : ∀ b, BB w b (X p q {i} + X p q {j}) (X p q {k}) =
      2 * BB w b (X p q {i}) (X p q {j}) := fun b => by
    rw [BB_comm, thm_alt_additive hx p q (by simpa using hki) (by simpa using hkj)
      (by simpa using hij), h1 b, h2 b]
    ring
  have s3 := thm_alt_reflect hx p q (S := {i, j}) (T := {k}) (by simp [hki, hkj]) a
  rw [show ({i, j} : Finset (Fin μ)) = {i} ∪ {j} from rfl,
    X_union p q (by simpa using hij), two, two, ← add_assoc, s2, s1] at s3
  linarith

/-- So n_a(p·dg(S)·q) is the sum of the n_a(p·dg{i}·q) over i in S. -/
theorem nn_X (a : Mt μ) (p q : GLM (Fin μ)) (S : Finset (Fin μ)) :
    nn w a (X p q S) = ∑ i ∈ S, nn w a (X p q {i}) := by
  induction S using Finset.induction_on with
  | empty => simp [nn, X_empty, hx.price.self]
  | insert i S hi ih =>
    have h1 : BB w a (X p q {i}) (X p q S) = 0 := by
      -- Drop the outer induction hypothesis before inducting on `S` again.
      clear ih
      induction S using Finset.induction_on with
      | empty => simp [BB, nn, X_empty, hx.price.self]
      | insert j S hj ih =>
        rw [mem_insert, not_or] at hi
        have hd : Disjoint {j} S := by simpa using hj
        rw [insert_eq, X_union p q hd, thm_alt_additive hx p q (by simpa using hi.1)
          (by simpa using hi.2) hd, ih hi.2, thm_alt_orthogonal hx hμ a p q hi.1, add_zero]
    unfold BB at h1
    rw [sum_insert hi, insert_eq, X_union p q (by simpa using hi), ← ih]
    linarith

/-- `n_a` takes a single value on all rank-one matrices `X p q {i}`. -/
theorem thm_alt_one_value (a : Mt μ) (p q : GLM (Fin μ)) (i : Fin μ) :
    nn w a (X p q {i}) = nn w a (dg {⟨0, by omega⟩}) := by
  have hpair : ∀ (p' q' : GLM (Fin μ)) {r s : Fin μ} (hrs : r ≠ s),
      nn w a (X p' q' {r, s}) = nn w a (X p' q' {r}) + nn w a (X p' q' {s}) := by
    intro p' q' r s hrs
    rw [nn_X hx hμ, sum_pair hrs]
  have hR : ∀ (p' q' : GLM (Fin μ)) (r s : Fin μ) (hrs : r ≠ s) (k : Fin μ),
      nn w a (X (p' * tv r s hrs) q' {k}) = nn w a (X p' q' {k}) := by
    intro p' q' r s hrs k
    by_cases hks : k = s
    · subst hks
      exact (thm_alt_tv_inv (Φ := nn w a) (S₀ := ∅) hrs (notMem_empty _) (notMem_empty _)
        fun a' b' _ => hpair a' b' hrs).2
    · rw [X_tv_right p' q' hrs (by simpa using Ne.symm hks)]
  have hL : ∀ (p' q' : GLM (Fin μ)) (r s : Fin μ) (hrs : r ≠ s) (k : Fin μ),
      nn w a (X p' (tv r s hrs * q') {k}) = nn w a (X p' q' {k}) := by
    intro p' q' r s hrs k
    by_cases hkr : k = r
    · subst hkr
      exact (thm_alt_tv_inv (Φ := nn w a) (S₀ := ∅) hrs (notMem_empty _) (notMem_empty _)
        fun a' b' _ => hpair a' b' hrs).1
    · rw [X_tv_left p' q' hrs (by simpa using Ne.symm hkr)]
  have hp : nn w a (X p q {i}) = nn w a (X 1 q {i}) :=
    GLM_tv_ind (P := fun g => nn w a (X g q {i}) = nn w a (X 1 q {i}))
      rfl (fun p' r s hrs ih => by rw [hR p' q r s hrs i, ih]) p
  have hq : nn w a (X 1 q {i}) = nn w a (X 1 1 {i}) := by
    have hinv : ∀ g : GLM (Fin μ), nn w a (X 1 g⁻¹ {i}) = nn w a (X 1 1 {i}) :=
      GLM_tv_ind (P := fun g => nn w a (X 1 g⁻¹ {i}) = nn w a (X 1 1 {i}))
        (by simp) fun g r s hrs ih => by
          rw [mul_inv_rev, tv_inv, hL 1 g⁻¹ r s hrs i, ih]
    simpa using hinv q⁻¹
  rw [hp, hq]
  by_cases hi0 : i = ⟨0, by omega⟩
  · subst hi0
    rw [X_one]
  · rw [thm_alt_swap (Φ := nn w a) (S₀ := ∅) hi0 (notMem_empty _) (notMem_empty _)
      fun a' b' _ => hpair a' b' hi0, X_one]

/-- `n_a` at the first diagonal unit does not depend on the base point `a`. -/
theorem thm_alt_base_point (a b : Mt μ) :
    nn w a (dg {⟨0, by omega⟩}) = nn w b (dg {⟨0, by omega⟩}) := by
  have shift : ∀ (c : Mt μ) (p q : GLM (Fin μ)) (i : Fin μ),
      nn w (c + X p q {i}) (dg {⟨0, by omega⟩}) = nn w c (dg {⟨0, by omega⟩}) := by
    intro c p q i
    set j : Fin μ := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hji : j ≠ i := by
      simp only [j]
      split_ifs with h
      · rw [h]
        simp [Fin.ext_iff]
      · exact Ne.symm h
    rw [← thm_alt_one_value hx hμ (c + X p q {i}) p q j, ← thm_alt_one_value hx hμ c p q j]
    exact thm_alt_opposite hx p q (by simpa using hji) c
  obtain ⟨p, q, S, hS⟩ := exists_X (b + a)
  have h1 : ∀ S : Finset (Fin μ),
      nn w (b + X p q S) (dg {⟨0, by omega⟩}) = nn w b (dg {⟨0, by omega⟩}) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [X_empty, add_zero]
    | insert j S hj ih =>
      rw [insert_eq, union_comm, X_union p q (by simpa using hj), ← add_assoc, shift, ih]
  rw [← h1 S, ← hS, add_cancel_left]

/-- Every rank-one step has squared length `1`, since `D(1)² = 1`. -/
theorem thm_alt_rank_one (a : Mt μ) (p q : GLM (Fin μ)) (i : Fin μ) :
    nn w a (X p q {i}) = 1 := by
  set z : Mt μ := dg {⟨0, by omega⟩}
  have all : ∀ (b V : Mt μ), V.rank = 1 → nn w b V = nn w 0 z := by
    intro b V hV
    obtain ⟨p', q', S, rfl⟩ := exists_X V
    obtain ⟨j, rfl⟩ := card_eq_one.1 (rank_X p' q' S ▸ hV)
    rw [thm_alt_one_value hx hμ b p' q' j, thm_alt_base_point hx hμ b 0]
  have hn : (0 : ℝ) < ((univ : Finset (Mt μ)).filter fun W => W.rank = 1).card := by
    exact_mod_cast card_pos.2 ⟨z, mem_filter.2 ⟨mem_univ _, by simp [z, rank_dg]⟩⟩
  have h1 := hx.one
  have h5 : ∑ b : Mt μ, ∑ V ∈ (univ : Finset (Mt μ)).filter (fun V => V.rank = 1),
      w b (b + V) ^ 2 =
      ∑ _b : Mt μ, ∑ _V ∈ (univ : Finset (Mt μ)).filter (fun V => V.rank = 1), nn w 0 z :=
    sum_congr rfl fun b _ => sum_congr rfl fun V hV => all b V (mem_filter.1 hV).2
  rw [meanSq, h5] at h1
  simp only [sum_const, card_univ, nsmul_eq_mul] at h1
  rw [← mul_assoc, mul_div_cancel_left₀ _ (by positivity)] at h1
  rw [thm_alt_one_value hx hμ a p q i, thm_alt_base_point hx hμ a 0, h1]

/-- "Hence |a, a'|² = rk(a − a')." -/
theorem thm_alt_rank (a a' : Mt μ) : w a a' ^ 2 = (a - a').rank := by
  have e : a - a' = a + a' := by
    ext i j
    exact CharTwo.sub_eq_add _ _
  obtain ⟨p, q, S, hS⟩ := exists_X (a + a')
  have h1 : w a a' ^ 2 = nn w a (a + a') := by rw [nn, add_cancel_left]
  rw [h1, e, hS, rank_X, nn_X hx hμ, sum_congr rfl fun i _ => thm_alt_rank_one hx hμ a p q i]
  simp

end

/-! ## The proof of Theorem thm:alt: a solid cube -/

section Cube

variable {Y : Type} [MetricSpace Y] [Cat.CN Y]

/-- Points of the solid cube [0,1]^μ whose coordinates from `k` on are 0 or 1. -/
def cubePts (μ k : ℕ) : Set (Fin μ → ℝ) :=
  {x | ∀ i, (0 ≤ x i ∧ x i ≤ 1) ∧ (k ≤ i.1 → x i = 0 ∨ x i = 1)}

theorem cubePts_update {k : ℕ} (hk : k < μ) {x : Fin μ → ℝ} (hx : x ∈ cubePts μ (k + 1)) {t : ℝ}
    (ht : t = 0 ∨ t = 1) : Function.update x ⟨k, hk⟩ t ∈ cubePts μ k := by
  intro i
  by_cases hi : i = ⟨k, hk⟩
  · subst hi
    rw [Function.update_self]
    rcases ht with rfl | rfl <;> simp
  · rw [Function.update_of_ne hi]
    refine ⟨(hx i).1, fun h => (hx i).2 ?_⟩
    have : i.1 ≠ k := fun h2 => hi (Fin.ext h2)
    omega

/-- "Fill it one coordinate at a time": if points f(S) of a CAT(0) space have the distances of the vertices of the cube, then
there is an isometric map F of the solid cube [0,1]^μ into the space (it extends the map that sends the vertex with the
coordinates 1 on S and 0 elsewhere to f(S); only its isometry is stated). -/
theorem thm_alt_cube (f : Finset (Fin μ) → Y) (hf : ∀ S T, dist (f S) (f T) ^ 2 = (symmDiff S T).card) :
    ∃ F : (Fin μ → ℝ) → Y, ∀ x y : Fin μ → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
        (∀ i, 0 ≤ y i ∧ y i ≤ 1) → dist (F x) (F y) ^ 2 = ∑ i, (x i - y i) ^ 2 := by
  classical
  have key : ∀ k ≤ μ, ∃ F : (Fin μ → ℝ) → Y, ∀ x ∈ cubePts μ k, ∀ y ∈ cubePts μ k,
      dist (F x) (F y) ^ 2 = ∑ i, (x i - y i) ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun x => f (univ.filter fun i => x i = 1), fun x hx y hy => ?_⟩
      rw [hf, card_eq_sum_ones, Nat.cast_sum, ← sum_filter_add_sum_filter_not univ
        (fun i => i ∈ symmDiff (univ.filter fun i => x i = 1) (univ.filter fun i => y i = 1))
        (fun i => (x i - y i) ^ 2)]
      rw [sum_eq_zero (s := univ.filter fun i => ¬ _), add_zero, filter_mem_eq_inter, univ_inter]
      · refine sum_congr rfl fun i hi => ?_
        simp only [mem_symmDiff, mem_filter, mem_univ, true_and] at hi
        rcases (hx i).2 (Nat.zero_le _) with h1 | h1 <;> rcases (hy i).2 (Nat.zero_le _) with h2 | h2
          <;> simp [h1, h2] at hi ⊢
      · intro i hi
        simp only [mem_filter, mem_univ, true_and, mem_symmDiff] at hi
        rcases (hx i).2 (Nat.zero_le _) with h1 | h1 <;> rcases (hy i).2 (Nat.zero_le _) with h2 | h2
          <;> simp [h1, h2] at hi ⊢
    | succ k ih =>
      intro hk
      -- "Lemma lem:toolkit (f), applied to opposite edges in the new direction, shows that the map
      -- stays isometric"
      obtain ⟨F, hF⟩ := ih (by omega)
      replace hk : k < μ := by omega
      set c : Fin μ := ⟨k, hk⟩
      -- the point at z_c on the edge in the new direction, by Lemma lem:toolkit (a)
      have hγ : ∀ z : Fin μ → ℝ, ∃ γ : Y, 0 ≤ z c ∧ z c ≤ 1 →
          Cat.IsPt (F (Function.update z c 0)) (F (Function.update z c 1)) (z c) γ := by
        intro z
        by_cases hz : 0 ≤ z c ∧ z c ≤ 1
        · obtain ⟨γ, h⟩ :=
            lem_toolkit_a_isPt (F (Function.update z c 0)) (F (Function.update z c 1)) hz.1 hz.2
          exact ⟨γ, fun _ => h⟩
        · exact ⟨F z, fun h => absurd h hz⟩
      choose F' hF' using hγ
      refine ⟨F', fun x hx y hy => ?_⟩
      have hsum : ∀ (x y : Fin μ → ℝ) (s t : ℝ), ∑ i, (Function.update x c s i -
          Function.update y c t i) ^ 2 = (s - t) ^ 2 + ∑ i ∈ univ.erase c, (x i - y i) ^ 2 := by
        intro x y s t
        rw [← add_sum_erase univ _ (mem_univ c), Function.update_self, Function.update_self]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (ne_of_mem_erase hi), Function.update_of_ne (ne_of_mem_erase hi)]
      have hD : ∀ {x y : Fin μ → ℝ} (_ : x ∈ cubePts μ (k + 1)) (_ : y ∈ cubePts μ (k + 1))
          (s t : ℝ)
          (_ : s = 0 ∨ s = 1) (_ : t = 0 ∨ t = 1), dist (F (Function.update x c s))
            (F (Function.update y c t)) ^ 2 =
              (s - t) ^ 2 + ∑ i ∈ univ.erase c, (x i - y i) ^ 2 := by
        intro x y hx hy s t hs ht
        rw [hF _ (cubePts_update hk hx hs) _ (cubePts_update hk hy ht), hsum]
      set E := ∑ i ∈ univ.erase c, (x i - y i) ^ 2 with hE
      have d1 : dist (F (Function.update x c 0)) (F (Function.update x c 1)) ^ 2 = 1 := by
        rw [hD hx hx 0 1 (Or.inl rfl) (Or.inr rfl)]
        simp
      have d2 : dist (F (Function.update y c 0)) (F (Function.update y c 1)) ^ 2 = 1 := by
        rw [hD hy hy 0 1 (Or.inl rfl) (Or.inr rfl)]
        simp
      have d3 : dist (F (Function.update x c 1)) (F (Function.update y c 1)) ^ 2 = E := by
        rw [hD hx hy 1 1 (Or.inr rfl) (Or.inr rfl)]
        simp [hE]
      have d4 : dist (F (Function.update x c 0)) (F (Function.update y c 0)) ^ 2 = E := by
        rw [hD hx hy 0 0 (Or.inl rfl) (Or.inl rfl)]
        simp [hE]
      have d5 : dist (F (Function.update x c 0)) (F (Function.update y c 1)) ^ 2 = 1 + E := by
        rw [hD hx hy 0 1 (Or.inl rfl) (Or.inr rfl)]
        simp [hE]
      have d6 : dist (F (Function.update x c 1)) (F (Function.update y c 0)) ^ 2 = 1 + E := by
        rw [hD hx hy 1 0 (Or.inr rfl) (Or.inl rfl)]
        simp [hE]
      have h := lem_toolkit_f_isPt rfl
        ((pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (d2.trans d1.symm))
        ((pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (d3.trans d4.symm)) rfl
        (by linarith) (by linarith)
        (hx c).1.1 (hx c).1.2 (hy c).1.1 (hy c).1.2 (hF' x (hx c).1) (hF' y (hy c).1)
      rw [h, d4, d1, ← add_sum_erase univ _ (mem_univ c), ← hE]
      ring
  obtain ⟨F, hF⟩ := key μ le_rfl
  refine ⟨F, fun x y hx hy => hF x (fun i => ⟨hx i, fun h => ?_⟩) y (fun i => ⟨hy i, fun h => ?_⟩)⟩
  · exact absurd i.2 (by omega)
  · exact absurd i.2 (by omega)

end Cube

theorem dg_sub_dg (S T : Finset (Fin μ)) : (dg S - dg T : Mt μ) = dg (symmDiff S T) := by
  ext i j
  simp only [dg, Matrix.sub_apply, Matrix.diagonal_apply, mem_symmDiff]
  grind

/-- "The diagonal 0/1 matrices now form the vertices of a Euclidean cube [0,1]^μ in a price space." -/
theorem thm_alt_vertices (hrk : ∀ a a' : Mt μ, w a a' ^ 2 = (a - a').rank) (S T : Finset (Fin μ)) :
    w (dg S) (dg T) ^ 2 = (symmDiff S T).card := by
  rw [hrk, dg_sub_dg, rank_dg]

/-- "Every finite Euclidean configuration of dimension at most μ is, up to translation and scale, a subset of the cube,
hence a price." -/
theorem thm_alt_euclidean (hK : ¬ Contracting K) (hμ : 3 ≤ μ) {k : ℕ} (hk : k ≤ μ) (V : Type) [Finite V]
    (E : V → EuclideanSpace ℝ (Fin k)) : IsPrice K fun a b => dist (E a) (E b) := by
  -- "Suppose we are not in the contracting case and fix μ ≥ 3. We show that some price is
  -- exactly the square root of the rank of the difference."
  obtain ⟨w, hx⟩ := thm_alt_extremal hK (by omega : 2 ≤ μ)
  obtain ⟨Y, _, _, f, hY, hf⟩ := prop_space hx.price
  obtain ⟨F, hF⟩ := thm_alt_cube (fun S => f (dg S))
    (fun S T => by rw [hf]; exact thm_alt_vertices (thm_alt_rank hx hμ) S T)
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ v i, |E v i| ≤ R := by
    cases nonempty_fintype V
    refine ⟨1 + ∑ v, ∑ i, |E v i|, ?_, fun v i => ?_⟩
    · positivity
    · have h1 := single_le_sum (f := fun i => |E v i|) (fun _ _ => abs_nonneg _) (mem_univ i)
      have h2 := single_le_sum (f := fun v => ∑ i, |E v i|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ v)
      simp only at h1 h2
      linarith
  let g : V → Fin μ → ℝ := fun v i => if hi : i.1 < k then (E v ⟨i.1, hi⟩ + R) / (2 * R) else 0
  have hg : ∀ v i, 0 ≤ g v i ∧ g v i ≤ 1 := by
    intro v i
    simp only [g]
    split_ifs with hi
    · have := abs_le.1 (hR v ⟨i.1, hi⟩)
      constructor
      · exact div_nonneg (by linarith) (by linarith)
      · rw [div_le_one (by linarith)]
        linarith
    · exact ⟨le_rfl, zero_le_one⟩
  have hdist : ∀ u v, dist (E u) (E v) = 2 * R * dist (F (g u)) (F (g v)) := by
    intro u v
    have h1 := hF (g u) (g v) (hg u) (hg v)
    have h2 : ∑ i, (g u i - g v i) ^ 2 = (1 / (2 * R)) ^ 2 * dist (E u) (E v) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), mul_sum]
      have h3 : ∀ i : Fin μ, (g u i - g v i) ^ 2 = if hi : i.1 < k then
          (1 / (2 * R)) ^ 2 * dist (E u ⟨i.1, hi⟩) (E v ⟨i.1, hi⟩) ^ 2 else 0 := by
        intro i
        simp only [g]
        split_ifs with hi
        · rw [Real.dist_eq, sq_abs]
          field_simp
          ring
        · simp
      rw [sum_congr rfl fun i _ => h3 i]
      have h4 := Fin.sum_univ_eq_sum_range (fun j => if hj : j < k then
          (1 / (2 * R)) ^ 2 * dist (E u ⟨j, hj⟩) (E v ⟨j, hj⟩) ^ 2 else 0) μ
      have h5 := Fin.sum_univ_eq_sum_range (fun j => if hj : j < k then
          (1 / (2 * R)) ^ 2 * dist (E u ⟨j, hj⟩) (E v ⟨j, hj⟩) ^ 2 else 0) k
      rw [h4, sum_subset (s₁ := range k) (s₂ := range μ) (range_subset_range.2 hk)
        (fun j _ hj => by rw [mem_range] at hj; rw [dif_neg hj]) |>.symm, ← h5]
      refine sum_congr rfl fun i _ => ?_
      rw [dif_pos i.2]
    rw [h2] at h1
    have h3 : dist (F (g u)) (F (g v)) = 1 / (2 * R) * dist (E u) (E v) := by
      refine (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
      rw [h1, mul_pow]
    rw [h3]
    field_simp
  have h1 := (hY.comp fun v => F (g v)).smul (c := 2 * R) (by positivity)
  -- `grind` rewrites the distance `dist (E a) (E b)` by `hdist` and closes with `h1`
  grind

end Paper
