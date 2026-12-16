module

public import GaussianBAI.Base.Main
public import GaussianBAI.Base.Small
public import GaussianBAI.Base.Complete
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Common definitions for Fixed-Budget Gaussian Best Arm Identification

This module bridges the base variance formalization (`GaussianBAI.Base`) with
the small-arm (`K = 3, 4`) theorems. In `GaussianBAI.Base`, `column p M j`
is the full column variance `Var_p(M_{·, j})` and `target K = (K - 1) / K^2`.
Here we define the half-variance `halfVar p M j = Var_p(M_{·, j}) / 2` and
the reference benchmark `benchmark K = (K - 1) / (2 * K^2)` matching the
unit-variance Gaussian KL divergence `KL(N(μ, 1) || N(ν, 1)) = (μ - ν)^2 / 2`.
-/

@[expose] public section
noncomputable section

namespace GaussianBAI

open Finset
open GaussianBAI.Base

variable {I : Type} [Fintype I]

/-- Half-variance of column `j` under probability weights `p`. -/
def halfVar (p : I → ℝ) (M : I → I → ℝ) (j : I) : ℝ :=
  column p M j / 2

/-- Reference Gaussian FB-BAI exponent `B_K = (K - 1) / (2 * K^2)`. -/
def benchmark (K : ℕ) : ℝ :=
  target K / 2

/-- `p` lies in the probability simplex `Δ_I`. -/
def Simplex (p : I → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- Single-cutoff set `S_1(c)`: either `max_i p_i ≤ c` or some coordinate equals `c`. -/
def InS1Cut (c : ℝ) (p : I → ℝ) : Prop :=
  Simplex p ∧ ((∀ i, p i ≤ c) ∨ ∃ i, p i = c)

/-- Unit-gap Gaussian instance matrix: diagonal dominates off-diagonal by at least `1`. -/
abbrev UnitGap (M : I → I → ℝ) : Prop :=
  Gap M

lemma benchmark_eq (K : ℕ) : benchmark K = ((K : ℝ) - 1) / (2 * (K : ℝ) ^ 2) := by
  unfold benchmark target
  ring

lemma halfVar_nonneg {p : I → ℝ} {M : I → I → ℝ} (hp : ∀ i, 0 ≤ p i) (j : I) :
    0 ≤ halfVar p M j := by
  unfold halfVar column
  apply div_nonneg
  · exact sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  · norm_num

/-- Variance is minimized at the mean: for any center `v`, `∑ p_i (X_i - mean)^2 ≤ ∑ p_i (X_i - v)^2`. -/
lemma var_le_center {p X : I → ℝ} (hs : ∑ i, p i = 1) (v : ℝ) :
    (∑ i, p i * (X i - ∑ k, p k * X k) ^ 2) ≤ ∑ i, p i * (X i - v) ^ 2 := by
  let m := ∑ k, p k * X k
  have hid (i : I) :
      p i * (X i - v) ^ 2 =
        p i * (X i - m) ^ 2 + 2 * (m - v) * (p i * X i) + p i * (v ^ 2 - m ^ 2) := by
    ring
  have hsum : ∑ i, p i * (X i - v) ^ 2 =
      (∑ i, p i * (X i - m) ^ 2) + (m - v) ^ 2 := by
    simp_rw [hid, sum_add_distrib, ← mul_sum, ← sum_mul, hs]
    change (∑ i, p i * (X i - m) ^ 2) + 2 * (m - v) * m + 1 * (v ^ 2 - m ^ 2) = _
    ring
  linarith [sq_nonneg (m - v)]

/-- Variance is minimized at the mean: for any center `v`, `halfVar p M j ≤ (1/2) ∑ p_i (M_{ij} - v)^2`. -/
lemma halfVar_le_center {p : I → ℝ} {M : I → I → ℝ}
    (hs : ∑ i, p i = 1) (j : I) (v : ℝ) :
    halfVar p M j ≤ (∑ i, p i * (M i j - v) ^ 2) / 2 := by
  unfold halfVar column
  let m := ∑ k, p k * M k j
  have hid (i : I) :
      p i * (M i j - v) ^ 2 =
        p i * (M i j - m) ^ 2 + 2 * (m - v) * (p i * M i j) + p i * (v ^ 2 - m ^ 2) := by
    ring
  have hsum : ∑ i, p i * (M i j - v) ^ 2 =
      (∑ i, p i * (M i j - m) ^ 2) + (m - v) ^ 2 := by
    simp_rw [hid, sum_add_distrib, ← mul_sum, ← sum_mul, hs]
    change (∑ i, p i * (M i j - m) ^ 2) + 2 * (m - v) * m + 1 * (v ^ 2 - m ^ 2) = _
    ring
  linarith [sq_nonneg (m - v)]

/-- Exact shift identity for a single column: shifting all entries in column `j` by `c` leaves variance unchanged. -/
lemma column_shift_col {p : I → ℝ} {M : I → I → ℝ} (hs : ∑ i, p i = 1) (j : I) (c : ℝ) :
    column p (fun i k => M i k + c) j = column p M j := by
  unfold column
  have hm : ∑ k, p k * (M k j + c) = (∑ k, p k * M k j) + c := by
    simp_rw [mul_add, sum_add_distrib, ← sum_mul, hs, one_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [hm]
  ring

lemma halfVar_shift_col {p : I → ℝ} {M : I → I → ℝ} (hs : ∑ i, p i = 1) (j : I) (c : ℝ) :
    halfVar p (fun i k => M i k + c) j = halfVar p M j := by
  unfold halfVar
  rw [column_shift_col hs j c]

/-- Two-point variance lower bound: for `a ≠ b`, `(p a + p b) * Var_p(X) ≥ p a * p b * (X a - X b)^2`. -/
lemma column_ge_two_point [DecidableEq I] {p : I → ℝ} {M : I → I → ℝ}
    (hp : ∀ i, 0 ≤ p i) {a b : I} (hab : a ≠ b) (j : I) :
    p a * p b * (M a j - M b j) ^ 2 ≤ (p a + p b) * column p M j := by
  unfold column
  let m := ∑ k, p k * M k j
  have hsub : ({a, b} : Finset I) ⊆ univ := subset_univ _
  have hle : ∑ i ∈ ({a, b} : Finset I), p i * (M i j - m) ^ 2 ≤
      ∑ i, p i * (M i j - m) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => mul_nonneg (hp i) (sq_nonneg _)
  rw [sum_pair hab] at hle
  have hpa := hp a
  have hpb := hp b
  have hquad : p a * p b * (M a j - M b j) ^ 2 ≤
      (p a + p b) * (p a * (M a j - m) ^ 2 + p b * (M b j - m) ^ 2) := by
    nlinarith [sq_nonneg (p a * (M a j - m) + p b * (M b j - m))]
  exact hquad.trans (mul_le_mul_of_nonneg_left hle (add_nonneg hpa hpb))

/-- Two-point half-variance bound when `p a + p b ≤ 1`. -/
lemma halfVar_ge_two_point [DecidableEq I] {p : I → ℝ} {M : I → I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) {a b : I} (hab : a ≠ b) (j : I) :
    p a * p b * (M a j - M b j) ^ 2 / 2 ≤ halfVar p M j := by
  have hsum_le : p a + p b ≤ 1 := by
    have hsub : ({a, b} : Finset I) ⊆ univ := subset_univ _
    have hle := sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hp i
    rw [sum_pair hab, hs] at hle
    exact hle
  have hcol := column_ge_two_point (M := M) hp hab j
  have hcol_nonneg : 0 ≤ column p M j := by
    unfold column
    exact sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have h1 : (p a + p b) * column p M j ≤ 1 * column p M j :=
    mul_le_mul_of_nonneg_right hsum_le hcol_nonneg
  unfold halfVar
  linarith

/-- Permuting rows and columns simultaneously preserves the existence of a column with `halfVar ≥ t`. -/
lemma exists_halfVar_perm {J : Type} [Fintype J] (e : J ≃ I)
    {p : I → ℝ} {M : I → I → ℝ} {t : ℝ}
    (h : ∃ j, t ≤ halfVar (p ∘ e) (fun i k => M (e i) (e k)) j) :
    ∃ j, t ≤ halfVar p M j := by
  obtain ⟨j, hj⟩ := h
  refine ⟨e j, hj.trans_eq ?_⟩
  unfold halfVar column
  congr 1
  simp only [Function.comp_apply]
  rw [e.sum_comp (fun i => p i * M i (e j))]
  exact e.sum_comp (fun i => p i * (M i (e j) - ∑ k, p k * M k (e j)) ^ 2)

/-- Weighted average lower bound: if `v ≤ ∑ j, lam j * f j` with `lam ∈ Δ_I`, then `∃ j, v ≤ f j`. -/
lemma reach_weighted {lam f : I → ℝ} {v : ℝ}
    (hlam : Simplex lam) (hv : v ≤ ∑ j, lam j * f j) : ∃ j, v ≤ f j := by
  by_contra! hlt
  have hpos : ∃ i, 0 < lam i := by
    by_contra! he
    have hh := sum_nonpos (s := univ) (f := lam) fun i _ => he i
    linarith [hlam.2]
  obtain ⟨i, hi⟩ := hpos
  have hs : (∑ j, lam j * f j) < ∑ j, lam j * v :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hlt j).le (hlam.1 j))
      ⟨i, mem_univ _, mul_lt_mul_of_pos_left (hlt i) hi⟩
  rw [← sum_mul, hlam.2, one_mul] at hs
  exact hs.not_ge hv

/-- For `K ≥ 5`, the base variance theorem restated in half-variance form. -/
theorem base_variance_lower_halfVar (hK : 5 ≤ Fintype.card I)
    {p : I → ℝ} {M : I → I → ℝ}
    (hp : InS1Cut (2 * target (Fintype.card I)) p) (hg : UnitGap M) :
    ∃ j, benchmark (Fintype.card I) ≤ halfVar p M j := by
  obtain ⟨j, hj⟩ := variance_lower hK hp.1.1 hp.1.2 hg hp.2
  exact ⟨j, by unfold benchmark halfVar; linarith⟩

/-- For all `K ≥ 2` with a reference value, restated in half-variance form. -/
theorem base_variance_with_reference_halfVar (hK : 2 ≤ Fintype.card I)
    {p : I → ℝ} {M : I → I → ℝ}
    (hp : InS1Cut (2 * target (Fintype.card I)) p) (hg : UnitGap M)
    (hb : ∀ i, 1 ≤ M i i) (hs : ∀ i, ∑ j, M i j ≤ 1) :
    ∃ j, benchmark (Fintype.card I) ≤ halfVar p M j := by
  obtain ⟨j, hj⟩ := variance_with_reference hK hp.1.1 hp.1.2 hg hb hs hp.2
  exact ⟨j, by unfold benchmark halfVar; linarith⟩

end GaussianBAI
