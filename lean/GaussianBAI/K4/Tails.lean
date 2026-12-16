module

public import GaussianBAI.K4.DualCore
public import GaussianBAI.Certs.K4TailB2Data
public import GaussianBAI.Theorem3_K3LowerBound
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
noncomputable section
namespace GaussianBAI

namespace K4

open scoped BigOperators
open Finset

/-!
# Theorem 5 Parts 1, 2, and 3: Analytic Tails A & B1 + Kernel-Verified Tail B2

This file proves Eq. (K4), `3 / 32 ≤ Phi4 (muOfGaps h d2 d3) p M`, on all three tail regions:
- **Part 1 (`tailA_bound`)**: `h ≥ 6 / 5` (arbitrary `d2, d3 ≥ 0`, all `p ∈ InS1Adapt`).
- **Part 2 (`tailB1_bound`)**: `0 ≤ h ≤ 6 / 5`, `d2 ≥ 1` (arbitrary `d3 ≥ 0`, all `p ∈ InS1Adapt`).
- **Part 3 (`tailB2_bound`)**: `0 ≤ h ≤ 6 / 5`, `0 ≤ d2 ≤ 1`, `d3 ≥ 5 / 2` (all `p ∈ InS1Adapt`),
  splitting into `p 3 ≥ 1/5` (analytic 4-variable SOS `≥ 1617/16000`) and `p 3 ≤ 1/5`
  (pure-kernel `decide` verification of all 300 leaves in `K4TailB2Data.lean`).
-/

/-! ### Part 0: Universal 2-Row Cauchy Lower Bound (`≥ 1/16`) on `InS1Adapt` -/

/-- Exact 2-row Cauchy bound lifted into `max4` for any two distinct rows `a ≠ b`. -/
lemma two_row_cauchy_max4 {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hp : Simplex p) (hg : UnitGap M) {a b : Fin 4} (hab : a ≠ b) (hpos : 0 < p a + p b) :
    p a * p b / (2 * (p a + p b)) ≤
      max4 (halfVar p M 0) (halfVar p M 1) (halfVar p M 2) (halfVar p M 3) := by
  obtain ⟨j, hj⟩ := halfVar_two_row_cauchy hp.1 hg hab hpos
  exact hj.trans (le_max4_fin (halfVar p M) j)

/-- **Universal 2-Row Cauchy Lemma:**
For ANY `h, d2, d3 ≥ 0`, ANY `p ∈ InS1Adapt h d2 d3`, and ANY unit-gap `4 × 4` matrix `M`,
`1 / 16 ≤ max_j halfVar p M j`. -/
theorem universal_2row_cauchy_k4 {h d2 d3 : ℝ} {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hh : 0 ≤ h) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3)
    (hp : InS1Adapt h d2 d3 p) (hg : UnitGap M) :
    (1 / 16 : ℝ) ≤ max4 (halfVar p M 0) (halfVar p M 1) (halfVar p M 2) (halfVar p M 3) := by
  let e : Fin 4 ≃ Fin 4 := Tuple.sortDesc p
  let q : Fin 4 → ℝ := p ∘ e
  have ho : Antitone q := Tuple.antitone_sortDesc p
  have hsum : q 0 + q 1 + q 2 + q 3 = 1 := by
    have hq : ∑ i : Fin 4, q i = 1 := (e.sum_comp p).trans hp.1.2
    simpa [Fin.sum_univ_four] using hq
  have hq01 : q 1 ≤ q 0 := ho (by decide)
  have hq12 : q 2 ≤ q 1 := ho (by decide)
  have hq23 : q 3 ≤ q 2 := ho (by decide)
  have hq0_ge : 1 / 4 ≤ q 0 := by linarith
  have hq0_pos : 0 < q 0 := by linarith
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  have hc1 := c1Of_bounds hd2 hd3
  have ha := aOf_bounds hh hd2 hd3
  by_cases hle : q 0 ≤ 1 / 2
  · have hq1_ge : (1 - q 0) / 3 ≤ q 1 := by linarith
    have hpos : 0 < p (e 0) + p (e 1) := by change 0 < q 0 + q 1; linarith
    have h2r := two_row_cauchy_max4 hp.1 hg hne hpos
    change q 0 * q 1 / (2 * (q 0 + q 1)) ≤ _ at h2r
    have hstep1 : q 0 * ((1 - q 0) / 3) / (2 * (q 0 + (1 - q 0) / 3)) ≤ q 0 * q 1 / (2 * (q 0 + q 1)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hdiff :
          q 0 * q 1 * (2 * (q 0 + (1 - q 0) / 3)) - q 0 * ((1 - q 0) / 3) * (2 * (q 0 + q 1)) =
          2 * q 0 ^ 2 * (q 1 - (1 - q 0) / 3) := by ring
      have hnn : 0 ≤ 2 * q 0 ^ 2 * (q 1 - (1 - q 0) / 3) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have hstep2 : (1 / 16 : ℝ) ≤ q 0 * ((1 - q 0) / 3) / (2 * (q 0 + (1 - q 0) / 3)) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      have hid : 16 * (q 0 * ((1 - q 0) / 3)) - 1 * (2 * (q 0 + (1 - q 0) / 3)) =
          (2 / 3 : ℝ) * (4 * q 0 - 1) * (1 - 2 * q 0) := by ring
      have hnn : 0 ≤ (2 / 3 : ℝ) * (4 * q 0 - 1) * (1 - 2 * q 0) :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
      linarith
    exact (hstep2.trans hstep1).trans h2r
  · push Not at hle
    -- Since q 0 > 1/2 > 11/25 ≥ c_k, p ∈ InS1Adapt forces some k with p k = c_k ≥ 1/4 and k ≠ e 0, so q 1 ≥ 1/4!
    have hex_ge : ∃ k : Fin 4, k ≠ e 0 ∧ 1 / 4 ≤ p k := by
      rcases hp.2 with ⟨h0, h1, h2, h3⟩ | h0 | h1 | h2 | h3
      · exfalso
        have hpe0 : p (e 0) ≤ 11 / 25 := by
          match he : e 0 with
          | 0 => rw [he] at *; linarith
          | 1 => rw [he] at *; linarith
          | 2 => rw [he] at *; linarith
          | 3 => rw [he] at *; linarith
        change 1 / 2 < p (e 0) at hle; linarith
      · refine ⟨0, ?_, by linarith⟩
        intro he; change 1 / 2 < p (e 0) at hle; rw [← he, h0] at hle; linarith
      · refine ⟨1, ?_, by linarith⟩
        intro he; change 1 / 2 < p (e 0) at hle; rw [← he, h1] at hle; linarith
      · refine ⟨2, ?_, by linarith⟩
        intro he; change 1 / 2 < p (e 0) at hle; rw [← he, h2] at hle; linarith
      · refine ⟨3, ?_, by linarith⟩
        intro he; change 1 / 2 < p (e 0) at hle; rw [← he, h3] at hle; linarith
    obtain ⟨k, hkne, hpk⟩ := hex_ge
    have hq1_ge : 1 / 4 ≤ q 1 := by
      have hidx : e.symm k ≠ 0 := fun h0 => hkne (by rw [← h0, Equiv.apply_symm_apply])
      have hge1 : (1 : Fin 4) ≤ e.symm k := by
        match hm : e.symm k with
        | 0 => exact False.elim (hidx hm)
        | 1 | 2 | 3 => decide
      have hle_q1 : q (e.symm k) ≤ q 1 := ho hge1
      have hqk : q (e.symm k) = p k := by simp [q]
      linarith
    have hpos : 0 < p (e 0) + p (e 1) := by change 0 < q 0 + q 1; linarith
    have h2r := two_row_cauchy_max4 hp.1 hg hne hpos
    change q 0 * q 1 / (2 * (q 0 + q 1)) ≤ _ at h2r
    have h12 : (1 / 16 : ℝ) ≤ q 0 * q 1 / (2 * (q 0 + q 1)) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    exact h12.trans h2r

/-! ### Part 1: Tail A (`h ≥ 6/5`) -/

/-- Phase-1 row bound on any non-best row `j ∈ {1, 2, 3}` when `h = μ 0 - μ 1 ≥ 0`:
`(1 + h)^2 / 2 ≤ ∑_k (M j k - μ k)^2`. -/
lemma tailA_row_sq {h d2 d3 : ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hh : 0 ≤ h) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) (hg : UnitGap M)
    {j : Fin 4} (hj : j ≠ 0) :
    (1 + h) ^ 2 / 2 ≤ ∑ k : Fin 4, (M j k - muOfGaps h d2 d3 k) ^ 2 := by
  have hmu_gap : h ≤ muOfGaps h d2 d3 0 - muOfGaps h d2 d3 j := by
    match j with
    | 0 => exact False.elim (hj rfl)
    | 1 => simp only [muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    | 2 => simp only [muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; linarith
    | 3 => simp only [muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; linarith
  have hMgap := hg j 0 hj
  have hsum : 1 + h ≤ (M j j - muOfGaps h d2 d3 j) + (muOfGaps h d2 d3 0 - M j 0) := by linarith
  have hpair : (1 + h) ^ 2 / 2 ≤ (M j j - muOfGaps h d2 d3 j) ^ 2 + (M j 0 - muOfGaps h d2 d3 0) ^ 2 := by
    have hsq : 0 ≤ ((M j j - muOfGaps h d2 d3 j) - (muOfGaps h d2 d3 0 - M j 0)) ^ 2 := sq_nonneg _
    nlinarith
  have hsub : (M j j - muOfGaps h d2 d3 j) ^ 2 + (M j 0 - muOfGaps h d2 d3 0) ^ 2 ≤
      ∑ k : Fin 4, (M j k - muOfGaps h d2 d3 k) ^ 2 := by
    have hle := sum_le_sum_of_subset_of_nonneg (s := {j, 0}) (subset_univ _)
      (f := fun k => (M j k - muOfGaps h d2 d3 k) ^ 2) (fun _ _ _ => sq_nonneg _)
    rwa [sum_pair hj] at hle
  linarith

/-- **Part 1 (Tail A, `h ≥ 6/5`):** `3 / 32 ≤ Phi4 (muOfGaps h d2 d3) p M` for all `p ∈ InS1Adapt`. -/
theorem tailA_bound {h d2 d3 : ℝ} {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hh : 6 / 5 ≤ h) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3)
    (hp : InS1Adapt h d2 d3 p) (hg : UnitGap M) :
    (3 / 32 : ℝ) ≤ Phi4 (muOfGaps h d2 d3) p M := by
  have hh0 : 0 ≤ h := by linarith
  have ha_sat : aOf h d2 d3 = 11 / 25 := by
    unfold aOf; exact min_eq_right (by linarith)
  have hc1 := c1Of_bounds hd2 hd3
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.1.2
  have hrow : ∀ j : Fin 4, j ≠ 0 →
      (1 + 6 / 5 : ℝ) ^ 2 / 2 ≤ ∑ k : Fin 4, (M j k - muOfGaps h d2 d3 k) ^ 2 := by
    intro j hj
    have h1 := tailA_row_sq hh0 hd2 hd3 hg hj
    have h2 : (1 + 6 / 5 : ℝ) ^ 2 / 2 ≤ (1 + h) ^ 2 / 2 := by nlinarith
    exact h2.trans h1
  by_cases hp0_big : 1 / 2 ≤ p 0
  · -- Case A1: p 0 ≥ 1/2 ⇒ since c1 ≤ 11/25 < 1/2, some j ∈ {1,2,3} has p j = 11/25
    have hex_j : ∃ j : Fin 4, j ≠ 0 ∧ p j = 11 / 25 := by
      rcases hp.2 with ⟨h0, _, _, _⟩ | h0 | h1 | h2 | h3
      · linarith
      · linarith
      · exact ⟨1, by decide, by rw [h1, ha_sat]⟩
      · exact ⟨2, by decide, by rw [h2, ha_sat]⟩
      · exact ⟨3, by decide, by rw [h3, ha_sat]⟩
    obtain ⟨j, hjne, hpj⟩ := hex_j
    have hp1_lb : (11 / 200 : ℝ) * ((11 / 25 : ℝ) * ((1 + 6 / 5 : ℝ) ^ 2 / 2)) ≤
        (11 / 200 : ℝ) * (∑ i : Fin 4, p i * ∑ k : Fin 4, (M i k - muOfGaps h d2 d3 k) ^ 2) := by
      have hsingle : p j * (∑ k : Fin 4, (M j k - muOfGaps h d2 d3 k) ^ 2) ≤
          ∑ i : Fin 4, p i * ∑ k : Fin 4, (M i k - muOfGaps h d2 d3 k) ^ 2 :=
        single_le_sum (f := fun i => p i * ∑ k : Fin 4, (M i k - muOfGaps h d2 d3 k) ^ 2)
          (fun i _ => mul_nonneg (hp.1.1 i) (sum_nonneg fun k _ => sq_nonneg _)) (mem_univ j)
      have hr := mul_le_mul_of_nonneg_left (hrow j hjne) (hp.1.1 j)
      rw [hpj] at hr hsingle
      linarith
    have hp2_lb : (1 / 2 : ℝ) * (11 / 25) / (2 * (1 / 2 + 11 / 25)) ≤
        max4 (halfVar p M 0) (halfVar p M 1) (halfVar p M 2) (halfVar p M 3) := by
      have h2r := two_row_cauchy_max4 hp.1 hg (Ne.symm hjne) (by linarith)
      rw [hpj] at h2r
      have hmono : (1 / 2 : ℝ) * (11 / 25) / (2 * (1 / 2 + 11 / 25)) ≤
          p 0 * (11 / 25) / (2 * (p 0 + 11 / 25)) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
      exact hmono.trans h2r
    unfold Phi4
    linarith
  · -- Case A2: p 0 < 1/2 ⇒ p 1 + p 2 + p 3 ≥ 1/2, plus universal 2-row Cauchy ≥ 1/16
    push Not at hp0_big
    have hp1_lb : (11 / 200 : ℝ) * ((1 / 2 : ℝ) * ((1 + 6 / 5 : ℝ) ^ 2 / 2)) ≤
        (11 / 200 : ℝ) * (∑ i : Fin 4, p i * ∑ k : Fin 4, (M i k - muOfGaps h d2 d3 k) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left (hrow 1 (by decide)) (hp.1.1 1)
      have h2 := mul_le_mul_of_nonneg_left (hrow 2 (by decide)) (hp.1.1 2)
      have h3 := mul_le_mul_of_nonneg_left (hrow 3 (by decide)) (hp.1.1 3)
      have h0 : 0 ≤ p 0 * ∑ k : Fin 4, (M 0 k - muOfGaps h d2 d3 k) ^ 2 :=
        mul_nonneg (hp.1.1 0) (sum_nonneg fun k _ => sq_nonneg _)
      have htot : (p 1 + p 2 + p 3) * ((1 + 6 / 5 : ℝ) ^ 2 / 2) ≤
          ∑ i : Fin 4, p i * ∑ k : Fin 4, (M i k - muOfGaps h d2 d3 k) ^ 2 := by
        rw [Fin.sum_univ_four]; linarith
      have hp123 : (1 / 2 : ℝ) ≤ p 1 + p 2 + p 3 := by linarith
      linarith
    have hp2_lb := universal_2row_cauchy_k4 hh0 hd2 hd3 hp hg
    unfold Phi4
    linarith

/-! ### Part 2: Tail B1 (`0 ≤ h ≤ 6/5`, `d2 ≥ 1`) -/

/-- 3-variable Cauchy-Schwarz bound for rows `i ∈ {2, 3}` when `d2 = μ 1 - μ 2 ≥ 1`:
`(11 / 200) * ∑_k (M i k - μ k)^2 ≥ 11 / 75` (i.e. `C_i^unif ≥ 1/3`). -/
lemma tailB1_row34_bound {h d2 d3 : ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hh : 0 ≤ h) (hd2 : 1 ≤ d2) (hd3 : 0 ≤ d3) (hg : UnitGap M)
    {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    (11 / 75 : ℝ) ≤ (11 / 200 : ℝ) * ∑ k : Fin 4, (M i k - muOfGaps h d2 d3 k) ^ 2 := by
  let a := M i i - muOfGaps h d2 d3 i
  let b0 := muOfGaps h d2 d3 0 - M i 0
  let b1 := muOfGaps h d2 d3 1 - M i 1
  have hab0 : 2 ≤ a + b0 := by
    rcases hi with rfl | rfl
    · have := hg 2 0 (by decide)
      simp only [a, b0, muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linarith
    · have := hg 3 0 (by decide)
      simp only [a, b0, muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linarith
  have hab1 : 2 ≤ a + b1 := by
    rcases hi with rfl | rfl
    · have := hg 2 1 (by decide)
      simp only [a, b1, muOfGaps, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linarith
    · have := hg 3 1 (by decide)
      simp only [a, b1, muOfGaps, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      linarith
  have hsos : 6 * (a ^ 2 + b0 ^ 2 + b1 ^ 2) - (2 * a + b0 + b1) ^ 2 =
      (a - 2 * b0) ^ 2 + (a - 2 * b1) ^ 2 + (b0 - b1) ^ 2 := by ring
  have hge4 : 4 ≤ 2 * a + b0 + b1 := by linarith
  have hsq_ge : (8 / 3 : ℝ) ≤ a ^ 2 + b0 ^ 2 + b1 ^ 2 := by
    have hnn : 0 ≤ (a - 2 * b0) ^ 2 + (a - 2 * b1) ^ 2 + (b0 - b1) ^ 2 := by positivity
    nlinarith
  have hsub : a ^ 2 + b0 ^ 2 + b1 ^ 2 ≤ ∑ k : Fin 4, (M i k - muOfGaps h d2 d3 k) ^ 2 := by
    rcases hi with rfl | rfl
    · simp only [Fin.sum_univ_four, a, b0, b1]
      have hring : (M 2 2 - muOfGaps h d2 d3 2) ^ 2 + (muOfGaps h d2 d3 0 - M 2 0) ^ 2 +
          (muOfGaps h d2 d3 1 - M 2 1) ^ 2 =
          (M 2 0 - muOfGaps h d2 d3 0) ^ 2 + (M 2 1 - muOfGaps h d2 d3 1) ^ 2 +
          (M 2 2 - muOfGaps h d2 d3 2) ^ 2 := by ring
      linarith [sq_nonneg (M 2 3 - muOfGaps h d2 d3 3)]
    · simp only [Fin.sum_univ_four, a, b0, b1]
      have hring : (M 3 3 - muOfGaps h d2 d3 3) ^ 2 + (muOfGaps h d2 d3 0 - M 3 0) ^ 2 +
          (muOfGaps h d2 d3 1 - M 3 1) ^ 2 =
          (M 3 0 - muOfGaps h d2 d3 0) ^ 2 + (M 3 1 - muOfGaps h d2 d3 1) ^ 2 +
          (M 3 3 - muOfGaps h d2 d3 3) ^ 2 := by ring
      linarith [sq_nonneg (M 3 2 - muOfGaps h d2 d3 2)]
  linarith

/-- **Part 2 (Tail B1, `0 ≤ h ≤ 6/5`, `d2 ≥ 1`):** `3 / 32 ≤ Phi4 (muOfGaps h d2 d3) p M`. -/
theorem tailB1_bound {h d2 d3 : ℝ} {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hh0 : 0 ≤ h) (hd2 : 1 ≤ d2) (hd3 : 0 ≤ d3)
    (hp : InS1Adapt h d2 d3 p) (hg : UnitGap M) :
    (3 / 32 : ℝ) ≤ Phi4 (muOfGaps h d2 d3) p M := by
  have hd2_0 : 0 ≤ d2 := by linarith
  have hc1_sat : c1Of d2 d3 = 11 / 25 := by unfold c1Of; exact min_eq_right (by linarith)
  have ha_sat : aOf h d2 d3 = 11 / 25 := by unfold aOf; exact min_eq_right (by linarith)
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.1.2
  have hr2 := tailB1_row34_bound hh0 hd2 hd3 hg (Or.inl rfl)
  have hr3 := tailB1_row34_bound hh0 hd2 hd3 hg (Or.inr rfl)
  have h23_p1 :
      (11 / 75 : ℝ) * (p 2 + p 3) ≤
      (11 / 200 : ℝ) * (p 2 * (∑ k : Fin 4, (M 2 k - muOfGaps h d2 d3 k) ^ 2) +
                        p 3 * (∑ k : Fin 4, (M 3 k - muOfGaps h d2 d3 k) ^ 2)) := by
    have h2 := mul_le_mul_of_nonneg_left hr2 (hp.1.1 2)
    have h3 := mul_le_mul_of_nonneg_left hr3 (hp.1.1 3)
    linarith
  by_cases hbig : 21 / 50 ≤ p 2 + p 3
  · -- Case B1a: p 2 + p 3 ≥ 21/50
    have hp1_tot : (11 / 75 : ℝ) * (21 / 50) ≤
        (11 / 200 : ℝ) * (∑ i : Fin 4, p i * ∑ k : Fin 4, (M i k - muOfGaps h d2 d3 k) ^ 2) := by
      have h0 : 0 ≤ p 0 * ∑ k : Fin 4, (M 0 k - muOfGaps h d2 d3 k) ^ 2 :=
        mul_nonneg (hp.1.1 0) (sum_nonneg fun k _ => sq_nonneg _)
      have h1 : 0 ≤ p 1 * ∑ k : Fin 4, (M 1 k - muOfGaps h d2 d3 k) ^ 2 :=
        mul_nonneg (hp.1.1 1) (sum_nonneg fun k _ => sq_nonneg _)
      rw [Fin.sum_univ_four]
      linarith
    have hp2_tot := universal_2row_cauchy_k4 hh0 hd2_0 hd3 hp hg
    unfold Phi4
    linarith
  · -- Case B1b: p 2 + p 3 < 21/50 < 11/25 ⇒ P = p 0 + p 1 ∈ [29/50, 1]
    push Not at hbig
    let P := p 0 + p 1
    have hP_lo : 29 / 50 ≤ P := by dsimp only [P]; linarith
    have hP_hi : P ≤ 1 := by dsimp only [P]; linarith [hp.1.1 2, hp.1.1 3]
    have hP_pos : 0 < P := by linarith
    -- Neither p 2 nor p 3 can equal 11/25, so p 0 * p 1 ≥ (11/25) * (P - 11/25)!
    have hprod_ge : (11 / 25 : ℝ) * (P - 11 / 25) ≤ p 0 * p 1 := by
      rcases hp.2 with ⟨h0, h1, _, _⟩ | h0 | h1 | h2 | h3
      · rw [hc1_sat] at h0; rw [ha_sat] at h1
        have : p 0 * p 1 - (11 / 25 : ℝ) * (P - 11 / 25) = (11 / 25 - p 0) * (11 / 25 - p 1) := by
          dsimp only [P]; ring
        nlinarith
      · dsimp only [P]; rw [h0, hc1_sat]; ring_nf; exact le_rfl
      · dsimp only [P]; rw [h1, ha_sat]; ring_nf; exact le_rfl
      · rw [h2, ha_sat] at hbig; linarith [hp.1.1 3]
      · rw [h3, ha_sat] at hbig; linarith [hp.1.1 2]
    -- Phase 1 on rows {0, 1}: p 0 * (1 - h)_+^2 / 2 + p 1 * (1 + h)^2 / 2 ≥ 2 * p 0 * p 1 / P!
    have hr0_sq : (max (1 - h) 0) ^ 2 / 2 ≤ ∑ k : Fin 4, (M 0 k - muOfGaps h d2 d3 k) ^ 2 := by
      have hsub : (M 0 0 - muOfGaps h d2 d3 0) ^ 2 + (M 0 1 - muOfGaps h d2 d3 1) ^ 2 ≤
          ∑ k : Fin 4, (M 0 k - muOfGaps h d2 d3 k) ^ 2 := by
        simp only [Fin.sum_univ_four]
        linarith [sq_nonneg (M 0 2 - muOfGaps h d2 d3 2), sq_nonneg (M 0 3 - muOfGaps h d2 d3 3)]
      by_cases hh1 : h ≤ 1
      · rw [max_eq_left (by linarith)]
        have hgap := hg 0 1 (by decide)
        have hsum0 : 1 - h ≤ (M 0 0 - muOfGaps h d2 d3 0) + (muOfGaps h d2 d3 1 - M 0 1) := by
          simp only [muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
        have hsq : 0 ≤ ((M 0 0 - muOfGaps h d2 d3 0) - (muOfGaps h d2 d3 1 - M 0 1)) ^ 2 := sq_nonneg _
        nlinarith
      · push Not at hh1
        rw [max_eq_right (by linarith)]
        have : 0 ≤ (M 0 0 - muOfGaps h d2 d3 0) ^ 2 + (M 0 1 - muOfGaps h d2 d3 1) ^ 2 := by positivity
        linarith
    have hr1_sq : (1 + h) ^ 2 / 2 ≤ ∑ k : Fin 4, (M 1 k - muOfGaps h d2 d3 k) ^ 2 :=
      tailA_row_sq hh0 hd2_0 hd3 hg (by decide)
    have h01_comb : 2 * p 0 * p 1 / P ≤
        p 0 * ((max (1 - h) 0) ^ 2 / 2) + p 1 * ((1 + h) ^ 2 / 2) := by
      rw [div_le_iff₀ hP_pos]
      by_cases hh1 : h ≤ 1
      · rw [max_eq_left (by linarith)]
        have hid :
            (p 0 * ((1 - h) ^ 2 / 2) + p 1 * ((1 + h) ^ 2 / 2)) * P - 2 * p 0 * p 1 =
            (1 / 2 : ℝ) * (P * h - (p 0 - p 1)) ^ 2 := by dsimp only [P]; ring
        have hnn : 0 ≤ (1 / 2 : ℝ) * (P * h - (p 0 - p 1)) ^ 2 := by positivity
        linarith
      · push Not at hh1
        rw [max_eq_right (by linarith)]
        have h4 : (4 : ℝ) ≤ (1 + h) ^ 2 := by nlinarith
        have hp0_le_P : p 0 ≤ P := by dsimp only [P]; linarith [hp.1.1 1]
        have h1 : 2 * p 0 * p 1 ≤ 2 * P * p 1 := by nlinarith [hp.1.1 1]
        have h2 : 2 * P * p 1 ≤ p 1 * ((1 + h) ^ 2 / 2) * P := by nlinarith [hp.1.1 1]
        linarith
    have h01_p1 : (11 / 100 : ℝ) * (p 0 * p 1 / P) ≤
        (11 / 200 : ℝ) * (p 0 * (∑ k : Fin 4, (M 0 k - muOfGaps h d2 d3 k) ^ 2) +
                          p 1 * (∑ k : Fin 4, (M 1 k - muOfGaps h d2 d3 k) ^ 2)) := by
      have h0 := mul_le_mul_of_nonneg_left hr0_sq (hp.1.1 0)
      have h1 := mul_le_mul_of_nonneg_left hr1_sq (hp.1.1 1)
      have h2 : 2 * p 0 * p 1 / P = 2 * (p 0 * p 1 / P) := by ring
      linarith
    have h01_p2 : p 0 * p 1 / (2 * P) ≤
        max4 (halfVar p M 0) (halfVar p M 1) (halfVar p M 2) (halfVar p M 3) :=
      two_row_cauchy_max4 hp.1 hg (by decide) hP_pos
    have hphi_F :
        (11 / 75 : ℝ) * (1 - P) + (39 / 100 : ℝ) * ((11 / 25 : ℝ) * (P - 11 / 25) / P) ≤
        Phi4 (muOfGaps h d2 d3) p M := by
      have hdiv_prod : (11 / 25 : ℝ) * (P - 11 / 25) / P ≤ p 0 * p 1 / P :=
        div_le_div_of_nonneg_right hprod_ge hP_pos.le
      unfold Phi4
      have hsum4 :
          (∑ i : Fin 4, p i * ∑ k : Fin 4, (M i k - muOfGaps h d2 d3 k) ^ 2) =
          (p 0 * ∑ k : Fin 4, (M 0 k - muOfGaps h d2 d3 k) ^ 2 +
           p 1 * ∑ k : Fin 4, (M 1 k - muOfGaps h d2 d3 k) ^ 2) +
          (p 2 * ∑ k : Fin 4, (M 2 k - muOfGaps h d2 d3 k) ^ 2 +
           p 3 * ∑ k : Fin 4, (M 3 k - muOfGaps h d2 d3 k) ^ 2) := by
        simp only [Fin.sum_univ_four]; ring
      have h1mP : 1 - P = p 2 + p 3 := by dsimp only [P]; linarith
      rw [hsum4, h1mP]
      have hcomb_r : (11 / 100 : ℝ) * (p 0 * p 1 / P) + (14 / 25 : ℝ) * (p 0 * p 1 / (2 * P)) =
          (39 / 100 : ℝ) * (p 0 * p 1 / P) := by field_simp [hP_pos.ne']; ring
      linarith
    -- Concave quadratic F(P) - 3/32 > 0 on [29/50, 1]
    have hF_ge : (3 / 32 : ℝ) ≤ (11 / 75 : ℝ) * (1 - P) + (39 / 100 : ℝ) * ((11 / 25 : ℝ) * (P - 11 / 25) / P) := by
      have hmul : (3 / 32 : ℝ) * P ≤
          ((11 / 75 : ℝ) * (1 - P) + (39 / 100 : ℝ) * ((11 / 25 : ℝ) * (P - 11 / 25) / P)) * P := by
        have hrew :
            ((11 / 75 : ℝ) * (1 - P) + (39 / 100 : ℝ) * ((11 / 25 : ℝ) * (P - 11 / 25) / P)) * P - (3 / 32 : ℝ) * P =
            (11 / 75 : ℝ) * (1 - P) * (P - 29 / 50) +
            (5377 / 420000 : ℝ) * (1 - P) + (391 / 70000 : ℝ) * (P - 29 / 50) := by
          field_simp [hP_pos.ne']; ring
        have hnn1 : 0 ≤ (11 / 75 : ℝ) * (1 - P) * (P - 29 / 50) := by nlinarith
        linarith
      exact le_of_mul_le_mul_right hmul hP_pos
    exact hF_ge.trans hphi_F

/-! ### Part 3: Tail B2 (`0 ≤ h ≤ 6/5`, `0 ≤ d2 ≤ 1`, `d3 ≥ 5/2`) -/

open GaussianBAI.Certs.K4TailB2

/-- Exact real vector represented by an integer `P4I` over denominator `dp`. -/
def p4ToReal (v : P4I) (dp : ℤ) : Fin 4 → ℝ :=
  ![(v.p0 : ℝ) / (dp : ℝ), (v.p1 : ℝ) / (dp : ℝ), (v.p2 : ℝ) / (dp : ℝ), (v.p3 : ℝ) / (dp : ℝ)]

/-- Bridge from `K4TailB2.checkVertB2` to `K4.checkB2PerspVertInt`. -/
lemma checkVertB2_eq_core (d : Dual3I) (v : P4I) (dp hn d2n du : ℤ) :
    checkVertB2 d v dp hn d2n du =
    checkB2PerspVertInt ⟨d.l0, d.l1, d.l2, d.f01, d.f02, d.f10, d.f12, d.f20, d.f21⟩
      10000 100000 v.p0 v.p1 v.p2 v.p3 dp hn d2n du := by
  unfold checkVertB2 checkB2PerspVertInt
  dsimp only
  split_ifs with h1 h2 h3
  · exfalso
    have htrue : (decide (0 < dp) && decide (0 < du) && decide (0 ≤ d.l0) && decide (0 ≤ d.l1) &&
        decide (0 ≤ d.l2) && (d.l0 + d.l1 + d.l2 == 10000) &&
        decide (d.f01 ≤ 0) && decide (d.f02 ≤ 0) && decide (d.f10 ≤ 0) &&
        decide (d.f12 ≤ 0) && decide (d.f20 ≤ 0) && decide (d.f21 ≤ 0) &&
        decide (0 ≤ v.p3) && decide (5 * v.p3 ≤ dp) && (v.p0 + v.p1 + v.p2 + v.p3 == dp)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      rcases h2 with ⟨_, _, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩, a14⟩, a15⟩
    simp only [htrue, Bool.not_true, Bool.false_eq_true] at h1
  · rfl
  · rfl
  · exfalso
    have htrue : (decide (0 < dp) && decide (0 < du) && decide (0 ≤ d.l0) && decide (0 ≤ d.l1) &&
        decide (0 ≤ d.l2) && (d.l0 + d.l1 + d.l2 == 10000) &&
        decide (d.f01 ≤ 0) && decide (d.f02 ≤ 0) && decide (d.f10 ≤ 0) &&
        decide (d.f12 ≤ 0) && decide (d.f20 ≤ 0) && decide (d.f21 ≤ 0) &&
        decide (0 ≤ v.p3) && decide (5 * v.p3 ≤ dp) && (v.p0 + v.p1 + v.p2 + v.p3 == dp)) = true := by
      cases hval : (decide (0 < dp) && decide (0 < du) && decide (0 ≤ d.l0) && decide (0 ≤ d.l1) &&
        decide (0 ≤ d.l2) && (d.l0 + d.l1 + d.l2 == 10000) &&
        decide (d.f01 ≤ 0) && decide (d.f02 ≤ 0) && decide (d.f10 ≤ 0) &&
        decide (d.f12 ≤ 0) && decide (d.f20 ≤ 0) && decide (d.f21 ≤ 0) &&
        decide (0 ≤ v.p3) && decide (5 * v.p3 ≤ dp) && (v.p0 + v.p1 + v.p2 + v.p3 == dp))
      · simp only [hval, Bool.not_false, not_true_eq_false] at h1
      · rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htrue
    apply h3
    rcases htrue with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩, a14⟩, a15⟩
    exact ⟨by decide, by decide, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩

/-- If `checkVertCorners d v dp h0 h1 d0 d1 du = true`, then for EVERY `(h, d2)` in the box
`[h0/du, h1/du] × [d0/du, d1/du]`, `3/32 ≤ dualPersp3 lam F ![h + d2, d2, 0] (p4ToReal v dp)`. -/
lemma checkVertCorners_sound {d : Dual3I} {v : P4I} {dp h0 h1 d0 d1 du : ℤ}
    (hchk : checkVertCorners d v dp h0 h1 d0 d1 du = true)
    (hdu : 0 < du) {h d2 : ℝ}
    (hh0 : (h0 : ℝ) / (du : ℝ) ≤ h) (hh1 : h ≤ (h1 : ℝ) / (du : ℝ))
    (hd0 : (d0 : ℝ) / (du : ℝ) ≤ d2) (hd1 : d2 ≤ (d1 : ℝ) / (du : ℝ)) :
    let lam : Fin 3 → ℝ := ![(d.l0 : ℝ) / 10000, (d.l1 : ℝ) / 10000, (d.l2 : ℝ) / 10000]
    let F : Fin 3 → Fin 3 → ℝ :=
      ![![(-(d.f01 + d.f02) : ℝ) / 100000, (d.f01 : ℝ) / 100000, (d.f02 : ℝ) / 100000],
        ![(d.f10 : ℝ) / 100000, (-(d.f10 + d.f12) : ℝ) / 100000, (d.f12 : ℝ) / 100000],
        ![(d.f20 : ℝ) / 100000, (d.f21 : ℝ) / 100000, (-(d.f20 + d.f21) : ℝ) / 100000]]
    Simplex lam ∧
    (∀ i j : Fin 3, i ≠ j → F i j ≤ 0) ∧
    (∀ i : Fin 3, ∑ j : Fin 3, F i j = 0) ∧
    (3 / 32 : ℝ) ≤ dualPersp3 lam F ![h + d2, d2, 0] (p4ToReal v dp) := by
  simp only [checkVertCorners, Bool.and_eq_true, checkVertB2_eq_core] at hchk
  obtain ⟨⟨⟨c00, c01⟩, c10⟩, c11⟩ := hchk
  have s00 := checkB2PerspVertInt_sound c00
  have s01 := checkB2PerspVertInt_sound c01
  have s10 := checkB2PerspVertInt_sound c10
  have s11 := checkB2PerspVertInt_sound c11
  dsimp only at s00 s01 s10 s11 ⊢
  refine ⟨by simpa using s00.1, by simpa using s00.2.1, by simpa using s00.2.2.1, ?_⟩
  -- dualPersp3 is affine in (h, d2), so its minimum on [h0/du, h1/du] × [d0/du, d1/du] is at the 4 corners!
  have hduR : (0 : ℝ) < (du : ℝ) := by exact_mod_cast hdu
  let lam : Fin 3 → ℝ := ![(d.l0 : ℝ) / 10000, (d.l1 : ℝ) / 10000, (d.l2 : ℝ) / 10000]
  let F : Fin 3 → Fin 3 → ℝ :=
    ![![(-(d.f01 + d.f02) : ℝ) / 100000, (d.f01 : ℝ) / 100000, (d.f02 : ℝ) / 100000],
      ![(d.f10 : ℝ) / 100000, (-(d.f10 + d.f12) : ℝ) / 100000, (d.f12 : ℝ) / 100000],
      ![(d.f20 : ℝ) / 100000, (d.f21 : ℝ) / 100000, (-(d.f20 + d.f21) : ℝ) / 100000]]
  have haff : ∀ (ha hb : ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ (da db : ℝ) (s : ℝ), 0 ≤ s → s ≤ 1 →
      (3 / 32 : ℝ) ≤ dualPersp3 lam F ![ha + da, da, 0] (p4ToReal v dp) →
      (3 / 32 : ℝ) ≤ dualPersp3 lam F ![ha + db, db, 0] (p4ToReal v dp) →
      (3 / 32 : ℝ) ≤ dualPersp3 lam F ![hb + da, da, 0] (p4ToReal v dp) →
      (3 / 32 : ℝ) ≤ dualPersp3 lam F ![hb + db, db, 0] (p4ToReal v dp) →
      (3 / 32 : ℝ) ≤ dualPersp3 lam F ![((1 - t) * ha + t * hb) + ((1 - s) * da + s * db),
        (1 - s) * da + s * db, 0] (p4ToReal v dp) := by
    intro ha hb t ht0 ht1 da db s hs0 hs1 b00 b01 b10 b11
    have hid :
        dualPersp3 lam F ![((1 - t) * ha + t * hb) + ((1 - s) * da + s * db),
          (1 - s) * da + s * db, 0] (p4ToReal v dp) =
        (1 - t) * (1 - s) * dualPersp3 lam F ![ha + da, da, 0] (p4ToReal v dp) +
        (1 - t) * s * dualPersp3 lam F ![ha + db, db, 0] (p4ToReal v dp) +
        t * (1 - s) * dualPersp3 lam F ![hb + da, da, 0] (p4ToReal v dp) +
        t * s * dualPersp3 lam F ![hb + db, db, 0] (p4ToReal v dp) := by
      unfold dualPersp3
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
      ring
    rw [hid]
    have w00 : 0 ≤ (1 - t) * (1 - s) := mul_nonneg (by linarith) (by linarith)
    have w01 : 0 ≤ (1 - t) * s := mul_nonneg (by linarith) hs0
    have w10 : 0 ≤ t * (1 - s) := mul_nonneg ht0 (by linarith)
    have w11 : 0 ≤ t * s := mul_nonneg ht0 hs0
    have := mul_le_mul_of_nonneg_left b00 w00
    have := mul_le_mul_of_nonneg_left b01 w01
    have := mul_le_mul_of_nonneg_left b10 w10
    have := mul_le_mul_of_nonneg_left b11 w11
    linarith
  have hcast : ∀ (a b : ℤ), ((a + b : ℤ) : ℝ) / (du : ℝ) = (a : ℝ) / (du : ℝ) + (b : ℝ) / (du : ℝ) := by
    intro a b; push_cast; ring
  have b00 : (3 / 32 : ℝ) ≤ dualPersp3 lam F ![(h0 : ℝ) / (du : ℝ) + (d0 : ℝ) / (du : ℝ), (d0 : ℝ) / (du : ℝ), 0] (p4ToReal v dp) := by
    have := s00.2.2.2; rw [hcast] at this; simpa [lam, F, p4ToReal] using this
  have b01 : (3 / 32 : ℝ) ≤ dualPersp3 lam F ![(h0 : ℝ) / (du : ℝ) + (d1 : ℝ) / (du : ℝ), (d1 : ℝ) / (du : ℝ), 0] (p4ToReal v dp) := by
    have := s01.2.2.2; rw [hcast] at this; simpa [lam, F, p4ToReal] using this
  have b10 : (3 / 32 : ℝ) ≤ dualPersp3 lam F ![(h1 : ℝ) / (du : ℝ) + (d0 : ℝ) / (du : ℝ), (d0 : ℝ) / (du : ℝ), 0] (p4ToReal v dp) := by
    have := s10.2.2.2; rw [hcast] at this; simpa [lam, F, p4ToReal] using this
  have b11 : (3 / 32 : ℝ) ≤ dualPersp3 lam F ![(h1 : ℝ) / (du : ℝ) + (d1 : ℝ) / (du : ℝ), (d1 : ℝ) / (du : ℝ), 0] (p4ToReal v dp) := by
    have := s11.2.2.2; rw [hcast] at this; simpa [lam, F, p4ToReal] using this
  -- Express h as convex combination of h0/du, h1/du and d2 as convex combination of d0/du, d1/du
  have hex_t : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ h = (1 - t) * ((h0 : ℝ) / (du : ℝ)) + t * ((h1 : ℝ) / (du : ℝ)) := by
    by_cases heq : (h0 : ℝ) / (du : ℝ) = (h1 : ℝ) / (du : ℝ)
    · exact ⟨0, le_rfl, by norm_num, by linarith⟩
    · have hlt : 0 < (h1 : ℝ) / (du : ℝ) - (h0 : ℝ) / (du : ℝ) := sub_pos.mpr (lt_of_le_of_ne (hh0.trans hh1) heq)
      refine ⟨(h - (h0 : ℝ) / (du : ℝ)) / ((h1 : ℝ) / (du : ℝ) - (h0 : ℝ) / (du : ℝ)),
        div_nonneg (by linarith) hlt.le, (div_le_one hlt).mpr (by linarith), ?_⟩
      have hm := div_mul_cancel₀ (h - (h0 : ℝ) / (du : ℝ)) hlt.ne'
      linear_combination -hm
  have hex_s : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ d2 = (1 - s) * ((d0 : ℝ) / (du : ℝ)) + s * ((d1 : ℝ) / (du : ℝ)) := by
    by_cases heq : (d0 : ℝ) / (du : ℝ) = (d1 : ℝ) / (du : ℝ)
    · exact ⟨0, le_rfl, by norm_num, by linarith⟩
    · have hlt : 0 < (d1 : ℝ) / (du : ℝ) - (d0 : ℝ) / (du : ℝ) := sub_pos.mpr (lt_of_le_of_ne (hd0.trans hd1) heq)
      refine ⟨(d2 - (d0 : ℝ) / (du : ℝ)) / ((d1 : ℝ) / (du : ℝ) - (d0 : ℝ) / (du : ℝ)),
        div_nonneg (by linarith) hlt.le, (div_le_one hlt).mpr (by linarith), ?_⟩
      have hm := div_mul_cancel₀ (d2 - (d0 : ℝ) / (du : ℝ)) hlt.ne'
      linear_combination -hm
  obtain ⟨t, ht0, ht1, rfl⟩ := hex_t
  obtain ⟨s, hs0, hs1, rfl⟩ := hex_s
  exact haff _ _ t ht0 ht1 _ _ s hs0 hs1 b00 b01 b10 b11

/-- Membership in a 3-vertex rational simplex `conv(v0/dp, v1/dp, v2/dp)`. -/
def InP4Tri (v0 v1 v2 : P4I) (dp : ℤ) (p : Fin 4 → ℝ) : Prop :=
  InConv ![p4ToReal v0 dp, p4ToReal v1 dp, p4ToReal v2 dp] p

lemma checkB2Tri_sound (tr : B2TriTree) :
    ∀ (v0 v1 v2 : P4I) (dp h0 h1 d0 d1 du : ℤ),
      0 < dp → 0 < du →
      checkB2Tri tr v0 v1 v2 dp h0 h1 d0 d1 du = true →
      ∀ {h d2 d3 : ℝ} {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ},
        Simplex p → p 3 < 1 → UnitGap M → 0 ≤ h → 0 ≤ d2 → 5 / 2 ≤ d3 →
        InP4Tri v0 v1 v2 dp p →
        (h0 : ℝ) / (du : ℝ) ≤ h → h ≤ (h1 : ℝ) / (du : ℝ) →
        (d0 : ℝ) / (du : ℝ) ≤ d2 → d2 ≤ (d1 : ℝ) / (du : ℝ) →
        (3 / 32 : ℝ) ≤ Phi4 (muOfGaps h d2 d3) p M := by
  induction tr with
  | leaf d =>
    intro v0 v1 v2 dp h0 h1 d0 d1 du hdp hdu hchk h d2 d3 p M hp hp3 hg hh0_0 hd2_0 hd3 hIn hh0 hh1 hd0 hd1
    simp only [checkB2Tri, Bool.and_eq_true] at hchk
    obtain ⟨⟨c0, c1⟩, c2⟩ := hchk
    have s0 := checkVertCorners_sound c0 hdu hh0 hh1 hd0 hd1
    have s1 := checkVertCorners_sound c1 hdu hh0 hh1 hd0 hd1
    have s2 := checkVertCorners_sound c2 hdu hh0 hh1 hd0 hd1
    -- Extract p3 < 1 for each of v0, v1, v2 from checkVertB2
    have hvlt : ∀ v : P4I, checkVertCorners d v dp h0 h1 d0 d1 du = true → p4ToReal v dp 3 < 1 := by
      intro v hcv
      simp only [checkVertCorners, Bool.and_eq_true, checkVertB2_eq_core] at hcv
      have h1 := hcv.1.1.1
      unfold checkB2PerspVertInt at h1
      split_ifs at h1 with hcond
      have h5 : 5 * v.p3 ≤ dp := hcond.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hdpR : (0 : ℝ) < (dp : ℝ) := by exact_mod_cast hdp
      have h5R : 5 * (v.p3 : ℝ) ≤ (dp : ℝ) := by exact_mod_cast h5
      simp only [p4ToReal, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [div_lt_one hdpR]; linarith
    obtain ⟨w, hw0, hw1, hpeq⟩ := hIn
    have hpeq_fun : p = fun i => ∑ r : Fin 3, w r * (![p4ToReal v0 dp, p4ToReal v1 dp, p4ToReal v2 dp] r i) :=
      funext hpeq
    have hconc := dualPersp3_concave_fin
      (lam := ![(d.l0 : ℝ) / 10000, (d.l1 : ℝ) / 10000, (d.l2 : ℝ) / 10000])
      (F := ![![(-(d.f01 + d.f02) : ℝ) / 100000, (d.f01 : ℝ) / 100000, (d.f02 : ℝ) / 100000],
              ![(d.f10 : ℝ) / 100000, (-(d.f10 + d.f12) : ℝ) / 100000, (d.f12 : ℝ) / 100000],
              ![(d.f20 : ℝ) / 100000, (d.f21 : ℝ) / 100000, (-(d.f20 + d.f21) : ℝ) / 100000]])
      (u3 := ![h + d2, d2, 0]) s0.1.1
      ![p4ToReal v0 dp, p4ToReal v1 dp, p4ToReal v2 dp] w hw0 hw1
      (fun r => by
        match r with
        | 0 => exact hvlt v0 c0
        | 1 => exact hvlt v1 c1
        | 2 => exact hvlt v2 c2)
      (fun r => by
        match r with
        | 0 => exact s0.2.2.2
        | 1 => exact s1.2.2.2
        | 2 => exact s2.2.2.2)
    rw [← hpeq_fun] at hconc
    -- Translate muOfGaps h d2 d3 by d3 so column 2 becomes 0!
    have hshift := Phi4_shift (muOfGaps h d2 d3) p M d3 hp
    have hpd := primal_dual_persp3_sound (mu := fun j => muOfGaps h d2 d3 j - d3)
      (M := fun i j => M i j - d3) hp hp3
      (fun i j hij => by have := hg i j hij; linarith)
      (by simp only [muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
      (by simp only [muOfGaps, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; linarith)
      (by simp only [muOfGaps, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; linarith)
      s0.1 s0.2.1 s0.2.2.1
    have hu3_eq : (fun j : Fin 3 => muOfGaps h d2 d3 j.castSucc - d3) = ![h + d2, d2, 0] := by
      ext j; match j with
      | 0 => simp [muOfGaps]
      | 1 => simp [muOfGaps]
      | 2 =>
        have h2c : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
        simp [h2c, muOfGaps]
    rw [hu3_eq, hshift] at hpd
    exact hconc.trans hpd
  | splitH l r ihl ihr =>
    intro v0 v1 v2 dp h0 h1 d0 d1 du hdp hdu hchk h d2 d3 p M hp hp3 hg hh0_0 hd2_0 hd3 hIn hh0 hh1 hd0 hd1
    simp only [checkB2Tri, Bool.and_eq_true] at hchk
    have hdu2 : 0 < 2 * du := by omega
    have hduR : (0 : ℝ) < (du : ℝ) := by exact_mod_cast hdu
    have hscale : ∀ x : ℤ, ((2 * x : ℤ) : ℝ) / ((2 * du : ℤ) : ℝ) = (x : ℝ) / (du : ℝ) := by
      intro x; push_cast; field_simp [hduR.ne']
    by_cases hmid : h ≤ ((h0 + h1 : ℤ) : ℝ) / ((2 * du : ℤ) : ℝ)
    · exact ihl v0 v1 v2 dp (2 * h0) (h0 + h1) (2 * d0) (2 * d1) (2 * du) hdp hdu2 hchk.1
        hp hp3 hg hh0_0 hd2_0 hd3 hIn (by rw [hscale]; exact hh0) hmid
        (by rw [hscale]; exact hd0) (by rw [hscale]; exact hd1)
    · push Not at hmid
      exact ihr v0 v1 v2 dp (h0 + h1) (2 * h1) (2 * d0) (2 * d1) (2 * du) hdp hdu2 hchk.2
        hp hp3 hg hh0_0 hd2_0 hd3 hIn hmid.le (by rw [hscale]; exact hh1)
        (by rw [hscale]; exact hd0) (by rw [hscale]; exact hd1)
  | splitD2 l r ihl ihr =>
    intro v0 v1 v2 dp h0 h1 d0 d1 du hdp hdu hchk h d2 d3 p M hp hp3 hg hh0_0 hd2_0 hd3 hIn hh0 hh1 hd0 hd1
    simp only [checkB2Tri, Bool.and_eq_true] at hchk
    have hdu2 : 0 < 2 * du := by omega
    have hduR : (0 : ℝ) < (du : ℝ) := by exact_mod_cast hdu
    have hscale : ∀ x : ℤ, ((2 * x : ℤ) : ℝ) / ((2 * du : ℤ) : ℝ) = (x : ℝ) / (du : ℝ) := by
      intro x; push_cast; field_simp [hduR.ne']
    by_cases hmid : d2 ≤ ((d0 + d1 : ℤ) : ℝ) / ((2 * du : ℤ) : ℝ)
    · exact ihl v0 v1 v2 dp (2 * h0) (2 * h1) (2 * d0) (d0 + d1) (2 * du) hdp hdu2 hchk.1
        hp hp3 hg hh0_0 hd2_0 hd3 hIn (by rw [hscale]; exact hh0) (by rw [hscale]; exact hh1)
        (by rw [hscale]; exact hd0) hmid
    · push Not at hmid
      exact ihr v0 v1 v2 dp (2 * h0) (2 * h1) (d0 + d1) (2 * d1) (2 * du) hdp hdu2 hchk.2
        hp hp3 hg hh0_0 hd2_0 hd3 hIn (by rw [hscale]; exact hh0) (by rw [hscale]; exact hh1)
        hmid.le (by rw [hscale]; exact hd1)
  | splitP ei ej l r ihl ihr =>
    intro v0 v1 v2 dp h0 h1 d0 d1 du hdp hdu hchk h d2 d3 p M hp hp3 hg hh0_0 hd2_0 hd3 hIn hh0 hh1 hd0 hd1
    have hdp2 : 0 < 2 * dp := by omega
    have hdpR : (0 : ℝ) < (dp : ℝ) := by exact_mod_cast hdp
    have hsc : ∀ v : P4I, p4ToReal (scaleP4 v) (2 * dp) = p4ToReal v dp := by
      intro v; ext j; match j with
      | 0 | 1 | 2 | 3 =>
        simp only [p4ToReal, scaleP4, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        push_cast; field_simp [hdpR.ne']
    have hmid_pt : ∀ a b : P4I, ∀ j : Fin 4,
        p4ToReal (addP4 a b) (2 * dp) j = (p4ToReal a dp j + p4ToReal b dp j) / 2 := by
      intro a b j; match j with
      | 0 | 1 | 2 | 3 =>
        simp only [p4ToReal, addP4, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        push_cast; field_simp [hdpR.ne']
    obtain ⟨w, hw0, hw1, hpeq⟩ := hIn
    have hws : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw1
    simp only [checkB2Tri] at hchk
    match ei, ej with
    | 0, 1 =>
      simp only [Bool.and_eq_true] at hchk
      by_cases hcmp : w 1 ≤ w 0
      · apply ihl (scaleP4 v0) (addP4 v0 v1) (scaleP4 v2) (2 * dp) h0 h1 d0 d1 du hdp2 hdu hchk.1
          hp hp3 hg hh0_0 hd2_0 hd3 ?_ hh0 hh1 hd0 hd1
        refine ⟨![w 0 - w 1, 2 * w 1, w 2],
          fun r => by match r with | 0 => simp; linarith | 1 => simp; linarith [hw0 1] | 2 => simp; exact hw0 2,
          by simp [Fin.sum_univ_three]; linarith, fun j => ?_⟩
        rw [hpeq j]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hsc, hmid_pt]
        ring
      · push Not at hcmp
        apply ihr (addP4 v0 v1) (scaleP4 v1) (scaleP4 v2) (2 * dp) h0 h1 d0 d1 du hdp2 hdu hchk.2
          hp hp3 hg hh0_0 hd2_0 hd3 ?_ hh0 hh1 hd0 hd1
        refine ⟨![2 * w 0, w 1 - w 0, w 2],
          fun r => by match r with | 0 => simp; linarith [hw0 0] | 1 => simp; linarith | 2 => simp; exact hw0 2,
          by simp [Fin.sum_univ_three]; linarith, fun j => ?_⟩
        rw [hpeq j]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hsc, hmid_pt]
        ring
    | 0, 2 =>
      simp only [Bool.and_eq_true] at hchk
      by_cases hcmp : w 2 ≤ w 0
      · apply ihl (scaleP4 v0) (scaleP4 v1) (addP4 v0 v2) (2 * dp) h0 h1 d0 d1 du hdp2 hdu hchk.1
          hp hp3 hg hh0_0 hd2_0 hd3 ?_ hh0 hh1 hd0 hd1
        refine ⟨![w 0 - w 2, w 1, 2 * w 2],
          fun r => by match r with | 0 => simp; linarith | 1 => simp; exact hw0 1 | 2 => simp; linarith [hw0 2],
          by simp [Fin.sum_univ_three]; linarith, fun j => ?_⟩
        rw [hpeq j]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hsc, hmid_pt]
        ring
      · push Not at hcmp
        apply ihr (addP4 v0 v2) (scaleP4 v1) (scaleP4 v2) (2 * dp) h0 h1 d0 d1 du hdp2 hdu hchk.2
          hp hp3 hg hh0_0 hd2_0 hd3 ?_ hh0 hh1 hd0 hd1
        refine ⟨![2 * w 0, w 1, w 2 - w 0],
          fun r => by match r with | 0 => simp; linarith [hw0 0] | 1 => simp; exact hw0 1 | 2 => simp; linarith,
          by simp [Fin.sum_univ_three]; linarith, fun j => ?_⟩
        rw [hpeq j]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hsc, hmid_pt]
        ring
    | 1, 2 =>
      simp only [Bool.and_eq_true] at hchk
      by_cases hcmp : w 2 ≤ w 1
      · apply ihl (scaleP4 v0) (scaleP4 v1) (addP4 v1 v2) (2 * dp) h0 h1 d0 d1 du hdp2 hdu hchk.1
          hp hp3 hg hh0_0 hd2_0 hd3 ?_ hh0 hh1 hd0 hd1
        refine ⟨![w 0, w 1 - w 2, 2 * w 2],
          fun r => by match r with | 0 => simp; exact hw0 0 | 1 => simp; linarith | 2 => simp; linarith [hw0 2],
          by simp [Fin.sum_univ_three]; linarith, fun j => ?_⟩
        rw [hpeq j]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hsc, hmid_pt]
        ring
      · push Not at hcmp
        apply ihr (scaleP4 v0) (addP4 v1 v2) (scaleP4 v2) (2 * dp) h0 h1 d0 d1 du hdp2 hdu hchk.2
          hp hp3 hg hh0_0 hd2_0 hd3 ?_ hh0 hh1 hd0 hd1
        refine ⟨![w 0, 2 * w 1, w 2 - w 1],
          fun r => by match r with | 0 => simp; exact hw0 0 | 1 => simp; linarith [hw0 1] | 2 => simp; linarith,
          by simp [Fin.sum_univ_three]; linarith, fun j => ?_⟩
        rw [hpeq j]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hsc, hmid_pt]
        ring
    | 0, 0 | 0, _ + 3 | 1, 0 | 1, 1 | 1, _ + 3 | _ + 2, _ => cases hchk

/-! ### Helper: 2D and 3D Box-Slab Convexity Lemmas (for Tail B2 Interior) -/

/-- Elementary 1D convex combination: if `a ≤ x ≤ b`, then `x` is a convex combination of `a` and `b`. -/
lemma mem_Icc_conv {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) * a + t * b := by
  by_cases hab : a = b
  · exact ⟨0, le_rfl, by norm_num, by linarith⟩
  · have hlt : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (hax.trans hxb) hab)
    refine ⟨(x - a) / (b - a), div_nonneg (by linarith) hlt.le, (div_le_one hlt).mpr (by linarith), ?_⟩
    have hm := div_mul_cancel₀ (x - a) hlt.ne'
    linear_combination -hm

/-- Convexity on a 2D clipped rectangle `[y0, y1] × [z0, z1] ∩ {lo ≤ y + z ≤ hi}`:
any convex predicate `P : ℝ → ℝ → Prop` that holds on all corners in the slab and all
boundary intersections with `y + z = lo` or `y + z = hi` holds on the entire clipped rectangle! -/
lemma slab2D_convex {P : ℝ → ℝ → Prop}
    (hconv : ∀ {y1' z1' y2' z2' t : ℝ}, 0 ≤ t → t ≤ 1 → P y1' z1' → P y2' z2' →
      P ((1 - t) * y1' + t * y2') ((1 - t) * z1' + t * z2'))
    {y0 y1 z0 z1 lo hi : ℝ}
    (hcor : ∀ y ∈ ({y0, y1} : Finset ℝ), ∀ z ∈ ({z0, z1} : Finset ℝ), lo ≤ y + z → y + z ≤ hi → P y z)
    (hy_edge : ∀ tgt ∈ ({lo, hi} : Finset ℝ), ∀ z ∈ ({z0, z1} : Finset ℝ), y0 ≤ tgt - z → tgt - z ≤ y1 → P (tgt - z) z)
    (hz_edge : ∀ tgt ∈ ({lo, hi} : Finset ℝ), ∀ y ∈ ({y0, y1} : Finset ℝ), z0 ≤ tgt - y → tgt - y ≤ z1 → P y (tgt - y))
    {y z : ℝ} (hy0 : y0 ≤ y) (hy1 : y ≤ y1) (hz0 : z0 ≤ z) (hz1 : z ≤ z1)
    (hlo : lo ≤ y + z) (hhi : y + z ≤ hi) : P y z := by
  -- Helper: any point on one of the 4 boundary segments of [y0,y1] × [z0,z1] inside the slab satisfies P!
  have hfixed_y : ∀ yb ∈ ({y0, y1} : Finset ℝ), ∀ zb : ℝ,
      z0 ≤ zb → zb ≤ z1 → lo ≤ yb + zb → yb + zb ≤ hi → P yb zb := by
    intro yb hyb zb hzb0 hzb1 hblo hbhi
    let zlo := max z0 (lo - yb)
    let zhi := min z1 (hi - yb)
    obtain ⟨t, ht0, ht1, hzeq⟩ := mem_Icc_conv (a := zlo) (b := zhi) (x := zb)
      (max_le hzb0 (by linarith)) (le_min hzb1 (by linarith))
    have hPlo : P yb zlo := by
      dsimp only [zlo]
      rcases max_cases z0 (lo - yb) with ⟨h, hle⟩ | ⟨h, hlt⟩
      · rw [h]; exact hcor yb hyb z0 (by simp) (by linarith) (by linarith)
      · rw [h]; exact hz_edge lo (by simp) yb hyb (by linarith) (by linarith)
    have hPhi : P yb zhi := by
      dsimp only [zhi]
      rcases min_cases z1 (hi - yb) with ⟨h, hle⟩ | ⟨h, hlt⟩
      · rw [h]; exact hcor yb hyb z1 (by simp) (by linarith) (by linarith)
      · rw [h]; exact hz_edge hi (by simp) yb hyb (by linarith) (by linarith)
    have := hconv ht0 ht1 hPlo hPhi
    have hyid : (1 - t) * yb + t * yb = yb := by ring
    rw [hyid, ← hzeq] at this
    exact this
  have hfixed_z : ∀ zb ∈ ({z0, z1} : Finset ℝ), ∀ yb : ℝ,
      y0 ≤ yb → yb ≤ y1 → lo ≤ yb + zb → yb + zb ≤ hi → P yb zb := by
    intro zb hzb yb hyb0 hyb1 hblo hbhi
    let ylo := max y0 (lo - zb)
    let yhi := min y1 (hi - zb)
    obtain ⟨t, ht0, ht1, hyeq⟩ := mem_Icc_conv (a := ylo) (b := yhi) (x := yb)
      (max_le hyb0 (by linarith)) (le_min hyb1 (by linarith))
    have hPlo : P ylo zb := by
      dsimp only [ylo]
      rcases max_cases y0 (lo - zb) with ⟨h, hle⟩ | ⟨h, hlt⟩
      · rw [h]; exact hcor y0 (by simp) zb hzb (by linarith) (by linarith)
      · rw [h]; exact hy_edge lo (by simp) zb hzb (by linarith) (by linarith)
    have hPhi : P yhi zb := by
      dsimp only [yhi]
      rcases min_cases y1 (hi - zb) with ⟨h, hle⟩ | ⟨h, hlt⟩
      · rw [h]; exact hcor y1 (by simp) zb hzb (by linarith) (by linarith)
      · rw [h]; exact hy_edge hi (by simp) zb hzb (by linarith) (by linarith)
    have := hconv ht0 ht1 hPlo hPhi
    have hzid : (1 - t) * zb + t * zb = zb := by ring
    rw [← hyeq, hzid] at this
    exact this
  -- Now move along the constant-sum line s ↦ (y + s, z - s) to both boundary hits!
  let sHi := min (y1 - y) (z - z0)
  let sLo := min (y - y0) (z1 - z)
  have hsHi0 : 0 ≤ sHi := le_min (by linarith) (by linarith)
  have hsLo0 : 0 ≤ sLo := le_min (by linarith) (by linarith)
  have hPHi : P (y + sHi) (z - sHi) := by
    dsimp only [sHi]
    rcases min_cases (y1 - y) (z - z0) with ⟨h, hle⟩ | ⟨h, hlt⟩
    · rw [h, show y + (y1 - y) = y1 by ring]
      exact hfixed_y y1 (by simp) _ (by linarith) (by linarith) (by linarith) (by linarith)
    · rw [h, show z - (z - z0) = z0 by ring]
      exact hfixed_z z0 (by simp) _ (by linarith) (by linarith) (by linarith) (by linarith)
  have hPLo : P (y - sLo) (z + sLo) := by
    dsimp only [sLo]
    rcases min_cases (y - y0) (z1 - z) with ⟨h, hle⟩ | ⟨h, hlt⟩
    · rw [h, show y - (y - y0) = y0 by ring]
      exact hfixed_y y0 (by simp) _ (by linarith) (by linarith) (by linarith) (by linarith)
    · rw [h, show z + (z1 - z) = z1 by ring]
      exact hfixed_z z1 (by simp) _ (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨t, ht0, ht1, h0eq⟩ := mem_Icc_conv (a := -sLo) (b := sHi) (x := 0) (by linarith) hsHi0
  have := hconv ht0 ht1 hPLo hPHi
  have hy_id : (1 - t) * (y - sLo) + t * (y + sHi) = y := by linear_combination -h0eq
  have hz_id : (1 - t) * (z + sLo) + t * (z - sHi) = z := by linear_combination h0eq
  rw [hy_id, hz_id] at this
  exact this

/-- 2-point convexity of `dualPersp3` (direct specialization of `dualPersp3_concave_fin` to `N = 2`). -/
lemma dualPersp3_convex2 {lam : Fin 3 → ℝ} {F : Fin 3 → Fin 3 → ℝ} {u3 : Fin 3 → ℝ} {B : ℝ}
    (hlam : ∀ j, 0 ≤ lam j) {p1 p2 : Fin 4 → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hp1 : p1 3 < 1) (hp2 : p2 3 < 1)
    (h1 : B ≤ dualPersp3 lam F u3 p1) (h2 : B ≤ dualPersp3 lam F u3 p2) :
    (1 - t) * p1 3 + t * p2 3 < 1 ∧
    B ≤ dualPersp3 lam F u3 (fun i => (1 - t) * p1 i + t * p2 i) := by
  refine ⟨?_, ?_⟩
  · by_cases ht : t = 0
    · subst ht; linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      have h1' : 0 ≤ (1 - t) * (1 - p1 3) := mul_nonneg (by linarith) (by linarith)
      have h2' : 0 < t * (1 - p2 3) := mul_pos ht_pos (by linarith)
      linarith
  have hc := dualPersp3_concave_fin lam F u3 hlam ![p1, p2] ![1 - t, t]
    (fun r => by match r with | 0 => simp; linarith | 1 => simp; exact ht0)
    (by simp [Fin.sum_univ_two])
    (fun r => by match r with | 0 => exact hp1 | 1 => exact hp2)
    (fun r => by match r with | 0 => exact h1 | 1 => exact h2)
  have hfun : (fun i => ∑ r : Fin 2, (![1 - t, t] r) * (![p1, p2] r i)) =
      fun i => (1 - t) * p1 i + t * p2 i := by
    ext i; simp [Fin.sum_univ_two]
  rwa [hfun] at hc

set_option maxHeartbeats 1600000 in
/-- Soundness of `checkB2Int` on any 3D clipped box `[x0/dp, x1/dp] × [y0/dp, y1/dp] × [z0/dp, z1/dp] ∩ {4/5 ≤ x+y+z ≤ 1}`. -/
lemma checkB2Int_sound (tr : B2IntTree) :
    ∀ (x0 x1 y0 y1 z0 z1 dp h0 h1 d0 d1 du : ℤ),
      0 < dp → 5 ∣ dp → 0 < du →
      checkB2Int tr x0 x1 y0 y1 z0 z1 dp h0 h1 d0 d1 du = true →
      ∀ {h d2 d3 : ℝ} {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ},
        Simplex p → p 3 ≤ 1 / 5 → UnitGap M → 0 ≤ h → 0 ≤ d2 → 5 / 2 ≤ d3 →
        (x0 : ℝ) / (dp : ℝ) ≤ p 0 → p 0 ≤ (x1 : ℝ) / (dp : ℝ) →
        (y0 : ℝ) / (dp : ℝ) ≤ p 1 → p 1 ≤ (y1 : ℝ) / (dp : ℝ) →
        (z0 : ℝ) / (dp : ℝ) ≤ p 2 → p 2 ≤ (z1 : ℝ) / (dp : ℝ) →
        (h0 : ℝ) / (du : ℝ) ≤ h → h ≤ (h1 : ℝ) / (du : ℝ) →
        (d0 : ℝ) / (du : ℝ) ≤ d2 → d2 ≤ (d1 : ℝ) / (du : ℝ) →
        (3 / 32 : ℝ) ≤ Phi4 (muOfGaps h d2 d3) p M := by
  induction tr with
  | empty =>
    intro x0 x1 y0 y1 z0 z1 dp h0 h1 d0 d1 du hdp hdvd hdu hchk h d2 d3 p M hp hp3 hg hh0_0 hd2_0 hd3
      hx0 hx1 hy0 hy1 hz0 hz1 hh0 hh1 hd0 hd1
    simp only [checkB2Int, decide_eq_true_eq] at hchk
    have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.2
    have hdpR : (0 : ℝ) < (dp : ℝ) := by exact_mod_cast hdp
    exfalso
    rcases hchk with hgt | hlt
    · have hgtR : (dp : ℝ) < (x0 : ℝ) + (y0 : ℝ) + (z0 : ℝ) := by exact_mod_cast hgt
      have h1 : (1 : ℝ) < (x0 : ℝ) / (dp : ℝ) + (y0 : ℝ) / (dp : ℝ) + (z0 : ℝ) / (dp : ℝ) := by
        rw [← add_div, ← add_div, lt_div_iff₀ hdpR]; linarith
      linarith [hp.1 3]
    · have hltR : 5 * ((x1 : ℝ) + (y1 : ℝ) + (z1 : ℝ)) < 4 * (dp : ℝ) := by exact_mod_cast hlt
      have h1 : (x1 : ℝ) / (dp : ℝ) + (y1 : ℝ) / (dp : ℝ) + (z1 : ℝ) / (dp : ℝ) < 4 / 5 := by
        rw [← add_div, ← add_div, div_lt_div_iff₀ hdpR (by norm_num)]; linarith
      linarith
  | leaf d =>
    intro x0 x1 y0 y1 z0 z1 dp h0 h1 d0 d1 du hdp hdvd hdu hchk h d2 d3 p M hp hp3 hg hh0_0 hd2_0 hd3
      hx0 hx1 hy0 hy1 hz0 hz1 hh0 hh1 hd0 hd1
    simp only [checkB2Int, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true] at hchk
    obtain ⟨hne, hall⟩ := hchk
    obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil _ hne
    have hs0 := checkVertCorners_sound (hall v0 hv0) hdu hh0 hh1 hd0 hd1
    let lam : Fin 3 → ℝ := ![(d.l0 : ℝ) / 10000, (d.l1 : ℝ) / 10000, (d.l2 : ℝ) / 10000]
    let F : Fin 3 → Fin 3 → ℝ :=
      ![![(-(d.f01 + d.f02) : ℝ) / 100000, (d.f01 : ℝ) / 100000, (d.f02 : ℝ) / 100000],
        ![(d.f10 : ℝ) / 100000, (-(d.f10 + d.f12) : ℝ) / 100000, (d.f12 : ℝ) / 100000],
        ![(d.f20 : ℝ) / 100000, (d.f21 : ℝ) / 100000, (-(d.f20 + d.f21) : ℝ) / 100000]]
    let P3 : ℝ → ℝ → ℝ → Prop := fun x y z =>
      1 - x - y - z < 1 ∧ (3 / 32 : ℝ) ≤ dualPersp3 lam F ![h + d2, d2, 0] ![x, y, z, 1 - x - y - z]
    have hP3_conv : ∀ {a1 b1 c1 a2 b2 c2 t : ℝ}, 0 ≤ t → t ≤ 1 → P3 a1 b1 c1 → P3 a2 b2 c2 →
        P3 ((1 - t) * a1 + t * a2) ((1 - t) * b1 + t * b2) ((1 - t) * c1 + t * c2) := by
      intro a1 b1 c1 a2 b2 c2 t ht0 ht1 h1 h2
      have hc := dualPersp3_convex2 (lam := lam) (F := F) (u3 := ![h + d2, d2, 0]) (B := 3 / 32)
        hs0.1.1 ht0 ht1 (by simpa using h1.1) (by simpa using h2.1) h1.2 h2.2
      have hvec : (fun i => (1 - t) * (![a1, b1, c1, 1 - a1 - b1 - c1] i) + t * (![a2, b2, c2, 1 - a2 - b2 - c2] i)) =
          ![(1 - t) * a1 + t * a2, (1 - t) * b1 + t * b2, (1 - t) * c1 + t * c2,
            1 - ((1 - t) * a1 + t * a2) - ((1 - t) * b1 + t * b2) - ((1 - t) * c1 + t * c2)] := by
        ext i; match i with
        | 0 => simp
        | 1 => simp
        | 2 => simp
        | 3 => simp; ring
      rw [hvec] at hc
      have hlt1 : 1 - ((1 - t) * a1 + t * a2) - ((1 - t) * b1 + t * b2) - ((1 - t) * c1 + t * c2) < 1 := by
        have h1' := h1.1; have h2' := h2.1
        have := hc.1
        simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at this
        linarith
      exact ⟨hlt1, hc.2⟩
    have hdpR : (0 : ℝ) < (dp : ℝ) := by exact_mod_cast hdp
    have hlo_eq : ((4 * (dp / 5) : ℤ) : ℝ) / (dp : ℝ) = 4 / 5 := by
      rcases hdvd with ⟨k, hk⟩
      have h5 : (5 : ℤ) ≠ 0 := by decide
      rw [hk, Int.mul_ediv_cancel_left k h5]; push_cast
      have hkr : (k : ℝ) ≠ 0 := by
        intro h0
        have hdp0 : (dp : ℝ) = 0 := by rw [hk]; push_cast; rw [h0, mul_zero]
        exact hdpR.ne' hdp0
      field_simp [hkr]
    -- Every vertex v ∈ clipBoxVerts satisfies P3 (v.p0/dp) (v.p1/dp) (v.p2/dp)!
    have hmem_P3 : ∀ v ∈ clipBoxVerts x0 x1 y0 y1 z0 z1 dp,
        P3 ((v.p0 : ℝ) / (dp : ℝ)) ((v.p1 : ℝ) / (dp : ℝ)) ((v.p2 : ℝ) / (dp : ℝ)) := by
      intro v hv
      have hcv := hall v hv
      have hsv := checkVertCorners_sound hcv hdu hh0 hh1 hd0 hd1
      -- Extract v.p0+v.p1+v.p2+v.p3 = dp and 5*v.p3 ≤ dp from hcv
      simp only [checkVertCorners, Bool.and_eq_true, checkVertB2_eq_core] at hcv
      have h1 := hcv.1.1.1
      unfold checkB2PerspVertInt at h1
      split_ifs at h1 with hcond
      have h5 : 5 * v.p3 ≤ dp := hcond.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hsumI : v.p0 + v.p1 + v.p2 + v.p3 = dp := hcond.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hsumR : (v.p0 : ℝ) + (v.p1 : ℝ) + (v.p2 : ℝ) + (v.p3 : ℝ) = (dp : ℝ) := by exact_mod_cast hsumI
      have h5R : 5 * (v.p3 : ℝ) ≤ (dp : ℝ) := by exact_mod_cast h5
      have hp3_eq : 1 - (v.p0 : ℝ) / (dp : ℝ) - (v.p1 : ℝ) / (dp : ℝ) - (v.p2 : ℝ) / (dp : ℝ) = (v.p3 : ℝ) / (dp : ℝ) := by
        field_simp [hdpR.ne']; linarith
      refine ⟨by rw [hp3_eq, div_lt_one hdpR]; linarith, ?_⟩
      have hv_eq : ![(v.p0 : ℝ) / (dp : ℝ), (v.p1 : ℝ) / (dp : ℝ), (v.p2 : ℝ) / (dp : ℝ),
          1 - (v.p0 : ℝ) / (dp : ℝ) - (v.p1 : ℝ) / (dp : ℝ) - (v.p2 : ℝ) / (dp : ℝ)] = p4ToReal v dp := by
        rw [hp3_eq]; rfl
      rw [hv_eq]
      exact hsv.2.2.2
    -- Helper: lift integer membership in clipBoxVerts to real coordinates
    have hcor3 : ∀ x ∈ ({x0, x1} : Finset ℤ), ∀ y ∈ ({y0, y1} : Finset ℤ), ∀ z ∈ ({z0, z1} : Finset ℤ),
        (4 / 5 : ℝ) ≤ (x : ℝ) / (dp : ℝ) + (y : ℝ) / (dp : ℝ) + (z : ℝ) / (dp : ℝ) →
        (x : ℝ) / (dp : ℝ) + (y : ℝ) / (dp : ℝ) + (z : ℝ) / (dp : ℝ) ≤ 1 →
        P3 ((x : ℝ) / (dp : ℝ)) ((y : ℝ) / (dp : ℝ)) ((z : ℝ) / (dp : ℝ)) := by
      intro x hx y hy z hz hlo hhi
      have hloI : 4 * (dp / 5) ≤ x + y + z := by
        have : ((4 * (dp / 5) : ℤ) : ℝ) ≤ ((x + y + z : ℤ) : ℝ) := by
          rw [← div_le_div_iff_of_pos_right hdpR, hlo_eq]; push_cast; rw [add_div, add_div]; exact hlo
        exact_mod_cast this
      have hhiI : x + y + z ≤ dp := by
        have : ((x + y + z : ℤ) : ℝ) ≤ (dp : ℝ) := by
          rw [← div_le_one hdpR]; push_cast; rw [add_div, add_div]; exact hhi
        exact_mod_cast this
      have hmem : P4I.mk x y z (dp - (x + y + z)) ∈ clipBoxVerts x0 x1 y0 y1 z0 z1 dp := by
        unfold clipBoxVerts
        rw [List.mem_append]; left
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        refine ⟨x, by simpa using hx, y, by simpa using hy, z, by simpa using hz, ?_⟩
        have hc : (decide (4 * (dp / 5) ≤ x + y + z) && decide (x + y + z ≤ dp)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hloI, hhiI⟩
        simp only [hc, ite_true, List.mem_singleton]
      exact hmem_P3 _ hmem
    have hedge_x : ∀ tgt ∈ ({4 * (dp / 5), dp} : Finset ℤ),
        ∀ y ∈ ({y0, y1} : Finset ℤ), ∀ z ∈ ({z0, z1} : Finset ℤ),
        (x0 : ℝ) / (dp : ℝ) ≤ (tgt : ℝ) / (dp : ℝ) - (y : ℝ) / (dp : ℝ) - (z : ℝ) / (dp : ℝ) →
        (tgt : ℝ) / (dp : ℝ) - (y : ℝ) / (dp : ℝ) - (z : ℝ) / (dp : ℝ) ≤ (x1 : ℝ) / (dp : ℝ) →
        P3 ((tgt : ℝ) / (dp : ℝ) - (y : ℝ) / (dp : ℝ) - (z : ℝ) / (dp : ℝ)) ((y : ℝ) / (dp : ℝ)) ((z : ℝ) / (dp : ℝ)) := by
      intro tgt htgt y hy z hz hlo hhi
      have hx_eq : (tgt : ℝ) / (dp : ℝ) - (y : ℝ) / (dp : ℝ) - (z : ℝ) / (dp : ℝ) = ((tgt - y - z : ℤ) : ℝ) / (dp : ℝ) := by
        push_cast; ring
      rw [hx_eq] at hlo hhi ⊢
      have hloI : x0 ≤ tgt - y - z := by exact_mod_cast (div_le_div_iff_of_pos_right hdpR).mp hlo
      have hhiI : tgt - y - z ≤ x1 := by exact_mod_cast (div_le_div_iff_of_pos_right hdpR).mp hhi
      have hmem : P4I.mk (tgt - y - z) y z (dp - tgt) ∈ clipBoxVerts x0 x1 y0 y1 z0 z1 dp := by
        unfold clipBoxVerts
        rw [List.mem_append]; right
        rw [List.mem_flatMap]
        refine ⟨tgt, by simpa using htgt, ?_⟩
        rw [List.mem_append]; left; rw [List.mem_append]; left
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        refine ⟨y, by simpa using hy, z, by simpa using hz, ?_⟩
        have hc : (decide (x0 ≤ tgt - y - z) && decide (tgt - y - z ≤ x1)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hloI, hhiI⟩
        simp only [hc, ite_true, List.mem_singleton]
      exact hmem_P3 _ hmem
    have hedge_y : ∀ tgt ∈ ({4 * (dp / 5), dp} : Finset ℤ),
        ∀ x ∈ ({x0, x1} : Finset ℤ), ∀ z ∈ ({z0, z1} : Finset ℤ),
        (y0 : ℝ) / (dp : ℝ) ≤ (tgt : ℝ) / (dp : ℝ) - (x : ℝ) / (dp : ℝ) - (z : ℝ) / (dp : ℝ) →
        (tgt : ℝ) / (dp : ℝ) - (x : ℝ) / (dp : ℝ) - (z : ℝ) / (dp : ℝ) ≤ (y1 : ℝ) / (dp : ℝ) →
        P3 ((x : ℝ) / (dp : ℝ)) ((tgt : ℝ) / (dp : ℝ) - (x : ℝ) / (dp : ℝ) - (z : ℝ) / (dp : ℝ)) ((z : ℝ) / (dp : ℝ)) := by
      intro tgt htgt x hx z hz hlo hhi
      have hy_eq : (tgt : ℝ) / (dp : ℝ) - (x : ℝ) / (dp : ℝ) - (z : ℝ) / (dp : ℝ) = ((tgt - x - z : ℤ) : ℝ) / (dp : ℝ) := by
        push_cast; ring
      rw [hy_eq] at hlo hhi ⊢
      have hloI : y0 ≤ tgt - x - z := by exact_mod_cast (div_le_div_iff_of_pos_right hdpR).mp hlo
      have hhiI : tgt - x - z ≤ y1 := by exact_mod_cast (div_le_div_iff_of_pos_right hdpR).mp hhi
      have hmem : P4I.mk x (tgt - x - z) z (dp - tgt) ∈ clipBoxVerts x0 x1 y0 y1 z0 z1 dp := by
        unfold clipBoxVerts
        rw [List.mem_append]; right
        rw [List.mem_flatMap]
        refine ⟨tgt, by simpa using htgt, ?_⟩
        rw [List.mem_append]; left; rw [List.mem_append]; right
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        refine ⟨x, by simpa using hx, z, by simpa using hz, ?_⟩
        have hc : (decide (y0 ≤ tgt - x - z) && decide (tgt - x - z ≤ y1)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hloI, hhiI⟩
        simp only [hc, ite_true, List.mem_singleton]
      exact hmem_P3 _ hmem
    have hedge_z : ∀ tgt ∈ ({4 * (dp / 5), dp} : Finset ℤ),
        ∀ x ∈ ({x0, x1} : Finset ℤ), ∀ y ∈ ({y0, y1} : Finset ℤ),
        (z0 : ℝ) / (dp : ℝ) ≤ (tgt : ℝ) / (dp : ℝ) - (x : ℝ) / (dp : ℝ) - (y : ℝ) / (dp : ℝ) →
        (tgt : ℝ) / (dp : ℝ) - (x : ℝ) / (dp : ℝ) - (y : ℝ) / (dp : ℝ) ≤ (z1 : ℝ) / (dp : ℝ) →
        P3 ((x : ℝ) / (dp : ℝ)) ((y : ℝ) / (dp : ℝ)) ((tgt : ℝ) / (dp : ℝ) - (x : ℝ) / (dp : ℝ) - (y : ℝ) / (dp : ℝ)) := by
      intro tgt htgt x hx y hy hlo hhi
      have hz_eq : (tgt : ℝ) / (dp : ℝ) - (x : ℝ) / (dp : ℝ) - (y : ℝ) / (dp : ℝ) = ((tgt - x - y : ℤ) : ℝ) / (dp : ℝ) := by
        push_cast; ring
      rw [hz_eq] at hlo hhi ⊢
      have hloI : z0 ≤ tgt - x - y := by exact_mod_cast (div_le_div_iff_of_pos_right hdpR).mp hlo
      have hhiI : tgt - x - y ≤ z1 := by exact_mod_cast (div_le_div_iff_of_pos_right hdpR).mp hhi
      have hmem : P4I.mk x y (tgt - x - y) (dp - tgt) ∈ clipBoxVerts x0 x1 y0 y1 z0 z1 dp := by
        unfold clipBoxVerts
        rw [List.mem_append]; right
        rw [List.mem_flatMap]
        refine ⟨tgt, by simpa using htgt, ?_⟩
        rw [List.mem_append]; right
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        refine ⟨x, by simpa using hx, y, by simpa using hy, ?_⟩
        have hc : (decide (z0 ≤ tgt - x - y) && decide (tgt - x - y ≤ z1)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hloI, hhiI⟩
        simp only [hc, ite_true, List.mem_singleton]
      exact hmem_P3 _ hmem
    -- Now slice p 0 ∈ [max (x0/dp) (4/5 - p 1 - p 2), min (x1/dp) (1 - p 1 - p 2)]!
    have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.2
    let xlo := max ((x0 : ℝ) / (dp : ℝ)) (4 / 5 - p 1 - p 2)
    let xhi := min ((x1 : ℝ) / (dp : ℝ)) (1 - p 1 - p 2)
    obtain ⟨tx, htx0, htx1, hpx⟩ := mem_Icc_conv (a := xlo) (b := xhi) (x := p 0)
      (max_le hx0 (by linarith)) (le_min hx1 (by linarith [hp.1 3]))
    -- Helper: P3 holds on any fixed face x ∈ {x0/dp, x1/dp} via slab2D_convex!
    have hface_x : ∀ xi ∈ ({x0, x1} : Finset ℤ),
        (4 / 5 : ℝ) ≤ (xi : ℝ) / (dp : ℝ) + p 1 + p 2 →
        (xi : ℝ) / (dp : ℝ) + p 1 + p 2 ≤ 1 →
        P3 ((xi : ℝ) / (dp : ℝ)) (p 1) (p 2) := by
      intro xi hxi hslo hshi
      exact slab2D_convex (P := fun y z => P3 ((xi : ℝ) / (dp : ℝ)) y z)
        (fun ht0 ht1 h1 h2 => by
          have := hP3_conv ht0 ht1 h1 h2
          rwa [show (1 - _) * ((xi : ℝ) / (dp : ℝ)) + _ * ((xi : ℝ) / (dp : ℝ)) = (xi : ℝ) / (dp : ℝ) by ring] at this)
        (y0 := (y0 : ℝ) / (dp : ℝ)) (y1 := (y1 : ℝ) / (dp : ℝ))
        (z0 := (z0 : ℝ) / (dp : ℝ)) (z1 := (z1 : ℝ) / (dp : ℝ))
        (lo := 4 / 5 - (xi : ℝ) / (dp : ℝ)) (hi := 1 - (xi : ℝ) / (dp : ℝ))
        (fun y hy z hz h1 h2 => by
          simp only [mem_insert, mem_singleton] at hy hz
          rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
            exact hcor3 xi hxi _ (by simp) _ (by simp) (by linarith only [h1]) (by linarith only [h2]))
        (fun tgt htgt z hz h1 h2 => by
          simp only [mem_insert, mem_singleton] at htgt hz
          rcases htgt with rfl | rfl <;> rcases hz with rfl | rfl
          · have hrew : 4 / 5 - (xi : ℝ) / (dp : ℝ) - (z0 : ℝ) / (dp : ℝ) =
                ((4 * (dp / 5) : ℤ) : ℝ) / (dp : ℝ) - (xi : ℝ) / (dp : ℝ) - (z0 : ℝ) / (dp : ℝ) := by rw [hlo_eq]
            rw [hrew] at h1 h2 ⊢; exact hedge_y (4 * (dp / 5)) (by simp) xi hxi z0 (by simp) h1 h2
          · have hrew : 4 / 5 - (xi : ℝ) / (dp : ℝ) - (z1 : ℝ) / (dp : ℝ) =
                ((4 * (dp / 5) : ℤ) : ℝ) / (dp : ℝ) - (xi : ℝ) / (dp : ℝ) - (z1 : ℝ) / (dp : ℝ) := by rw [hlo_eq]
            rw [hrew] at h1 h2 ⊢; exact hedge_y (4 * (dp / 5)) (by simp) xi hxi z1 (by simp) h1 h2
          · have hrew : 1 - (xi : ℝ) / (dp : ℝ) - (z0 : ℝ) / (dp : ℝ) =
                (dp : ℝ) / (dp : ℝ) - (xi : ℝ) / (dp : ℝ) - (z0 : ℝ) / (dp : ℝ) := by rw [div_self hdpR.ne']
            rw [hrew] at h1 h2 ⊢; exact hedge_y dp (by simp) xi hxi z0 (by simp) h1 h2
          · have hrew : 1 - (xi : ℝ) / (dp : ℝ) - (z1 : ℝ) / (dp : ℝ) =
                (dp : ℝ) / (dp : ℝ) - (xi : ℝ) / (dp : ℝ) - (z1 : ℝ) / (dp : ℝ) := by rw [div_self hdpR.ne']
            rw [hrew] at h1 h2 ⊢; exact hedge_y dp (by simp) xi hxi z1 (by simp) h1 h2)
        (fun tgt htgt y hy h1 h2 => by
          simp only [mem_insert, mem_singleton] at htgt hy
          rcases htgt with rfl | rfl <;> rcases hy with rfl | rfl
          · have hrew : 4 / 5 - (xi : ℝ) / (dp : ℝ) - (y0 : ℝ) / (dp : ℝ) =
                ((4 * (dp / 5) : ℤ) : ℝ) / (dp : ℝ) - (xi : ℝ) / (dp : ℝ) - (y0 : ℝ) / (dp : ℝ) := by rw [hlo_eq]
            rw [hrew] at h1 h2 ⊢; exact hedge_z (4 * (dp / 5)) (by simp) xi hxi y0 (by simp) h1 h2
          · have hrew : 4 / 5 - (xi : ℝ) / (dp : ℝ) - (y1 : ℝ) / (dp : ℝ) =
                ((4 * (dp / 5) : ℤ) : ℝ) / (dp : ℝ) - (xi : ℝ) / (dp : ℝ) - (y1 : ℝ) / (dp : ℝ) := by rw [hlo_eq]
            rw [hrew] at h1 h2 ⊢; exact hedge_z (4 * (dp / 5)) (by simp) xi hxi y1 (by simp) h1 h2
          · have hrew : 1 - (xi : ℝ) / (dp : ℝ) - (y0 : ℝ) / (dp : ℝ) =
                (dp : ℝ) / (dp : ℝ) - (xi : ℝ) / (dp : ℝ) - (y0 : ℝ) / (dp : ℝ) := by rw [div_self hdpR.ne']
            rw [hrew] at h1 h2 ⊢; exact hedge_z dp (by simp) xi hxi y0 (by simp) h1 h2
          · have hrew : 1 - (xi : ℝ) / (dp : ℝ) - (y1 : ℝ) / (dp : ℝ) =
                (dp : ℝ) / (dp : ℝ) - (xi : ℝ) / (dp : ℝ) - (y1 : ℝ) / (dp : ℝ) := by rw [div_self hdpR.ne']
            rw [hrew] at h1 h2 ⊢; exact hedge_z dp (by simp) xi hxi y1 (by simp) h1 h2)
        hy0 hy1 hz0 hz1 (by linarith only [hslo]) (by linarith only [hshi])
    -- Helper: P3 holds on any fixed hyperplane x + y + z = tgt/dp (tgt ∈ {4*(dp/5), dp}) via slab2D_convex!
    have hface_tgt : ∀ tgt ∈ ({4 * (dp / 5), dp} : Finset ℤ),
        (x0 : ℝ) / (dp : ℝ) ≤ (tgt : ℝ) / (dp : ℝ) - p 1 - p 2 →
        (tgt : ℝ) / (dp : ℝ) - p 1 - p 2 ≤ (x1 : ℝ) / (dp : ℝ) →
        P3 ((tgt : ℝ) / (dp : ℝ) - p 1 - p 2) (p 1) (p 2) := by
      intro tgt htgt hxlo hxhi
      exact slab2D_convex (P := fun y z => P3 ((tgt : ℝ) / (dp : ℝ) - y - z) y z)
        (fun {y1' z1' y2' z2' t'} ht0 ht1 h1 h2 => by
          have h := hP3_conv ht0 ht1 h1 h2
          rwa [show (1 - t') * ((tgt : ℝ) / (dp : ℝ) - y1' - z1') + t' * ((tgt : ℝ) / (dp : ℝ) - y2' - z2') =
            (tgt : ℝ) / (dp : ℝ) - ((1 - t') * y1' + t' * y2') - ((1 - t') * z1' + t' * z2') by ring] at h)
        (y0 := (y0 : ℝ) / (dp : ℝ)) (y1 := (y1 : ℝ) / (dp : ℝ))
        (z0 := (z0 : ℝ) / (dp : ℝ)) (z1 := (z1 : ℝ) / (dp : ℝ))
        (lo := (tgt : ℝ) / (dp : ℝ) - (x1 : ℝ) / (dp : ℝ))
        (hi := (tgt : ℝ) / (dp : ℝ) - (x0 : ℝ) / (dp : ℝ))
        (fun y hy z hz h1 h2 => by
          simp only [mem_insert, mem_singleton] at hy hz
          rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
          · exact hedge_x tgt htgt y0 (by simp) z0 (by simp) (by linarith only [h2]) (by linarith only [h1])
          · exact hedge_x tgt htgt y0 (by simp) z1 (by simp) (by linarith only [h2]) (by linarith only [h1])
          · exact hedge_x tgt htgt y1 (by simp) z0 (by simp) (by linarith only [h2]) (by linarith only [h1])
          · exact hedge_x tgt htgt y1 (by simp) z1 (by simp) (by linarith only [h2]) (by linarith only [h1]))
        (fun s hs z hz h1 h2 => by
          simp only [mem_insert, mem_singleton] at hs hz
          rcases hs with rfl | rfl <;> rcases hz with rfl | rfl
          · rw [show (tgt : ℝ) / (dp : ℝ) - ((tgt : ℝ) / (dp : ℝ) - (x1 : ℝ) / (dp : ℝ) - (z0 : ℝ) / (dp : ℝ)) -
              (z0 : ℝ) / (dp : ℝ) = (x1 : ℝ) / (dp : ℝ) by ring]
            exact hedge_y tgt htgt x1 (by simp) z0 (by simp) h1 h2
          · rw [show (tgt : ℝ) / (dp : ℝ) - ((tgt : ℝ) / (dp : ℝ) - (x1 : ℝ) / (dp : ℝ) - (z1 : ℝ) / (dp : ℝ)) -
              (z1 : ℝ) / (dp : ℝ) = (x1 : ℝ) / (dp : ℝ) by ring]
            exact hedge_y tgt htgt x1 (by simp) z1 (by simp) h1 h2
          · rw [show (tgt : ℝ) / (dp : ℝ) - ((tgt : ℝ) / (dp : ℝ) - (x0 : ℝ) / (dp : ℝ) - (z0 : ℝ) / (dp : ℝ)) -
              (z0 : ℝ) / (dp : ℝ) = (x0 : ℝ) / (dp : ℝ) by ring]
            exact hedge_y tgt htgt x0 (by simp) z0 (by simp) h1 h2
          · rw [show (tgt : ℝ) / (dp : ℝ) - ((tgt : ℝ) / (dp : ℝ) - (x0 : ℝ) / (dp : ℝ) - (z1 : ℝ) / (dp : ℝ)) -
              (z1 : ℝ) / (dp : ℝ) = (x0 : ℝ) / (dp : ℝ) by ring]
            exact hedge_y tgt htgt x0 (by simp) z1 (by simp) h1 h2)
        (fun s hs y hy h1 h2 => by
          simp only [mem_insert, mem_singleton] at hs hy
          rcases hs with rfl | rfl <;> rcases hy with rfl | rfl
          · rw [show (tgt : ℝ) / (dp : ℝ) - (y0 : ℝ) / (dp : ℝ) -
              ((tgt : ℝ) / (dp : ℝ) - (x1 : ℝ) / (dp : ℝ) - (y0 : ℝ) / (dp : ℝ)) = (x1 : ℝ) / (dp : ℝ) by ring]
            exact hedge_z tgt htgt x1 (by simp) y0 (by simp) h1 h2
          · rw [show (tgt : ℝ) / (dp : ℝ) - (y1 : ℝ) / (dp : ℝ) -
              ((tgt : ℝ) / (dp : ℝ) - (x1 : ℝ) / (dp : ℝ) - (y1 : ℝ) / (dp : ℝ)) = (x1 : ℝ) / (dp : ℝ) by ring]
            exact hedge_z tgt htgt x1 (by simp) y1 (by simp) h1 h2
          · rw [show (tgt : ℝ) / (dp : ℝ) - (y0 : ℝ) / (dp : ℝ) -
              ((tgt : ℝ) / (dp : ℝ) - (x0 : ℝ) / (dp : ℝ) - (y0 : ℝ) / (dp : ℝ)) = (x0 : ℝ) / (dp : ℝ) by ring]
            exact hedge_z tgt htgt x0 (by simp) y0 (by simp) h1 h2
          · rw [show (tgt : ℝ) / (dp : ℝ) - (y1 : ℝ) / (dp : ℝ) -
              ((tgt : ℝ) / (dp : ℝ) - (x0 : ℝ) / (dp : ℝ) - (y1 : ℝ) / (dp : ℝ)) = (x0 : ℝ) / (dp : ℝ) by ring]
            exact hedge_z tgt htgt x0 (by simp) y1 (by simp) h1 h2)
        hy0 hy1 hz0 hz1 (by linarith only [hxhi]) (by linarith only [hxlo])
    have hPlo : P3 xlo (p 1) (p 2) := by
      dsimp only [xlo]
      have hp3_0 : 0 ≤ p 3 := hp.1 3
      rcases max_cases ((x0 : ℝ) / (dp : ℝ)) (4 / 5 - p 1 - p 2) with ⟨h, hle⟩ | ⟨h, hlt⟩
      · rw [h]; exact hface_x x0 (by simp) (by linarith only [hle]) (by linarith only [hx0, hsum, hp3_0])
      · rw [h, ← hlo_eq]; exact hface_tgt (4 * (dp / 5)) (by simp) (by rw [hlo_eq]; linarith only [hlt]) (by rw [hlo_eq]; linarith only [hx1, hsum, hp3])
    have hPhi : P3 xhi (p 1) (p 2) := by
      dsimp only [xhi]
      have hp3_0 : 0 ≤ p 3 := hp.1 3
      rcases min_cases ((x1 : ℝ) / (dp : ℝ)) (1 - p 1 - p 2) with ⟨h, hle⟩ | ⟨h, hlt⟩
      · rw [h]; exact hface_x x1 (by simp) (by linarith only [hx1, hsum, hp3]) (by linarith only [hle])
      · rw [h, ← div_self hdpR.ne']
        exact hface_tgt dp (by simp) (by rw [div_self hdpR.ne']; linarith only [hx0, hsum, hp3_0]) (by rw [div_self hdpR.ne']; linarith only [hlt])
    have hPp := hP3_conv htx0 htx1 hPlo hPhi
    have hyid : (1 - tx) * p 1 + tx * p 1 = p 1 := by ring
    have hzid : (1 - tx) * p 2 + tx * p 2 = p 2 := by ring
    rw [← hpx, hyid, hzid] at hPp
    have hp_vec : ![p 0, p 1, p 2, 1 - p 0 - p 1 - p 2] = p := by
      ext j; match j with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 =>
        simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        linarith only [hsum]
    have hconc : (3 / 32 : ℝ) ≤ dualPersp3 lam F ![h + d2, d2, 0] p := by
      have h2 := hPp.2
      rw [hp_vec] at h2
      exact h2
    have hshift := Phi4_shift (muOfGaps h d2 d3) p M d3 hp
    have hpd := primal_dual_persp3_sound (mu := fun j => muOfGaps h d2 d3 j - d3)
      (M := fun i j => M i j - d3) hp (by linarith)
      (fun i j hij => by have := hg i j hij; linarith)
      (by simp only [muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
      (by simp only [muOfGaps, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; linarith)
      (by simp only [muOfGaps, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; linarith)
      hs0.1 hs0.2.1 hs0.2.2.1
    have hu3_eq : (fun j : Fin 3 => muOfGaps h d2 d3 j.castSucc - d3) = ![h + d2, d2, 0] := by
      ext j; match j with
      | 0 => simp [muOfGaps]
      | 1 => simp [muOfGaps]
      | 2 =>
        have h2c : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
        simp [h2c, muOfGaps]
    rw [hu3_eq, hshift] at hpd
    exact hconc.trans hpd
  | splitX l r ihl ihr =>
    intro x0 x1 y0 y1 z0 z1 dp h0 h1 d0 d1 du hdp hdvd hdu hchk h d2 d3 p M hp hp3 hg hh0_0 hd2_0 hd3
      hx0 hx1 hy0 hy1 hz0 hz1 hh0 hh1 hd0 hd1
    simp only [checkB2Int, Bool.and_eq_true] at hchk
    have hdp2 : 0 < 2 * dp := by omega
    have hdvd2 : 5 ∣ 2 * dp := dvd_mul_of_dvd_right hdvd 2
    have hdpR : (0 : ℝ) < (dp : ℝ) := by exact_mod_cast hdp
    have hsc : ∀ x : ℤ, ((2 * x : ℤ) : ℝ) / ((2 * dp : ℤ) : ℝ) = (x : ℝ) / (dp : ℝ) := fun x => by
      push_cast; field_simp [hdpR.ne']
    by_cases hm : p 0 ≤ ((x0 + x1 : ℤ) : ℝ) / ((2 * dp : ℤ) : ℝ)
    · exact ihl _ _ _ _ _ _ _ _ _ _ _ _ hdp2 hdvd2 hdu hchk.1 hp hp3 hg hh0_0 hd2_0 hd3
        (by rw [hsc]; exact hx0) hm (by rw [hsc]; exact hy0) (by rw [hsc]; exact hy1)
        (by rw [hsc]; exact hz0) (by rw [hsc]; exact hz1) hh0 hh1 hd0 hd1
    · push Not at hm
      exact ihr _ _ _ _ _ _ _ _ _ _ _ _ hdp2 hdvd2 hdu hchk.2 hp hp3 hg hh0_0 hd2_0 hd3
        hm.le (by rw [hsc]; exact hx1) (by rw [hsc]; exact hy0) (by rw [hsc]; exact hy1)
        (by rw [hsc]; exact hz0) (by rw [hsc]; exact hz1) hh0 hh1 hd0 hd1
  | splitY l r ihl ihr =>
    intro x0 x1 y0 y1 z0 z1 dp h0 h1 d0 d1 du hdp hdvd hdu hchk h d2 d3 p M hp hp3 hg hh0_0 hd2_0 hd3
      hx0 hx1 hy0 hy1 hz0 hz1 hh0 hh1 hd0 hd1
    simp only [checkB2Int, Bool.and_eq_true] at hchk
    have hdp2 : 0 < 2 * dp := by omega
    have hdvd2 : 5 ∣ 2 * dp := dvd_mul_of_dvd_right hdvd 2
    have hdpR : (0 : ℝ) < (dp : ℝ) := by exact_mod_cast hdp
    have hsc : ∀ x : ℤ, ((2 * x : ℤ) : ℝ) / ((2 * dp : ℤ) : ℝ) = (x : ℝ) / (dp : ℝ) := fun x => by
      push_cast; field_simp [hdpR.ne']
    by_cases hm : p 1 ≤ ((y0 + y1 : ℤ) : ℝ) / ((2 * dp : ℤ) : ℝ)
    · exact ihl _ _ _ _ _ _ _ _ _ _ _ _ hdp2 hdvd2 hdu hchk.1 hp hp3 hg hh0_0 hd2_0 hd3
        (by rw [hsc]; exact hx0) (by rw [hsc]; exact hx1) (by rw [hsc]; exact hy0) hm
        (by rw [hsc]; exact hz0) (by rw [hsc]; exact hz1) hh0 hh1 hd0 hd1
    · push Not at hm
      exact ihr _ _ _ _ _ _ _ _ _ _ _ _ hdp2 hdvd2 hdu hchk.2 hp hp3 hg hh0_0 hd2_0 hd3
        (by rw [hsc]; exact hx0) (by rw [hsc]; exact hx1) hm.le (by rw [hsc]; exact hy1)
        (by rw [hsc]; exact hz0) (by rw [hsc]; exact hz1) hh0 hh1 hd0 hd1
  | splitZ l r ihl ihr =>
    intro x0 x1 y0 y1 z0 z1 dp h0 h1 d0 d1 du hdp hdvd hdu hchk h d2 d3 p M hp hp3 hg hh0_0 hd2_0 hd3
      hx0 hx1 hy0 hy1 hz0 hz1 hh0 hh1 hd0 hd1
    simp only [checkB2Int, Bool.and_eq_true] at hchk
    have hdp2 : 0 < 2 * dp := by omega
    have hdvd2 : 5 ∣ 2 * dp := dvd_mul_of_dvd_right hdvd 2
    have hdpR : (0 : ℝ) < (dp : ℝ) := by exact_mod_cast hdp
    have hsc : ∀ x : ℤ, ((2 * x : ℤ) : ℝ) / ((2 * dp : ℤ) : ℝ) = (x : ℝ) / (dp : ℝ) := fun x => by
      push_cast; field_simp [hdpR.ne']
    by_cases hm : p 2 ≤ ((z0 + z1 : ℤ) : ℝ) / ((2 * dp : ℤ) : ℝ)
    · exact ihl _ _ _ _ _ _ _ _ _ _ _ _ hdp2 hdvd2 hdu hchk.1 hp hp3 hg hh0_0 hd2_0 hd3
        (by rw [hsc]; exact hx0) (by rw [hsc]; exact hx1) (by rw [hsc]; exact hy0) (by rw [hsc]; exact hy1)
        (by rw [hsc]; exact hz0) hm hh0 hh1 hd0 hd1
    · push Not at hm
      exact ihr _ _ _ _ _ _ _ _ _ _ _ _ hdp2 hdvd2 hdu hchk.2 hp hp3 hg hh0_0 hd2_0 hd3
        (by rw [hsc]; exact hx0) (by rw [hsc]; exact hx1) (by rw [hsc]; exact hy0) (by rw [hsc]; exact hy1)
        hm.le (by rw [hsc]; exact hz1) hh0 hh1 hd0 hd1
  | splitH l r ihl ihr =>
    intro x0 x1 y0 y1 z0 z1 dp h0 h1 d0 d1 du hdp hdvd hdu hchk h d2 d3 p M hp hp3 hg hh0_0 hd2_0 hd3
      hx0 hx1 hy0 hy1 hz0 hz1 hh0 hh1 hd0 hd1
    simp only [checkB2Int, Bool.and_eq_true] at hchk
    have hdu2 : 0 < 2 * du := by omega
    have hduR : (0 : ℝ) < (du : ℝ) := by exact_mod_cast hdu
    have hsc : ∀ x : ℤ, ((2 * x : ℤ) : ℝ) / ((2 * du : ℤ) : ℝ) = (x : ℝ) / (du : ℝ) := fun x => by
      push_cast; field_simp [hduR.ne']
    by_cases hm : h ≤ ((h0 + h1 : ℤ) : ℝ) / ((2 * du : ℤ) : ℝ)
    · exact ihl _ _ _ _ _ _ _ _ _ _ _ _ hdp hdvd hdu2 hchk.1 hp hp3 hg hh0_0 hd2_0 hd3
        hx0 hx1 hy0 hy1 hz0 hz1 (by rw [hsc]; exact hh0) hm (by rw [hsc]; exact hd0) (by rw [hsc]; exact hd1)
    · push Not at hm
      exact ihr _ _ _ _ _ _ _ _ _ _ _ _ hdp hdvd hdu2 hchk.2 hp hp3 hg hh0_0 hd2_0 hd3
        hx0 hx1 hy0 hy1 hz0 hz1 hm.le (by rw [hsc]; exact hh1) (by rw [hsc]; exact hd0) (by rw [hsc]; exact hd1)
  | splitD2 l r ihl ihr =>
    intro x0 x1 y0 y1 z0 z1 dp h0 h1 d0 d1 du hdp hdvd hdu hchk h d2 d3 p M hp hp3 hg hh0_0 hd2_0 hd3
      hx0 hx1 hy0 hy1 hz0 hz1 hh0 hh1 hd0 hd1
    simp only [checkB2Int, Bool.and_eq_true] at hchk
    have hdu2 : 0 < 2 * du := by omega
    have hduR : (0 : ℝ) < (du : ℝ) := by exact_mod_cast hdu
    have hsc : ∀ x : ℤ, ((2 * x : ℤ) : ℝ) / ((2 * du : ℤ) : ℝ) = (x : ℝ) / (du : ℝ) := fun x => by
      push_cast; field_simp [hduR.ne']
    by_cases hm : d2 ≤ ((d0 + d1 : ℤ) : ℝ) / ((2 * du : ℤ) : ℝ)
    · exact ihl _ _ _ _ _ _ _ _ _ _ _ _ hdp hdvd hdu2 hchk.1 hp hp3 hg hh0_0 hd2_0 hd3
        hx0 hx1 hy0 hy1 hz0 hz1 (by rw [hsc]; exact hh0) (by rw [hsc]; exact hh1) (by rw [hsc]; exact hd0) hm
    · push Not at hm
      exact ihr _ _ _ _ _ _ _ _ _ _ _ _ hdp hdvd hdu2 hchk.2 hp hp3 hg hh0_0 hd2_0 hd3
        hx0 hx1 hy0 hy1 hz0 hz1 (by rw [hsc]; exact hh0) (by rw [hsc]; exact hh1) hm.le (by rw [hsc]; exact hd1)

/-- **Part 3 (Tail B2, `0 ≤ h ≤ 6/5`, `0 ≤ d2 ≤ 1`, `d3 ≥ 5/2`):**
`3 / 32 ≤ Phi4 (muOfGaps h d2 d3) p M` for EVERY `p ∈ InS1Adapt` and unit-gap `M`! -/
theorem tailB2_bound {h d2 d3 : ℝ} {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 6 / 5) (hd20 : 0 ≤ d2) (hd21 : d2 ≤ 1) (hd3 : 5 / 2 ≤ d3)
    (hp : InS1Adapt h d2 d3 p) (hg : UnitGap M) :
    (3 / 32 : ℝ) ≤ Phi4 (muOfGaps h d2 d3) p M := by
  have hc1_sat : c1Of d2 d3 = 11 / 25 := by unfold c1Of; exact min_eq_right (by linarith)
  have ha_sat : aOf h d2 d3 = 11 / 25 := by unfold aOf; exact min_eq_right (by linarith)
  by_cases hp3_big : 1 / 5 ≤ p 3
  · -- Analytic 4-var Cauchy-Schwarz: Phi4 ≥ (1617/3200) * (1/5) = 1617/16000 > 3/32!
    have hr4 := tailB2_row4_bound (mu := muOfGaps h d2 d3) hg
      (by simp only [muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
      (by simp only [muOfGaps, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; linarith)
      (by simp only [muOfGaps, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; linarith)
    have hsingle : p 3 * (∑ k : Fin 4, (M 3 k - muOfGaps h d2 d3 k) ^ 2) ≤
        ∑ i : Fin 4, p i * ∑ k : Fin 4, (M i k - muOfGaps h d2 d3 k) ^ 2 :=
      single_le_sum (f := fun i => p i * ∑ k : Fin 4, (M i k - muOfGaps h d2 d3 k) ^ 2)
        (fun i _ => mul_nonneg (hp.1.1 i) (sum_nonneg fun k _ => sq_nonneg _)) (mem_univ 3)
    have hhv0 : 0 ≤ max4 (halfVar p M 0) (halfVar p M 1) (halfVar p M 2) (halfVar p M 3) := by
      have : 0 ≤ halfVar p M 0 := by
        unfold halfVar Base.column
        exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (hp.1.1 i) (sq_nonneg _)) (by norm_num)
      exact this.trans (le_max4_fin (halfVar p M) 0)
    have hmul := mul_le_mul_of_nonneg_left hr4 (hp.1.1 3)
    unfold Phi4
    linarith
  · -- Kernel-verified 300-leaf perspective dual certificate on p 3 ≤ 1/5!
    push Not at hp3_big
    have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.1.2
    -- Dispatch directly across the 4 branches of InS1Adapt (p 3 = 11/25 is impossible since p 3 < 1/5!)
    rcases hp.2 with ⟨h0, h1, h2, _⟩ | h0 | h1 | h2 | h3
    · rw [hc1_sat] at h0; rw [ha_sat] at h1 h2
      exact checkB2Int_sound intTree 0 11 0 11 0 11 25 0 6 0 5 5 (by norm_num) (by decide) (by norm_num)
        ok_intTree hp.1 hp3_big.le hg hh0 hd20 hd3
        (by norm_num; exact hp.1.1 0) (by norm_num; exact h0)
        (by norm_num; exact hp.1.1 1) (by norm_num; exact h1)
        (by norm_num; exact hp.1.1 2) (by norm_num; exact h2)
        (by norm_num; exact hh0) (by norm_num; exact hh1)
        (by norm_num; exact hd20) (by norm_num; exact hd21)
    · -- Slice 0: p 0 = 11/25, split trapezoid by diagonal AD: 5 * p 1 ≤ 9 * (1 - 5 * p 3)? No, p 1 / (9/25) vs p 3 / (1/5)!
      rw [hc1_sat] at h0
      by_cases hdiag : 9 * p 3 ≤ 5 * p 1
      · -- Triangle (A, B, D): A=(11,0,14,0)/25, B=(11,14,0,0)/25, D=(11,9,0,5)/25
        exact checkB2Tri_sound tri_0_a (P4I.mk 11 0 14 0) (P4I.mk 11 14 0 0) (P4I.mk 11 9 0 5)
          25 0 6 0 5 5 (by norm_num) (by norm_num) ok_tri_0_a hp.1 (by linarith) hg hh0 hd20 hd3
          ⟨![(25 / 14 : ℝ) * p 2, (25 / 14 : ℝ) * (p 1 - (9 / 5 : ℝ) * p 3), 5 * p 3],
            fun r => by match r with
              | 0 => simp; linarith [hp.1.1 2]
              | 1 => simp; linarith
              | 2 => simp; linarith [hp.1.1 3],
            by simp [Fin.sum_univ_three]; linarith,
            fun j => by match j with
              | 0 | 1 | 2 | 3 =>
                simp only [Fin.sum_univ_three, p4ToReal, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
                norm_num; linarith⟩
          (by norm_num; exact hh0) (by norm_num; exact hh1)
          (by norm_num; exact hd20) (by norm_num; exact hd21)
      · -- Triangle (A, C, D): A=(11,0,14,0)/25, C=(11,0,9,5)/25, D=(11,9,0,5)/25
        push Not at hdiag
        exact checkB2Tri_sound tri_0_b (P4I.mk 11 0 14 0) (P4I.mk 11 0 9 5) (P4I.mk 11 9 0 5)
          25 0 6 0 5 5 (by norm_num) (by norm_num) ok_tri_0_b hp.1 (by linarith) hg hh0 hd20 hd3
          ⟨![1 - 5 * p 3, 5 * p 3 - (25 / 9 : ℝ) * p 1, (25 / 9 : ℝ) * p 1],
            fun r => by match r with
              | 0 => simp; linarith
              | 1 => simp; linarith
              | 2 => simp; linarith [hp.1.1 1],
            by simp [Fin.sum_univ_three],
            fun j => by match j with
              | 0 | 1 | 2 | 3 =>
                simp only [Fin.sum_univ_three, p4ToReal, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
                norm_num; linarith⟩
          (by norm_num; exact hh0) (by norm_num; exact hh1)
          (by norm_num; exact hd20) (by norm_num; exact hd21)
    · -- Slice 1: p 1 = 11/25
      rw [ha_sat] at h1
      by_cases hdiag : 9 * p 3 ≤ 5 * p 0
      · exact checkB2Tri_sound tri_1_a (P4I.mk 0 11 14 0) (P4I.mk 14 11 0 0) (P4I.mk 9 11 0 5)
          25 0 6 0 5 5 (by norm_num) (by norm_num) ok_tri_1_a hp.1 (by linarith) hg hh0 hd20 hd3
          ⟨![(25 / 14 : ℝ) * p 2, (25 / 14 : ℝ) * (p 0 - (9 / 5 : ℝ) * p 3), 5 * p 3],
            fun r => by match r with
              | 0 => simp; linarith [hp.1.1 2]
              | 1 => simp; linarith
              | 2 => simp; linarith [hp.1.1 3],
            by simp [Fin.sum_univ_three]; linarith,
            fun j => by match j with
              | 0 | 1 | 2 | 3 =>
                simp only [Fin.sum_univ_three, p4ToReal, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
                norm_num; linarith⟩
          (by norm_num; exact hh0) (by norm_num; exact hh1)
          (by norm_num; exact hd20) (by norm_num; exact hd21)
      · push Not at hdiag
        exact checkB2Tri_sound tri_1_b (P4I.mk 0 11 14 0) (P4I.mk 0 11 9 5) (P4I.mk 9 11 0 5)
          25 0 6 0 5 5 (by norm_num) (by norm_num) ok_tri_1_b hp.1 (by linarith) hg hh0 hd20 hd3
          ⟨![1 - 5 * p 3, 5 * p 3 - (25 / 9 : ℝ) * p 0, (25 / 9 : ℝ) * p 0],
            fun r => by match r with
              | 0 => simp; linarith
              | 1 => simp; linarith
              | 2 => simp; linarith [hp.1.1 0],
            by simp [Fin.sum_univ_three],
            fun j => by match j with
              | 0 | 1 | 2 | 3 =>
                simp only [Fin.sum_univ_three, p4ToReal, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
                norm_num; linarith⟩
          (by norm_num; exact hh0) (by norm_num; exact hh1)
          (by norm_num; exact hd20) (by norm_num; exact hd21)
    · -- Slice 2: p 2 = 11/25
      rw [ha_sat] at h2
      by_cases hdiag : 9 * p 3 ≤ 5 * p 0
      · exact checkB2Tri_sound tri_2_a (P4I.mk 0 14 11 0) (P4I.mk 14 0 11 0) (P4I.mk 9 0 11 5)
          25 0 6 0 5 5 (by norm_num) (by norm_num) ok_tri_2_a hp.1 (by linarith) hg hh0 hd20 hd3
          ⟨![(25 / 14 : ℝ) * p 1, (25 / 14 : ℝ) * (p 0 - (9 / 5 : ℝ) * p 3), 5 * p 3],
            fun r => by match r with
              | 0 => simp; linarith [hp.1.1 1]
              | 1 => simp; linarith
              | 2 => simp; linarith [hp.1.1 3],
            by simp [Fin.sum_univ_three]; linarith,
            fun j => by match j with
              | 0 | 1 | 2 | 3 =>
                simp only [Fin.sum_univ_three, p4ToReal, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
                norm_num; linarith⟩
          (by norm_num; exact hh0) (by norm_num; exact hh1)
          (by norm_num; exact hd20) (by norm_num; exact hd21)
      · push Not at hdiag
        exact checkB2Tri_sound tri_2_b (P4I.mk 0 14 11 0) (P4I.mk 0 9 11 5) (P4I.mk 9 0 11 5)
          25 0 6 0 5 5 (by norm_num) (by norm_num) ok_tri_2_b hp.1 (by linarith) hg hh0 hd20 hd3
          ⟨![1 - 5 * p 3, 5 * p 3 - (25 / 9 : ℝ) * p 0, (25 / 9 : ℝ) * p 0],
            fun r => by match r with
              | 0 => simp; linarith
              | 1 => simp; linarith
              | 2 => simp; linarith [hp.1.1 0],
            by simp [Fin.sum_univ_three],
            fun j => by match j with
              | 0 | 1 | 2 | 3 =>
                simp only [Fin.sum_univ_three, p4ToReal, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
                norm_num; linarith⟩
          (by norm_num; exact hh0) (by norm_num; exact hh1)
          (by norm_num; exact hd20) (by norm_num; exact hd21)
    · rw [ha_sat] at h3; linarith

end K4

end GaussianBAI
end
