module

public import GaussianBAI.Theorem2_K3AlgebraicConverse
public import GaussianBAI.Theorem3_K3LowerBound
public import GaussianBAI.Certs.K3Thm9All

/-!
# Theorem 9 (Barrier Theorem B): Fixed 3-Instance Floor & Exact Attainment

1. **Part 9A (`theorem9A_attainment`)**: For Theorem 2's fixed triple `M_Thm2` and
   asymmetric cutoff `c* = (2√13 - 7, 4 - √13, 4 - √13)`, every `w ∈ S_1(c*)` satisfies
   `∃ j, (13√13 - 46) / 8 ≤ halfVar w M_Thm2 j`, with exact attainment at `w*`,
   closing `E*_{3-inst}(M_Thm2) = (13√13 - 46) / 8`.
2. **Part 9B (`theorem9B_universal_3inst_floor`)**: For EVERY general 8-parameter
   unit-gap `3 × 3` matrix `M`, at least one of the cutoffs `5/12`, a permutation of
   `c_B1 = (37/100, 44/100, 19/100)`, or a permutation of `c_A = (19/50, 19/50, 6/25)`
   guarantees `∃ j, 5431 / 50000 ≤ halfVar q M j` across all `q ∈ S_1(c)`, proving
   `inf_{|H_0| = 3} E*(H_0) ≥ 5431 / 50000 > 543 / 5000 ≥ E*(3)`.
   All 7,408 leaves are verified in the pure Lean kernel (`Certs.K3Thm9All`, zero `native_decide`).
-/

@[expose] public section
noncomputable section

namespace GaussianBAI

namespace Theorem9

open Finset
open GaussianBAI.Base
open GaussianBAI.Certs.K3Thm9

/-- Asymmetric single-cutoff set `S_1(c)` for a vector `c : Fin 3 → ℝ`. -/
def InS1Vec (c p : Fin 3 → ℝ) : Prop :=
  Simplex p ∧ ((∀ i, p i ≤ c i) ∨ ∃ i, p i = c i)

/-! ### Part 9A: Exact Attainment `E*_{3-inst}(M_Thm2) = (13√13 - 46) / 8` -/

/-- Optimal asymmetric cutoff `c* = (2√13 - 7, 4 - √13, 4 - √13)` summing to `1`. -/
def cStar : Fin 3 → ℝ :=
  ![2 * Real.sqrt 13 - 7, 4 - Real.sqrt 13, 4 - Real.sqrt 13]

lemma cStar_simplex : (∀ i : Fin 3, 0 < cStar i ∧ cStar i < 1) ∧ ∑ i : Fin 3, cStar i = 1 := by
  have ⟨hlo, hhi⟩ := Theorem2.sqrt13_bounds
  refine ⟨fun i => ?_, ?_⟩
  · match i with
    | 0 => simp [cStar]; constructor <;> linarith
    | 1 => simp [cStar]; constructor <;> linarith
    | 2 => simp [cStar]; constructor <;> linarith
  · simp [cStar, Fin.sum_univ_three]; ring

/-- Closed-form column half-variances of `Theorem2.M` on any simplex weight `w ∈ Δ_3`. -/
lemma thm2_col_halfVars {w : Fin 3 → ℝ} (hw : ∑ i, w i = 1) :
    halfVar w Theorem2.M 0 = (1 + Theorem2.xStar) ^ 2 / 2 * w 0 * (1 - w 0) ∧
    halfVar w Theorem2.M 1 =
      (w 0 * w 1 * (1 - Theorem2.xStar) ^ 2 + w 1 * w 2 + w 0 * w 2 * Theorem2.xStar ^ 2) / 2 ∧
    halfVar w Theorem2.M 2 =
      (w 0 * w 2 * (1 - Theorem2.xStar) ^ 2 + w 1 * w 2 + w 0 * w 1 * Theorem2.xStar ^ 2) / 2 := by
  have hsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw
  have hw2 : w 2 = 1 - w 0 - w 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [halfVar, column, Theorem2.M, Theorem2.cShift, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hw2]; ring
  · simp only [halfVar, column, Theorem2.M, Theorem2.cShift, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hw2]; ring
  · simp only [halfVar, column, Theorem2.M, Theorem2.cShift, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hw2]; ring

/-- **Theorem 9, Part A:** On `S_1(c*)`, `Theorem2.M` always achieves half-variance at least
`BSharp = (13√13 - 46) / 8`, with exact attainment at `w*`. -/
theorem theorem9A_attainment :
    (∀ w : Fin 3 → ℝ, InS1Vec cStar w → ∃ j : Fin 3, Theorem2.BSharp ≤ halfVar w Theorem2.M j) ∧
    (∃ w : Fin 3 → ℝ, InS1Vec cStar w ∧ ∀ j : Fin 3, halfVar w Theorem2.M j ≤ Theorem2.BSharp) := by
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Theorem2.sqrt13_sq
  have h13 : Real.sqrt 13 ^ 3 = 13 * Real.sqrt 13 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hsq13]
  have h13_4 : Real.sqrt 13 ^ 4 = 169 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hsq13]; norm_num
  have ⟨hlo13, hhi13⟩ := Theorem2.sqrt13_bounds
  have hlo13' : 36055 / 10000 < Real.sqrt 13 := by nlinarith only [hsq13, Real.sqrt_nonneg 13]
  have hhi13' : Real.sqrt 13 < 361 / 100 := by nlinarith only [hsq13, Real.sqrt_nonneg 13]
  have hhi13'' : Real.sqrt 13 < 36056 / 10000 := by nlinarith only [hsq13, Real.sqrt_nonneg 13]
  have hx_def : Theorem2.xStar = (Real.sqrt 13 - 3) / 2 := rfl
  have hB_def : Theorem2.BSharp = (13 * Real.sqrt 13 - 46) / 8 := rfl
  have hcsum : cStar 0 + cStar 1 + cStar 2 = 1 := by
    simpa [Fin.sum_univ_three] using cStar_simplex.2
  constructor
  · intro w hw
    have hsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw.1.2
    have hslice : w 0 = cStar 0 ∨ w 1 = cStar 1 ∨ w 2 = cStar 2 := by
      rcases hw.2 with hall | ⟨i, hi⟩
      · left; linarith [hall 0, hall 1, hall 2]
      · match i with
        | 0 => exact Or.inl hi
        | 1 => exact Or.inr (Or.inl hi)
        | 2 => exact Or.inr (Or.inr hi)
    have ⟨hv0, hv1, hv2⟩ := thm2_col_halfVars hw.1.2
    rcases hslice with h0 | h1 | h2
    · -- Slice 0: w 0 = 2√13 - 7 ⇒ col 0 is constant > BSharp
      refine ⟨0, ?_⟩
      rw [hv0, h0]
      simp only [cStar, Matrix.cons_val_zero]
      rw [hx_def, hB_def]
      have hdiff :
          (1 + (Real.sqrt 13 - 3) / 2) ^ 2 / 2 * (2 * Real.sqrt 13 - 7) * (1 - (2 * Real.sqrt 13 - 7)) -
            (13 * Real.sqrt 13 - 46) / 8 =
          (623 * Real.sqrt 13 - 2246) / 8 := by
        ring_nf; simp only [h13_4, h13, hsq13]; ring
      linarith only [hdiff, hlo13']
    · -- Slice 1: w 1 = 4 - √13, w 0 = t ∈ [0, √13 - 3], split at t* = (√13 - 3)/4
      let t := w 0
      have ht0 : 0 ≤ t := hw.1.1 0
      have ht_hi : t ≤ Real.sqrt 13 - 3 := by
        have : w 1 = 4 - Real.sqrt 13 := by simpa [cStar] using h1
        dsimp only [t]; linarith [hw.1.1 2]
      by_cases hcmp : t ≤ (Real.sqrt 13 - 3) / 4
      · refine ⟨2, ?_⟩
        rw [hv2, h1, show w 2 = Real.sqrt 13 - 3 - t by
          have : w 1 = 4 - Real.sqrt 13 := by simpa [cStar] using h1
          dsimp only [t]; linarith]
        simp only [cStar, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hx_def, hB_def]
        -- Concave quadratic in t, zero at t = (√13 - 3)/4, positive at t = 0
        have hfac :
            (t * (Real.sqrt 13 - 3 - t) * (1 - (Real.sqrt 13 - 3) / 2) ^ 2 +
              (4 - Real.sqrt 13) * (Real.sqrt 13 - 3 - t) +
              t * (4 - Real.sqrt 13) * ((Real.sqrt 13 - 3) / 2) ^ 2) / 2 -
            (13 * Real.sqrt 13 - 46) / 8 =
            ((Real.sqrt 13 - 3) / 4 - t) *
              (((38 - 10 * Real.sqrt 13) * t + (33 - 9 * Real.sqrt 13)) / 8) := by
          ring_nf; simp only [hsq13]; ring
        have hf1 : 0 ≤ (Real.sqrt 13 - 3) / 4 - t := by linarith only [hcmp]
        have hf2 : 0 ≤ ((38 - 10 * Real.sqrt 13) * t + (33 - 9 * Real.sqrt 13)) / 8 := by
          nlinarith only [hhi13', ht0]
        linarith only [hfac, mul_nonneg hf1 hf2]
      · push Not at hcmp
        refine ⟨0, ?_⟩
        rw [hv0, hx_def, hB_def]
        have hval_tstar :
            (1 + (Real.sqrt 13 - 3) / 2) ^ 2 / 2 * ((Real.sqrt 13 - 3) / 4) *
              (1 - (Real.sqrt 13 - 3) / 4) = (13 * Real.sqrt 13 - 46) / 8 := by
          ring_nf; simp only [h13_4, h13, hsq13]; ring
        have hfac :
            (1 + (Real.sqrt 13 - 3) / 2) ^ 2 / 2 * t * (1 - t) - (13 * Real.sqrt 13 - 46) / 8 =
            (1 + (Real.sqrt 13 - 3) / 2) ^ 2 / 2 *
              (t - (Real.sqrt 13 - 3) / 4) * (1 - (Real.sqrt 13 - 3) / 4 - t) := by
          rw [← hval_tstar]; ring
        have h1 : 0 ≤ (1 + (Real.sqrt 13 - 3) / 2) ^ 2 / 2 := by positivity
        have h2 : 0 ≤ t - (Real.sqrt 13 - 3) / 4 := by linarith only [hcmp]
        have h3 : 0 ≤ 1 - (Real.sqrt 13 - 3) / 4 - t := by linarith only [ht_hi, hhi13']
        change (13 * Real.sqrt 13 - 46) / 8 ≤ (1 + (Real.sqrt 13 - 3) / 2) ^ 2 / 2 * t * (1 - t)
        linarith only [hfac, mul_nonneg (mul_nonneg h1 h2) h3]
    · -- Slice 2: w 2 = 4 - √13 (symmetric to Slice 1 via 1 ↔ 2)
      let t := w 0
      have ht0 : 0 ≤ t := hw.1.1 0
      have ht_hi : t ≤ Real.sqrt 13 - 3 := by
        have : w 2 = 4 - Real.sqrt 13 := by simpa [cStar] using h2
        dsimp only [t]; linarith [hw.1.1 1]
      by_cases hcmp : t ≤ (Real.sqrt 13 - 3) / 4
      · refine ⟨1, ?_⟩
        rw [hv1, h2, show w 1 = Real.sqrt 13 - 3 - t by
          have : w 2 = 4 - Real.sqrt 13 := by simpa [cStar] using h2
          dsimp only [t]; linarith]
        simp only [cStar, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [hx_def, hB_def]
        have hfac :
            (t * (Real.sqrt 13 - 3 - t) * (1 - (Real.sqrt 13 - 3) / 2) ^ 2 +
              (Real.sqrt 13 - 3 - t) * (4 - Real.sqrt 13) +
              t * (4 - Real.sqrt 13) * ((Real.sqrt 13 - 3) / 2) ^ 2) / 2 -
            (13 * Real.sqrt 13 - 46) / 8 =
            ((Real.sqrt 13 - 3) / 4 - t) *
              (((38 - 10 * Real.sqrt 13) * t + (33 - 9 * Real.sqrt 13)) / 8) := by
          ring_nf; simp only [hsq13]; ring
        have hf1 : 0 ≤ (Real.sqrt 13 - 3) / 4 - t := by linarith only [hcmp]
        have hf2 : 0 ≤ ((38 - 10 * Real.sqrt 13) * t + (33 - 9 * Real.sqrt 13)) / 8 := by
          nlinarith only [hhi13', ht0]
        linarith only [hfac, mul_nonneg hf1 hf2]
      · push Not at hcmp
        refine ⟨0, ?_⟩
        rw [hv0, hx_def, hB_def]
        have hval_tstar :
            (1 + (Real.sqrt 13 - 3) / 2) ^ 2 / 2 * ((Real.sqrt 13 - 3) / 4) *
              (1 - (Real.sqrt 13 - 3) / 4) = (13 * Real.sqrt 13 - 46) / 8 := by
          ring_nf; simp only [h13_4, h13, hsq13]; ring
        have hfac :
            (1 + (Real.sqrt 13 - 3) / 2) ^ 2 / 2 * t * (1 - t) - (13 * Real.sqrt 13 - 46) / 8 =
            (1 + (Real.sqrt 13 - 3) / 2) ^ 2 / 2 *
              (t - (Real.sqrt 13 - 3) / 4) * (1 - (Real.sqrt 13 - 3) / 4 - t) := by
          rw [← hval_tstar]; ring
        have h1 : 0 ≤ (1 + (Real.sqrt 13 - 3) / 2) ^ 2 / 2 := by positivity
        have h2 : 0 ≤ t - (Real.sqrt 13 - 3) / 4 := by linarith only [hcmp]
        have h3 : 0 ≤ 1 - (Real.sqrt 13 - 3) / 4 - t := by linarith only [ht_hi, hhi13']
        change (13 * Real.sqrt 13 - 46) / 8 ≤ (1 + (Real.sqrt 13 - 3) / 2) ^ 2 / 2 * t * (1 - t)
        linarith only [hfac, mul_nonneg (mul_nonneg h1 h2) h3]
  · -- Exact attainment witness w* = ((√13 - 3)/4, 4 - √13, 3(√13 - 3)/4)
    let wStar : Fin 3 → ℝ := ![(Real.sqrt 13 - 3) / 4, 4 - Real.sqrt 13, 3 * (Real.sqrt 13 - 3) / 4]
    have hw_s : Simplex wStar := by
      refine ⟨fun i => by match i with
        | 0 => simp [wStar]; linarith
        | 1 => simp [wStar]; linarith
        | 2 => simp [wStar]; linarith,
        by simp [wStar, Fin.sum_univ_three]; ring⟩
    refine ⟨wStar, ⟨hw_s, Or.inr ⟨1, by simp [wStar, cStar]⟩⟩, ?_⟩
    have ⟨hv0, hv1, hv2⟩ := thm2_col_halfVars hw_s.2
    intro j
    match j with
    | 0 =>
      rw [hv0, hx_def, hB_def]; simp [wStar]
      have hid : (1 + (Real.sqrt 13 - 3) / 2) ^ 2 / 2 * ((Real.sqrt 13 - 3) / 4) * (1 - (Real.sqrt 13 - 3) / 4) =
          (13 * Real.sqrt 13 - 46) / 8 := by ring_nf; simp only [h13_4, h13, hsq13]; ring
      linarith only [hid]
    | 1 =>
      rw [hv1, hx_def, hB_def]; simp [wStar]
      have hdiff : ((Real.sqrt 13 - 3) / 4 * (4 - Real.sqrt 13) * (1 - (Real.sqrt 13 - 3) / 2) ^ 2 +
          (4 - Real.sqrt 13) * (3 * (Real.sqrt 13 - 3) / 4) +
          (Real.sqrt 13 - 3) / 4 * (3 * (Real.sqrt 13 - 3) / 4) * ((Real.sqrt 13 - 3) / 2) ^ 2) / 2 -
          (13 * Real.sqrt 13 - 46) / 8 = (175 * Real.sqrt 13 - 631) / 16 := by
        ring_nf; simp only [h13_4, h13, hsq13]; ring
      linarith only [hdiff, hhi13'']
    | 2 =>
      rw [hv2, hx_def, hB_def]; simp [wStar]
      have hid : ((Real.sqrt 13 - 3) / 4 * (3 * (Real.sqrt 13 - 3) / 4) * (1 - (Real.sqrt 13 - 3) / 2) ^ 2 +
          (4 - Real.sqrt 13) * (3 * (Real.sqrt 13 - 3) / 4) +
          (Real.sqrt 13 - 3) / 4 * (4 - Real.sqrt 13) * ((Real.sqrt 13 - 3) / 2) ^ 2) / 2 =
          (13 * Real.sqrt 13 - 46) / 8 := by ring_nf; simp only [h13_4, h13, hsq13]; ring
      linarith only [hid]

/-! ### Part 9B: Joint Concavity Dual Soundness & Universal 3-Instance Floor `≥ 5431 / 50000` -/

/-- Concavity of column half-variance on a 2-point convex combination of simplex weights. -/
lemma halfVar_concave2 {p0 p1 : Fin 3 → ℝ} {M : Fin 3 → Fin 3 → ℝ} {t : ℝ}
    (hp0 : Simplex p0) (hp1 : Simplex p1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (j : Fin 3) :
    (1 - t) * halfVar p0 M j + t * halfVar p1 M j ≤
      halfVar (fun i => (1 - t) * p0 i + t * p1 i) M j := by
  let p := fun i => (1 - t) * p0 i + t * p1 i
  let m0 := ∑ k : Fin 3, p0 k * M k j
  let m1 := ∑ k : Fin 3, p1 k * M k j
  let m := (1 - t) * m0 + t * m1
  have hm : ∑ k : Fin 3, p k * M k j = m := by
    dsimp only [p, m, m0, m1]; simp only [Fin.sum_univ_three]; ring
  have hcol_id : ∀ {q : Fin 3 → ℝ}, ∑ k, q k = 1 →
      column q M j = (∑ i, q i * M i j ^ 2) - (∑ k, q k * M k j) ^ 2 := by
    intro q hq
    unfold column
    have h1 : ∀ i, q i * (M i j - ∑ k, q k * M k j) ^ 2 =
        q i * M i j ^ 2 - 2 * (∑ k, q k * M k j) * (q i * M i j) + q i * (∑ k, q k * M k j) ^ 2 := by
      intro i; ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hq]
    ring
  have hp_sum : ∑ k : Fin 3, p k = 1 := by
    simp only [p, sum_add_distrib, ← mul_sum, hp0.2, hp1.2]; ring
  unfold halfVar
  rw [hcol_id hp0.2, hcol_id hp1.2, hcol_id hp_sum, hm]
  have hlin : ∑ i : Fin 3, p i * M i j ^ 2 =
      (1 - t) * (∑ i : Fin 3, p0 i * M i j ^ 2) + t * (∑ i : Fin 3, p1 i * M i j ^ 2) := by
    dsimp only [p]; simp only [Fin.sum_univ_three]; ring
  rw [hlin]
  have hdiff : ((1 - t) * m0 ^ 2 + t * m1 ^ 2) - m ^ 2 = t * (1 - t) * (m0 - m1) ^ 2 := by
    dsimp only [m]; ring
  have hnonneg : 0 ≤ t * (1 - t) * (m0 - m1) ^ 2 :=
    mul_nonneg (mul_nonneg ht0 (by linarith)) (sq_nonneg _)
  linarith

/-- Concavity of column half-variance on a 3-point convex combination of simplex weights. -/
lemma halfVar_concave3 {p0 p1 p2 : Fin 3 → ℝ} {M : Fin 3 → Fin 3 → ℝ} {l0 l1 l2 : ℝ}
    (hp0 : Simplex p0) (hp1 : Simplex p1) (hp2 : Simplex p2)
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hlsum : l0 + l1 + l2 = 1) (j : Fin 3) :
    l0 * halfVar p0 M j + l1 * halfVar p1 M j + l2 * halfVar p2 M j ≤
      halfVar (fun i => l0 * p0 i + l1 * p1 i + l2 * p2 i) M j := by
  let p := fun i => l0 * p0 i + l1 * p1 i + l2 * p2 i
  let m0 := ∑ k : Fin 3, p0 k * M k j
  let m1 := ∑ k : Fin 3, p1 k * M k j
  let m2 := ∑ k : Fin 3, p2 k * M k j
  let m := l0 * m0 + l1 * m1 + l2 * m2
  have hm : ∑ k : Fin 3, p k * M k j = m := by
    dsimp only [p, m, m0, m1, m2]; simp only [Fin.sum_univ_three]; ring
  have hcol_id : ∀ {q : Fin 3 → ℝ}, ∑ k, q k = 1 →
      column q M j = (∑ i, q i * M i j ^ 2) - (∑ k, q k * M k j) ^ 2 := by
    intro q hq
    unfold column
    have h1 : ∀ i, q i * (M i j - ∑ k, q k * M k j) ^ 2 =
        q i * M i j ^ 2 - 2 * (∑ k, q k * M k j) * (q i * M i j) + q i * (∑ k, q k * M k j) ^ 2 := by
      intro i; ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hq]
    ring
  have hp_sum : ∑ k : Fin 3, p k = 1 := by
    simp only [p, sum_add_distrib, ← mul_sum, hp0.2, hp1.2, hp2.2]; linarith
  unfold halfVar
  rw [hcol_id hp0.2, hcol_id hp1.2, hcol_id hp2.2, hcol_id hp_sum, hm]
  have hlin : ∑ i : Fin 3, p i * M i j ^ 2 =
      l0 * (∑ i : Fin 3, p0 i * M i j ^ 2) + l1 * (∑ i : Fin 3, p1 i * M i j ^ 2) +
      l2 * (∑ i : Fin 3, p2 i * M i j ^ 2) := by
    dsimp only [p]; simp only [Fin.sum_univ_three]; ring
  rw [hlin]
  have hdiff : (l0 * m0 ^ 2 + l1 * m1 ^ 2 + l2 * m2 ^ 2) - m ^ 2 =
      l0 * l1 * (m0 - m1) ^ 2 + l1 * l2 * (m1 - m2) ^ 2 + l2 * l0 * (m2 - m0) ^ 2 := by
    dsimp only [m]
    have : l0 = 1 - l1 - l2 := by linarith
    rw [this]; ring
  have hnonneg : 0 ≤ l0 * l1 * (m0 - m1) ^ 2 + l1 * l2 * (m1 - m2) ^ 2 + l2 * l0 * (m2 - m0) ^ 2 := by
    positivity
  linarith

/-- Dual Lagrangian `L_M(p, q)` for given integer dual weights `(a, b, sgn, c)`. -/
def dualLagrangian (M : Fin 3 → Fin 3 → ℝ) (p q : Fin 3 → ℝ)
    (a0 a1 a2 b0 b1 b2 : Int) (sgn : Bool) (c0 c1 c2 c3 : Int) : ℝ :=
  let A : Fin 3 → ℝ := ![(a0 : ℝ) / 10000, (a1 : ℝ) / 10000, (a2 : ℝ) / 10000]
  let B : Fin 3 → ℝ := ![(b0 : ℝ) / 10000, (b1 : ℝ) / 10000, (b2 : ℝ) / 10000]
  let rc0 : ℝ := (c0 : ℝ) / 100000
  let rc1 : ℝ := (c1 : ℝ) / 100000
  let rc2 : ℝ := (c2 : ℝ) / 100000
  let rc3 : ℝ := (c3 : ℝ) / 100000
  let cyc : ℝ :=
    rc0 * ((1 - (M 0 0 - M 0 1)) + (1 - (M 1 1 - M 1 0))) +
    rc1 * ((1 - (M 0 0 - M 0 2)) + (1 - (M 2 2 - M 2 0))) +
    rc2 * ((1 - (M 1 1 - M 1 2)) + (1 - (M 2 2 - M 2 1))) +
    rc3 * (if sgn then
      (1 - (M 0 0 - M 0 1)) + (1 - (M 1 1 - M 1 2)) + (1 - (M 2 2 - M 2 0))
    else
      (1 - (M 0 0 - M 0 2)) + (1 - (M 2 2 - M 2 1)) + (1 - (M 1 1 - M 1 0)))
  (∑ j : Fin 3, (A j * halfVar p M j + B j * halfVar q M j)) + cyc

/-- For any unit-gap matrix `M` and valid dual parameters, `dualLagrangian M p q ≤ max_j ...`. -/
lemma dualLagrangian_le_max {M : Fin 3 → Fin 3 → ℝ} {p q : Fin 3 → ℝ} {T : ℝ}
    (hg : UnitGap M)
    {a0 a1 a2 b0 b1 b2 c0 c1 c2 c3 : Int} {sgn : Bool}
    (hdp : checkDualParams a0 a1 a2 b0 b1 b2 c0 c1 c2 c3 = true)
    (hpM : ∀ j : Fin 3, halfVar p M j ≤ T) (hqM : ∀ j : Fin 3, halfVar q M j ≤ T) :
    dualLagrangian M p q a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 ≤ T := by
  simp only [checkDualParams, Bool.and_eq_true, decide_eq_true_eq] at hdp
  obtain ⟨⟨⟨ha0, ha1, ha2, hb0, hb1, hb2⟩, habsum⟩, ⟨hc0, hc1, hc2, hc3⟩⟩ := hdp
  have ha0r : (0 : ℝ) ≤ (a0 : ℝ) / 10000 := div_nonneg (by exact_mod_cast ha0) (by norm_num)
  have ha1r : (0 : ℝ) ≤ (a1 : ℝ) / 10000 := div_nonneg (by exact_mod_cast ha1) (by norm_num)
  have ha2r : (0 : ℝ) ≤ (a2 : ℝ) / 10000 := div_nonneg (by exact_mod_cast ha2) (by norm_num)
  have hb0r : (0 : ℝ) ≤ (b0 : ℝ) / 10000 := div_nonneg (by exact_mod_cast hb0) (by norm_num)
  have hb1r : (0 : ℝ) ≤ (b1 : ℝ) / 10000 := div_nonneg (by exact_mod_cast hb1) (by norm_num)
  have hb2r : (0 : ℝ) ≤ (b2 : ℝ) / 10000 := div_nonneg (by exact_mod_cast hb2) (by norm_num)
  have hc0r : (0 : ℝ) ≤ (c0 : ℝ) / 100000 := div_nonneg (by exact_mod_cast hc0) (by norm_num)
  have hc1r : (0 : ℝ) ≤ (c1 : ℝ) / 100000 := div_nonneg (by exact_mod_cast hc1) (by norm_num)
  have hc2r : (0 : ℝ) ≤ (c2 : ℝ) / 100000 := div_nonneg (by exact_mod_cast hc2) (by norm_num)
  have hc3r : (0 : ℝ) ≤ (c3 : ℝ) / 100000 := div_nonneg (by exact_mod_cast hc3) (by norm_num)
  have hsum1 : (a0 : ℝ) / 10000 + (a1 : ℝ) / 10000 + (a2 : ℝ) / 10000 +
      (b0 : ℝ) / 10000 + (b1 : ℝ) / 10000 + (b2 : ℝ) / 10000 = 1 := by
    have h : (a0 : ℝ) + a1 + a2 + b0 + b1 + b2 = 10000 := by exact_mod_cast habsum
    linarith
  have hg_nonpos : ∀ i j : Fin 3, i ≠ j → 1 - (M i i - M i j) ≤ 0 := fun i j hij => by
    linarith [hg i j hij]
  unfold dualLagrangian
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hcyc_le :
      (c0 : ℝ) / 100000 * (1 - (M 0 0 - M 0 1) + (1 - (M 1 1 - M 1 0))) +
      (c1 : ℝ) / 100000 * (1 - (M 0 0 - M 0 2) + (1 - (M 2 2 - M 2 0))) +
      (c2 : ℝ) / 100000 * (1 - (M 1 1 - M 1 2) + (1 - (M 2 2 - M 2 1))) +
      (c3 : ℝ) / 100000 * (if sgn then
        1 - (M 0 0 - M 0 1) + (1 - (M 1 1 - M 1 2)) + (1 - (M 2 2 - M 2 0))
      else
        1 - (M 0 0 - M 0 2) + (1 - (M 2 2 - M 2 1)) + (1 - (M 1 1 - M 1 0))) ≤ 0 := by
    have h01 := hg_nonpos 0 1 (by decide)
    have h10 := hg_nonpos 1 0 (by decide)
    have h02 := hg_nonpos 0 2 (by decide)
    have h20 := hg_nonpos 2 0 (by decide)
    have h12 := hg_nonpos 1 2 (by decide)
    have h21 := hg_nonpos 2 1 (by decide)
    cases sgn <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
      nlinarith only [hc0r, hc1r, hc2r, hc3r, h01, h10, h02, h20, h12, h21]
  have hlin :
      ((a0 : ℝ) / 10000 * halfVar p M 0 + (b0 : ℝ) / 10000 * halfVar q M 0) +
      ((a1 : ℝ) / 10000 * halfVar p M 1 + (b1 : ℝ) / 10000 * halfVar q M 1) +
      ((a2 : ℝ) / 10000 * halfVar p M 2 + (b2 : ℝ) / 10000 * halfVar q M 2) ≤ T := by
    have t0 := mul_le_mul_of_nonneg_left (hpM 0) ha0r
    have t1 := mul_le_mul_of_nonneg_left (hpM 1) ha1r
    have t2 := mul_le_mul_of_nonneg_left (hpM 2) ha2r
    have s0 := mul_le_mul_of_nonneg_left (hqM 0) hb0r
    have s1 := mul_le_mul_of_nonneg_left (hqM 1) hb1r
    have s2 := mul_le_mul_of_nonneg_left (hqM 2) hb2r
    have hT : ((a0 : ℝ) / 10000 + (a1 : ℝ) / 10000 + (a2 : ℝ) / 10000 +
        (b0 : ℝ) / 10000 + (b1 : ℝ) / 10000 + (b2 : ℝ) / 10000) * T = T := by rw [hsum1, one_mul]
    linarith only [t0, t1, t2, s0, s1, s2, hT]
  linarith

/-- Exact 2×2 completing-the-square lower bound for a single column `j`:
for any `q00 > 0`, `det = q00 * q11 - q01^2 > 0`, and any `x0, x1, g0, g1 : ℝ`,
`-(q11 g0^2 - 2 q01 g0 g1 + q00 g1^2) / (2 * det) ≤ (q00 x0^2 + 2 q01 x0 x1 + q11 x1^2) / 2 - (g0 x0 + g1 x1)`. -/
lemma quad2x2_lower {q00 q01 q11 g0 g1 x0 x1 : ℝ}
    (hq00 : 0 < q00) (hdet : 0 < q00 * q11 - q01 ^ 2) :
    -((q11 * g0 ^ 2 - 2 * q01 * g0 * g1 + q00 * g1 ^ 2) / (2 * (q00 * q11 - q01 ^ 2))) ≤
      (q00 * x0 ^ 2 + 2 * q01 * x0 * x1 + q11 * x1 ^ 2) / 2 - (g0 * x0 + g1 * x1) := by
  let det := q00 * q11 - q01 ^ 2
  have hpos : 0 < 2 * q00 * det := by positivity
  have hid :
      2 * q00 * det *
        ((q00 * x0 ^ 2 + 2 * q01 * x0 * x1 + q11 * x1 ^ 2) / 2 - (g0 * x0 + g1 * x1) +
          (q11 * g0 ^ 2 - 2 * q01 * g0 * g1 + q00 * g1 ^ 2) / (2 * det)) =
      det * (q00 * x0 + q01 * x1 - g0) ^ 2 + (det * x1 + q01 * g0 - q00 * g1) ^ 2 := by
    have hne : det ≠ 0 := hdet.ne'
    field_simp [hne]
    dsimp only [det]
    ring
  have hnn : 0 ≤ det * (q00 * x0 + q01 * x1 - g0) ^ 2 + (det * x1 + q01 * g0 - q00 * g1) ^ 2 := by
    positivity
  have hmul : 0 ≤ 2 * q00 * det *
      ((q00 * x0 ^ 2 + 2 * q01 * x0 * x1 + q11 * x1 ^ 2) / 2 - (g0 * x0 + g1 * x1) +
        (q11 * g0 ^ 2 - 2 * q01 * g0 * g1 + q00 * g1 ^ 2) / (2 * det)) := by linarith
  have hge := nonneg_of_mul_nonneg_right hmul hpos
  linarith

/-- **Core Vertex Soundness Lemma (`checkVertInt9_sound`):**
Whenever `checkVertInt9` passes on an integer vertex pair `(p, q)`, for EVERY `M : Fin 3 → Fin 3 → ℝ`
we have `5431 / 50000 ≤ dualLagrangian M p q a b sgn c`! -/
lemma checkVertInt9_sound {pn0 pn1 dp qn0 qn1 dq a0 a1 a2 b0 b1 b2 c0 c1 c2 c3 : Int} {sgn : Bool}
    (hdp : 0 < dp) (hdq : 0 < dq)
    (hchk : checkVertInt9 pn0 pn1 dp qn0 qn1 dq a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 = true)
    (M : Fin 3 → Fin 3 → ℝ) :
    let p : Fin 3 → ℝ := ![(pn0 : ℝ) / (dp : ℝ), (pn1 : ℝ) / (dp : ℝ), 1 - (pn0 : ℝ) / (dp : ℝ) - (pn1 : ℝ) / (dp : ℝ)]
    let q : Fin 3 → ℝ := ![(qn0 : ℝ) / (dq : ℝ), (qn1 : ℝ) / (dq : ℝ), 1 - (qn0 : ℝ) / (dq : ℝ) - (qn1 : ℝ) / (dq : ℝ)]
    (5431 : ℝ) / 50000 ≤ dualLagrangian M p q a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 := by
  dsimp only
  let p : Fin 3 → ℝ := ![(pn0 : ℝ) / (dp : ℝ), (pn1 : ℝ) / (dp : ℝ), 1 - (pn0 : ℝ) / (dp : ℝ) - (pn1 : ℝ) / (dp : ℝ)]
  let q : Fin 3 → ℝ := ![(qn0 : ℝ) / (dq : ℝ), (qn1 : ℝ) / (dq : ℝ), 1 - (qn0 : ℝ) / (dq : ℝ) - (qn1 : ℝ) / (dq : ℝ)]
  have hdpr : (0 : ℝ) < (dp : ℝ) := by exact_mod_cast hdp
  have hdqr : (0 : ℝ) < (dq : ℝ) := by exact_mod_cast hdq
  -- Unpack checkVertInt9
  unfold checkVertInt9 at hchk
  dsimp only at hchk
  split at hchk
  · cases hchk
  rename_i hbad
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad hchk
  obtain ⟨⟨⟨⟨⟨hq00_0_pos, hd0_pos⟩, hq00_1_pos⟩, hd1_pos⟩, hq00_2_pos⟩, hd2_pos⟩ := hbad
  -- Real versions of the 2x2 matrices and gradients
  let S : ℝ := 10000 * (dp : ℝ) ^ 2 * (dq : ℝ) ^ 2
  have hS_pos : 0 < S := by positivity
  -- Helper: halfVar p M j in shifted coordinates x0 = M 0 j - M 2 j, x1 = M 1 j - M 2 j
  have hhv_quad : ∀ (r0 r1 : ℝ) (j : Fin 3),
      halfVar ![r0, r1, 1 - r0 - r1] M j =
        (r0 * (1 - r0) * (M 0 j - M 2 j) ^ 2 +
          2 * (-r0 * r1) * (M 0 j - M 2 j) * (M 1 j - M 2 j) +
          r1 * (1 - r1) * (M 1 j - M 2 j) ^ 2) / 2 := by
    intro r0 r1 j
    simp only [halfVar, column, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  -- Cycle identity: dualLagrangian splits into wsum + 3 independent column 2×2 quadratics
  let g00 : ℝ := ((c0 + c1 + c3 : Int) : ℝ) / 100000
  let g01 : ℝ := ((-c0 - (if sgn then 0 else c3) : Int) : ℝ) / 100000
  let g10 : ℝ := ((-c0 - (if sgn then c3 else 0) : Int) : ℝ) / 100000
  let g11 : ℝ := ((c0 + c2 + c3 : Int) : ℝ) / 100000
  let g20 : ℝ := ((-c1 - (if sgn then 0 else c3) : Int) : ℝ) / 100000
  let g21 : ℝ := ((-c2 - (if sgn then c3 else 0) : Int) : ℝ) / 100000
  let wsum : ℝ := ((2 * c0 + 2 * c1 + 2 * c2 + 3 * c3 : Int) : ℝ) / 100000
  have hlag_split :
      dualLagrangian M p q a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 =
      wsum +
        (((a0 : ℝ) / 10000 * halfVar p M 0 + (b0 : ℝ) / 10000 * halfVar q M 0) -
          (g00 * (M 0 0 - M 2 0) + g01 * (M 1 0 - M 2 0))) +
        (((a1 : ℝ) / 10000 * halfVar p M 1 + (b1 : ℝ) / 10000 * halfVar q M 1) -
          (g10 * (M 0 1 - M 2 1) + g11 * (M 1 1 - M 2 1))) +
        (((a2 : ℝ) / 10000 * halfVar p M 2 + (b2 : ℝ) / 10000 * halfVar q M 2) -
          (g20 * (M 0 2 - M 2 2) + g21 * (M 1 2 - M 2 2))) := by
    unfold dualLagrangian
    dsimp only [g00, g01, g10, g11, g20, g21, wsum]
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      push_cast; ring
    · simp only [↓reduceIte, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      push_cast; ring
  -- Apply quad2x2_lower to each of the 3 columns j = 0, 1, 2
  have hcol_bound : ∀ (Aj Bj : Int) (gi0 gi1 : Int) (j : Fin 3),
      let Q00 : Int := Aj * (pn0 * (dp - pn0)) * (dq * dq) + Bj * (qn0 * (dq - qn0)) * (dp * dp)
      let Q01 : Int := Aj * (-pn0 * pn1) * (dq * dq) + Bj * (-qn0 * qn1) * (dp * dp)
      let Q11 : Int := Aj * (pn1 * (dp - pn1)) * (dq * dq) + Bj * (qn1 * (dq - qn1)) * (dp * dp)
      let Det : Int := Q00 * Q11 - Q01 * Q01
      let Num : Int := Q11 * gi0 * gi0 - 2 * Q01 * gi0 * gi1 + Q00 * gi1 * gi1
      0 < Q00 → 0 < Det →
      -(S * (Num : ℝ) / (2 * 100000 ^ 2 * (Det : ℝ))) ≤
        ((Aj : ℝ) / 10000 * halfVar p M j + (Bj : ℝ) / 10000 * halfVar q M j) -
        (((gi0 : ℝ) / 100000) * (M 0 j - M 2 j) + ((gi1 : ℝ) / 100000) * (M 1 j - M 2 j)) := by
    intro Aj Bj gi0 gi1 j Q00 Q01 Q11 Det Num hQ00_i hDet_i
    have hQ00_r : (0 : ℝ) < (Q00 : ℝ) := by exact_mod_cast hQ00_i
    have hDet_r : (0 : ℝ) < (Det : ℝ) := by exact_mod_cast hDet_i
    let q00 : ℝ := (Q00 : ℝ) / S
    let q01 : ℝ := (Q01 : ℝ) / S
    let q11 : ℝ := (Q11 : ℝ) / S
    have hq00_p : 0 < q00 := div_pos hQ00_r hS_pos
    have hdet_eq : q00 * q11 - q01 ^ 2 = (Det : ℝ) / S ^ 2 := by
      dsimp only [q00, q01, q11, Det]; push_cast; field_simp [hS_pos.ne']
    have hdet_p : 0 < q00 * q11 - q01 ^ 2 := by rw [hdet_eq]; positivity
    have hquad_eq :
        (Aj : ℝ) / 10000 * halfVar p M j + (Bj : ℝ) / 10000 * halfVar q M j =
        (q00 * (M 0 j - M 2 j) ^ 2 + 2 * q01 * (M 0 j - M 2 j) * (M 1 j - M 2 j) +
          q11 * (M 1 j - M 2 j) ^ 2) / 2 := by
      dsimp only [p, q]
      rw [hhv_quad ((pn0 : ℝ) / (dp : ℝ)) ((pn1 : ℝ) / (dp : ℝ)) j,
          hhv_quad ((qn0 : ℝ) / (dq : ℝ)) ((qn1 : ℝ) / (dq : ℝ)) j]
      dsimp only [q00, q01, q11, Q00, Q01, Q11, S]
      push_cast
      field_simp [hdpr.ne', hdqr.ne']
      ring
    have hnum_eq :
        (q11 * ((gi0 : ℝ) / 100000) ^ 2 - 2 * q01 * ((gi0 : ℝ) / 100000) * ((gi1 : ℝ) / 100000) +
          q00 * ((gi1 : ℝ) / 100000) ^ 2) / (2 * (q00 * q11 - q01 ^ 2)) =
        S * (Num : ℝ) / (2 * 100000 ^ 2 * (Det : ℝ)) := by
      rw [hdet_eq]
      dsimp only [q00, q01, q11, Num]
      push_cast
      field_simp [hS_pos.ne', hDet_r.ne']
    rw [hquad_eq, ← hnum_eq]
    exact quad2x2_lower hq00_p hdet_p
  have hb0 := hcol_bound a0 b0 (c0 + c1 + c3) (-c0 - if sgn then 0 else c3) 0 hq00_0_pos hd0_pos
  have hb1 := hcol_bound a1 b1 (-c0 - if sgn then c3 else 0) (c0 + c2 + c3) 1 hq00_1_pos hd1_pos
  have hb2 := hcol_bound a2 b2 (-c1 - if sgn then 0 else c3) (-c2 - if sgn then c3 else 0) 2 hq00_2_pos hd2_pos
  -- Combine the 3 column bounds with the verified integer inequality hchk!
  rw [hlag_split]
  dsimp only [g00, g01, g10, g11, g20, g21, wsum] at hb0 hb1 hb2 ⊢
  set D0 : ℝ := (((a0 * (pn0 * (dp - pn0)) * (dq * dq) + b0 * (qn0 * (dq - qn0)) * (dp * dp)) *
      (a0 * (pn1 * (dp - pn1)) * (dq * dq) + b0 * (qn1 * (dq - qn1)) * (dp * dp)) -
      (a0 * (-pn0 * pn1) * (dq * dq) + b0 * (-qn0 * qn1) * (dp * dp)) *
      (a0 * (-pn0 * pn1) * (dq * dq) + b0 * (-qn0 * qn1) * (dp * dp)) : Int) : ℝ)
  set D1 : ℝ := (((a1 * (pn0 * (dp - pn0)) * (dq * dq) + b1 * (qn0 * (dq - qn0)) * (dp * dp)) *
      (a1 * (pn1 * (dp - pn1)) * (dq * dq) + b1 * (qn1 * (dq - qn1)) * (dp * dp)) -
      (a1 * (-pn0 * pn1) * (dq * dq) + b1 * (-qn0 * qn1) * (dp * dp)) *
      (a1 * (-pn0 * pn1) * (dq * dq) + b1 * (-qn0 * qn1) * (dp * dp)) : Int) : ℝ)
  set D2 : ℝ := (((a2 * (pn0 * (dp - pn0)) * (dq * dq) + b2 * (qn0 * (dq - qn0)) * (dp * dp)) *
      (a2 * (pn1 * (dp - pn1)) * (dq * dq) + b2 * (qn1 * (dq - qn1)) * (dp * dp)) -
      (a2 * (-pn0 * pn1) * (dq * dq) + b2 * (-qn0 * qn1) * (dp * dp)) *
      (a2 * (-pn0 * pn1) * (dq * dq) + b2 * (-qn0 * qn1) * (dp * dp)) : Int) : ℝ)
  have hD0p : 0 < D0 := by dsimp only [D0]; exact_mod_cast hd0_pos
  have hD1p : 0 < D1 := by dsimp only [D1]; exact_mod_cast hd1_pos
  have hD2p : 0 < D2 := by dsimp only [D2]; exact_mod_cast hd2_pos
  have hchk_r :
      S * ((((a0 * (pn1 * (dp - pn1)) * (dq * dq) + b0 * (qn1 * (dq - qn1)) * (dp * dp)) * (c0 + c1 + c3) * (c0 + c1 + c3) -
        2 * (a0 * (-pn0 * pn1) * (dq * dq) + b0 * (-qn0 * qn1) * (dp * dp)) * (c0 + c1 + c3) * (-c0 - if sgn then 0 else c3) +
        (a0 * (pn0 * (dp - pn0)) * (dq * dq) + b0 * (qn0 * (dq - qn0)) * (dp * dp)) * (-c0 - if sgn then 0 else c3) * (-c0 - if sgn then 0 else c3) : Int) : ℝ) * D1 * D2 +
       (((a1 * (pn1 * (dp - pn1)) * (dq * dq) + b1 * (qn1 * (dq - qn1)) * (dp * dp)) * (-c0 - if sgn then c3 else 0) * (-c0 - if sgn then c3 else 0) -
        2 * (a1 * (-pn0 * pn1) * (dq * dq) + b1 * (-qn0 * qn1) * (dp * dp)) * (-c0 - if sgn then c3 else 0) * (c0 + c2 + c3) +
        (a1 * (pn0 * (dp - pn0)) * (dq * dq) + b1 * (qn0 * (dq - qn0)) * (dp * dp)) * (c0 + c2 + c3) * (c0 + c2 + c3) : Int) : ℝ) * D0 * D2 +
       (((a2 * (pn1 * (dp - pn1)) * (dq * dq) + b2 * (qn1 * (dq - qn1)) * (dp * dp)) * (-c1 - if sgn then 0 else c3) * (-c1 - if sgn then 0 else c3) -
        2 * (a2 * (-pn0 * pn1) * (dq * dq) + b2 * (-qn0 * qn1) * (dp * dp)) * (-c1 - if sgn then 0 else c3) * (-c2 - if sgn then c3 else 0) +
        (a2 * (pn0 * (dp - pn0)) * (dq * dq) + b2 * (qn0 * (dq - qn0)) * (dp * dp)) * (-c2 - if sgn then c3 else 0) * (-c2 - if sgn then c3 else 0) : Int) : ℝ) * D0 * D1) ≤
      200000 * (((2 * c0 + 2 * c1 + 2 * c2 + 3 * c3 : Int) : ℝ) - 10862) * D0 * D1 * D2 := by
    have hr :
        ((10000 * (dp * dp) * (dq * dq) *
          (((a0 * (pn1 * (dp - pn1)) * (dq * dq) + b0 * (qn1 * (dq - qn1)) * (dp * dp)) * (c0 + c1 + c3) * (c0 + c1 + c3) -
            2 * (a0 * (-pn0 * pn1) * (dq * dq) + b0 * (-qn0 * qn1) * (dp * dp)) * (c0 + c1 + c3) * (-c0 - if sgn then 0 else c3) +
            (a0 * (pn0 * (dp - pn0)) * (dq * dq) + b0 * (qn0 * (dq - qn0)) * (dp * dp)) * (-c0 - if sgn then 0 else c3) * (-c0 - if sgn then 0 else c3)) *
           ((a1 * (pn0 * (dp - pn0)) * (dq * dq) + b1 * (qn0 * (dq - qn0)) * (dp * dp)) * (a1 * (pn1 * (dp - pn1)) * (dq * dq) + b1 * (qn1 * (dq - qn1)) * (dp * dp)) -
            (a1 * (-pn0 * pn1) * (dq * dq) + b1 * (-qn0 * qn1) * (dp * dp)) * (a1 * (-pn0 * pn1) * (dq * dq) + b1 * (-qn0 * qn1) * (dp * dp))) *
           ((a2 * (pn0 * (dp - pn0)) * (dq * dq) + b2 * (qn0 * (dq - qn0)) * (dp * dp)) * (a2 * (pn1 * (dp - pn1)) * (dq * dq) + b2 * (qn1 * (dq - qn1)) * (dp * dp)) -
            (a2 * (-pn0 * pn1) * (dq * dq) + b2 * (-qn0 * qn1) * (dp * dp)) * (a2 * (-pn0 * pn1) * (dq * dq) + b2 * (-qn0 * qn1) * (dp * dp))) +
           ((a1 * (pn1 * (dp - pn1)) * (dq * dq) + b1 * (qn1 * (dq - qn1)) * (dp * dp)) * (-c0 - if sgn then c3 else 0) * (-c0 - if sgn then c3 else 0) -
            2 * (a1 * (-pn0 * pn1) * (dq * dq) + b1 * (-qn0 * qn1) * (dp * dp)) * (-c0 - if sgn then c3 else 0) * (c0 + c2 + c3) +
            (a1 * (pn0 * (dp - pn0)) * (dq * dq) + b1 * (qn0 * (dq - qn0)) * (dp * dp)) * (c0 + c2 + c3) * (c0 + c2 + c3)) *
           ((a0 * (pn0 * (dp - pn0)) * (dq * dq) + b0 * (qn0 * (dq - qn0)) * (dp * dp)) * (a0 * (pn1 * (dp - pn1)) * (dq * dq) + b0 * (qn1 * (dq - qn1)) * (dp * dp)) -
            (a0 * (-pn0 * pn1) * (dq * dq) + b0 * (-qn0 * qn1) * (dp * dp)) * (a0 * (-pn0 * pn1) * (dq * dq) + b0 * (-qn0 * qn1) * (dp * dp))) *
           ((a2 * (pn0 * (dp - pn0)) * (dq * dq) + b2 * (qn0 * (dq - qn0)) * (dp * dp)) * (a2 * (pn1 * (dp - pn1)) * (dq * dq) + b2 * (qn1 * (dq - qn1)) * (dp * dp)) -
            (a2 * (-pn0 * pn1) * (dq * dq) + b2 * (-qn0 * qn1) * (dp * dp)) * (a2 * (-pn0 * pn1) * (dq * dq) + b2 * (-qn0 * qn1) * (dp * dp))) +
           ((a2 * (pn1 * (dp - pn1)) * (dq * dq) + b2 * (qn1 * (dq - qn1)) * (dp * dp)) * (-c1 - if sgn then 0 else c3) * (-c1 - if sgn then 0 else c3) -
            2 * (a2 * (-pn0 * pn1) * (dq * dq) + b2 * (-qn0 * qn1) * (dp * dp)) * (-c1 - if sgn then 0 else c3) * (-c2 - if sgn then c3 else 0) +
            (a2 * (pn0 * (dp - pn0)) * (dq * dq) + b2 * (qn0 * (dq - qn0)) * (dp * dp)) * (-c2 - if sgn then c3 else 0) * (-c2 - if sgn then c3 else 0)) *
           ((a0 * (pn0 * (dp - pn0)) * (dq * dq) + b0 * (qn0 * (dq - qn0)) * (dp * dp)) * (a0 * (pn1 * (dp - pn1)) * (dq * dq) + b0 * (qn1 * (dq - qn1)) * (dp * dp)) -
            (a0 * (-pn0 * pn1) * (dq * dq) + b0 * (-qn0 * qn1) * (dp * dp)) * (a0 * (-pn0 * pn1) * (dq * dq) + b0 * (-qn0 * qn1) * (dp * dp))) *
           ((a1 * (pn0 * (dp - pn0)) * (dq * dq) + b1 * (qn0 * (dq - qn0)) * (dp * dp)) * (a1 * (pn1 * (dp - pn1)) * (dq * dq) + b1 * (qn1 * (dq - qn1)) * (dp * dp)) -
            (a1 * (-pn0 * pn1) * (dq * dq) + b1 * (-qn0 * qn1) * (dp * dp)) * (a1 * (-pn0 * pn1) * (dq * dq) + b1 * (-qn0 * qn1) * (dp * dp)))) : Int) : ℝ) ≤
        ((200000 * ((2 * c0 + 2 * c1 + 2 * c2 + 3 * c3) - 10862) *
          ((a0 * (pn0 * (dp - pn0)) * (dq * dq) + b0 * (qn0 * (dq - qn0)) * (dp * dp)) * (a0 * (pn1 * (dp - pn1)) * (dq * dq) + b0 * (qn1 * (dq - qn1)) * (dp * dp)) -
           (a0 * (-pn0 * pn1) * (dq * dq) + b0 * (-qn0 * qn1) * (dp * dp)) * (a0 * (-pn0 * pn1) * (dq * dq) + b0 * (-qn0 * qn1) * (dp * dp))) *
          ((a1 * (pn0 * (dp - pn0)) * (dq * dq) + b1 * (qn0 * (dq - qn0)) * (dp * dp)) * (a1 * (pn1 * (dp - pn1)) * (dq * dq) + b1 * (qn1 * (dq - qn1)) * (dp * dp)) -
           (a1 * (-pn0 * pn1) * (dq * dq) + b1 * (-qn0 * qn1) * (dp * dp)) * (a1 * (-pn0 * pn1) * (dq * dq) + b1 * (-qn0 * qn1) * (dp * dp))) *
          ((a2 * (pn0 * (dp - pn0)) * (dq * dq) + b2 * (qn0 * (dq - qn0)) * (dp * dp)) * (a2 * (pn1 * (dp - pn1)) * (dq * dq) + b2 * (qn1 * (dq - qn1)) * (dp * dp)) -
           (a2 * (-pn0 * pn1) * (dq * dq) + b2 * (-qn0 * qn1) * (dp * dp)) * (a2 * (-pn0 * pn1) * (dq * dq) + b2 * (-qn0 * qn1) * (dp * dp))) : Int) : ℝ) := by
      exact_mod_cast hchk
    simpa only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat, sq, S, D0, D1, D2] using hr
  have hden_pos : 0 < 2 * (100000 : ℝ) ^ 2 * D0 * D1 * D2 := by positivity
  have hdiv := div_le_div_of_nonneg_right hchk_r hden_pos.le
  have hpsi :
      (5431 : ℝ) / 50000 ≤
      ((2 * c0 + 2 * c1 + 2 * c2 + 3 * c3 : Int) : ℝ) / 100000 -
      S * (((a0 * (pn1 * (dp - pn1)) * (dq * dq) + b0 * (qn1 * (dq - qn1)) * (dp * dp)) * (c0 + c1 + c3) * (c0 + c1 + c3) -
        2 * (a0 * (-pn0 * pn1) * (dq * dq) + b0 * (-qn0 * qn1) * (dp * dp)) * (c0 + c1 + c3) * (-c0 - if sgn then 0 else c3) +
        (a0 * (pn0 * (dp - pn0)) * (dq * dq) + b0 * (qn0 * (dq - qn0)) * (dp * dp)) * (-c0 - if sgn then 0 else c3) * (-c0 - if sgn then 0 else c3) : Int) : ℝ) / (2 * 100000 ^ 2 * D0) -
      S * (((a1 * (pn1 * (dp - pn1)) * (dq * dq) + b1 * (qn1 * (dq - qn1)) * (dp * dp)) * (-c0 - if sgn then c3 else 0) * (-c0 - if sgn then c3 else 0) -
        2 * (a1 * (-pn0 * pn1) * (dq * dq) + b1 * (-qn0 * qn1) * (dp * dp)) * (-c0 - if sgn then c3 else 0) * (c0 + c2 + c3) +
        (a1 * (pn0 * (dp - pn0)) * (dq * dq) + b1 * (qn0 * (dq - qn0)) * (dp * dp)) * (c0 + c2 + c3) * (c0 + c2 + c3) : Int) : ℝ) / (2 * 100000 ^ 2 * D1) -
      S * (((a2 * (pn1 * (dp - pn1)) * (dq * dq) + b2 * (qn1 * (dq - qn1)) * (dp * dp)) * (-c1 - if sgn then 0 else c3) * (-c1 - if sgn then 0 else c3) -
        2 * (a2 * (-pn0 * pn1) * (dq * dq) + b2 * (-qn0 * qn1) * (dp * dp)) * (-c1 - if sgn then 0 else c3) * (-c2 - if sgn then c3 else 0) +
        (a2 * (pn0 * (dp - pn0)) * (dq * dq) + b2 * (qn0 * (dq - qn0)) * (dp * dp)) * (-c2 - if sgn then c3 else 0) * (-c2 - if sgn then c3 else 0) : Int) : ℝ) / (2 * 100000 ^ 2 * D2) := by
    have hsimp :
        (200000 * (((2 * c0 + 2 * c1 + 2 * c2 + 3 * c3 : Int) : ℝ) - 10862) * D0 * D1 * D2) /
          (2 * 100000 ^ 2 * D0 * D1 * D2) =
        ((2 * c0 + 2 * c1 + 2 * c2 + 3 * c3 : Int) : ℝ) / 100000 - 5431 / 50000 := by
      field_simp [hD0p.ne', hD1p.ne', hD2p.ne']; ring
    have hsimp2 :
        S * ((((a0 * (pn1 * (dp - pn1)) * (dq * dq) + b0 * (qn1 * (dq - qn1)) * (dp * dp)) * (c0 + c1 + c3) * (c0 + c1 + c3) -
          2 * (a0 * (-pn0 * pn1) * (dq * dq) + b0 * (-qn0 * qn1) * (dp * dp)) * (c0 + c1 + c3) * (-c0 - if sgn then 0 else c3) +
          (a0 * (pn0 * (dp - pn0)) * (dq * dq) + b0 * (qn0 * (dq - qn0)) * (dp * dp)) * (-c0 - if sgn then 0 else c3) * (-c0 - if sgn then 0 else c3) : Int) : ℝ) * D1 * D2 +
         (((a1 * (pn1 * (dp - pn1)) * (dq * dq) + b1 * (qn1 * (dq - qn1)) * (dp * dp)) * (-c0 - if sgn then c3 else 0) * (-c0 - if sgn then c3 else 0) -
          2 * (a1 * (-pn0 * pn1) * (dq * dq) + b1 * (-qn0 * qn1) * (dp * dp)) * (-c0 - if sgn then c3 else 0) * (c0 + c2 + c3) +
          (a1 * (pn0 * (dp - pn0)) * (dq * dq) + b1 * (qn0 * (dq - qn0)) * (dp * dp)) * (c0 + c2 + c3) * (c0 + c2 + c3) : Int) : ℝ) * D0 * D2 +
         (((a2 * (pn1 * (dp - pn1)) * (dq * dq) + b2 * (qn1 * (dq - qn1)) * (dp * dp)) * (-c1 - if sgn then 0 else c3) * (-c1 - if sgn then 0 else c3) -
          2 * (a2 * (-pn0 * pn1) * (dq * dq) + b2 * (-qn0 * qn1) * (dp * dp)) * (-c1 - if sgn then 0 else c3) * (-c2 - if sgn then c3 else 0) +
          (a2 * (pn0 * (dp - pn0)) * (dq * dq) + b2 * (qn0 * (dq - qn0)) * (dp * dp)) * (-c2 - if sgn then c3 else 0) * (-c2 - if sgn then c3 else 0) : Int) : ℝ) * D0 * D1) /
          (2 * 100000 ^ 2 * D0 * D1 * D2) =
        S * (((a0 * (pn1 * (dp - pn1)) * (dq * dq) + b0 * (qn1 * (dq - qn1)) * (dp * dp)) * (c0 + c1 + c3) * (c0 + c1 + c3) -
          2 * (a0 * (-pn0 * pn1) * (dq * dq) + b0 * (-qn0 * qn1) * (dp * dp)) * (c0 + c1 + c3) * (-c0 - if sgn then 0 else c3) +
          (a0 * (pn0 * (dp - pn0)) * (dq * dq) + b0 * (qn0 * (dq - qn0)) * (dp * dp)) * (-c0 - if sgn then 0 else c3) * (-c0 - if sgn then 0 else c3) : Int) : ℝ) / (2 * 100000 ^ 2 * D0) +
        S * (((a1 * (pn1 * (dp - pn1)) * (dq * dq) + b1 * (qn1 * (dq - qn1)) * (dp * dp)) * (-c0 - if sgn then c3 else 0) * (-c0 - if sgn then c3 else 0) -
          2 * (a1 * (-pn0 * pn1) * (dq * dq) + b1 * (-qn0 * qn1) * (dp * dp)) * (-c0 - if sgn then c3 else 0) * (c0 + c2 + c3) +
          (a1 * (pn0 * (dp - pn0)) * (dq * dq) + b1 * (qn0 * (dq - qn0)) * (dp * dp)) * (c0 + c2 + c3) * (c0 + c2 + c3) : Int) : ℝ) / (2 * 100000 ^ 2 * D1) +
        S * (((a2 * (pn1 * (dp - pn1)) * (dq * dq) + b2 * (qn1 * (dq - qn1)) * (dp * dp)) * (-c1 - if sgn then 0 else c3) * (-c1 - if sgn then 0 else c3) -
          2 * (a2 * (-pn0 * pn1) * (dq * dq) + b2 * (-qn0 * qn1) * (dp * dp)) * (-c1 - if sgn then 0 else c3) * (-c2 - if sgn then c3 else 0) +
          (a2 * (pn0 * (dp - pn0)) * (dq * dq) + b2 * (qn0 * (dq - qn0)) * (dp * dp)) * (-c2 - if sgn then c3 else 0) * (-c2 - if sgn then c3 else 0) : Int) : ℝ) / (2 * 100000 ^ 2 * D2) := by
      field_simp [hD0p.ne', hD1p.ne', hD2p.ne']
    linarith
  linarith

/-- Concrete slice point `q` on slice `r` of cutoff vector `cVec` with parameter `s ∈ [0, 1 - cVec r]`. -/
def qSliceReal (r : Fin 3) (cNum : Int) (s : ℝ) : Fin 3 → ℝ :=
  let cr : ℝ := (cNum : ℝ) / 100
  match r with
  | 0 => ![cr, s, 1 - cr - s]
  | 1 => ![s, cr, 1 - cr - s]
  | 2 => ![s, 1 - cr - s, cr]

private lemma int_cast_ediv_of_dvd {a b : Int} (hb : b ≠ 0) (h : b ∣ a) :
    ((a / b : Int) : ℝ) = (a : ℝ) / (b : ℝ) := by
  rcases h with ⟨k, rfl⟩
  rw [Int.mul_ediv_cancel_left k hb]
  push_cast
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  field_simp [hbr]

lemma qSliceVert_eq_real (r : Fin 3) (cNum sn dq : Int) (hdq : 0 < dq) (hdvd : 100 ∣ dq) :
    qSliceReal r cNum ((sn : ℝ) / (dq : ℝ)) =
      ![((qSliceVert r cNum sn dq).1 : ℝ) / (dq : ℝ),
        ((qSliceVert r cNum sn dq).2.1 : ℝ) / (dq : ℝ),
        1 - ((qSliceVert r cNum sn dq).1 : ℝ) / (dq : ℝ) - ((qSliceVert r cNum sn dq).2.1 : ℝ) / (dq : ℝ)] := by
  have hdqr : (0 : ℝ) < (dq : ℝ) := by exact_mod_cast hdq
  have hcr : (cNum : ℝ) * ((dq / 100 : Int) : ℝ) / (dq : ℝ) = (cNum : ℝ) / 100 := by
    rw [int_cast_ediv_of_dvd (by decide) hdvd]
    push_cast
    field_simp [hdqr.ne']
  match r with
  | 0 =>
    simp only [qSliceVert, qSliceReal]; ext i; match i with
    | 0 => simp [hcr]
    | 1 => simp
    | 2 => simp [hcr]
  | 1 =>
    simp only [qSliceVert, qSliceReal]; ext i; match i with
    | 0 => simp
    | 1 => simp [hcr]
    | 2 => simp [hcr]; ring
  | 2 =>
    simp only [qSliceVert, qSliceReal]; ext i; match i with
    | 0 => simp
    | 1 =>
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_sub, Int.cast_mul]
      rw [sub_div, sub_div, div_self hdqr.ne', hcr]
    | 2 =>
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Int.cast_sub, Int.cast_mul]
      rw [sub_div, sub_div, div_self hdqr.ne', hcr]; ring

/-- Soundness of `checkB1Tree`: if `checkB1Tree r tr pa pb dp sa sb dq = true`, then for EVERY
`p = (p0, 5/12, 7/12 - p0)` with `p0 ∈ [pa/dp, pb/dp]`, EVERY `q = qSliceReal r (cB1Num r) s`
with `s ∈ [sa/dq, sb/dq]`, and EVERY unit-gap `M`, either `p` or `q` achieves half-variance `≥ 5431/50000`! -/
theorem checkB1Tree_sound (r : Fin 3) (tr : B1Tree) :
    ∀ (pa pb dp sa sb dq : Int),
      0 < dp → 12 ∣ dp → 0 ≤ pa → pa ≤ pb → pb ≤ 7 * (dp / 12) →
      0 < dq → 100 ∣ dq → 0 ≤ sa → sa ≤ sb → sb ≤ (100 - cB1Num r) * (dq / 100) →
      checkB1Tree r tr pa pb dp sa sb dq = true →
      ∀ {p0 s : ℝ} {M : Fin 3 → Fin 3 → ℝ},
        (pa : ℝ) / (dp : ℝ) ≤ p0 → p0 ≤ (pb : ℝ) / (dp : ℝ) →
        (sa : ℝ) / (dq : ℝ) ≤ s → s ≤ (sb : ℝ) / (dq : ℝ) →
        UnitGap M →
        (∃ j : Fin 3, (5431 : ℝ) / 50000 ≤ halfVar ![p0, 5 / 12, 7 / 12 - p0] M j) ∨
        (∃ j : Fin 3, (5431 : ℝ) / 50000 ≤ halfVar (qSliceReal r (cB1Num r) s) M j) := by
  induction tr with
  | splitP l ri ihl ihri =>
    intro pa pb dp sa sb dq hdp hd12 hpa hpab hpb hdq hd100 hsa hsab hsb hchk p0 s M hp0a hp0b hsa' hsb' hg
    simp only [checkB1Tree, Bool.and_eq_true] at hchk
    have hdpr : (0 : ℝ) < (dp : ℝ) := by exact_mod_cast hdp
    let mid : ℝ := ((pa + pb : Int) : ℝ) / ((2 * dp : Int) : ℝ)
    have h2dp : 0 < 2 * dp := by omega
    have h12_2 : 12 ∣ 2 * dp := dvd_mul_of_dvd_right hd12 2
    have hdiv2 : 2 * dp / 12 = 2 * (dp / 12) := by omega
    by_cases hcmp : p0 ≤ mid
    · exact ihl (2 * pa) (pa + pb) (2 * dp) sa sb dq h2dp h12_2 (by omega) (by omega) (by omega)
        hdq hd100 hsa hsab hsb hchk.1
        (by push_cast; rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]; exact hp0a) hcmp hsa' hsb' hg
    · exact ihri (pa + pb) (2 * pb) (2 * dp) sa sb dq h2dp h12_2 (by omega) (by omega) (by omega)
        hdq hd100 hsa hsab hsb hchk.2
        (le_of_not_ge hcmp) (by push_cast; rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]; exact hp0b) hsa' hsb' hg
  | splitQ l ri ihl ihri =>
    intro pa pb dp sa sb dq hdp hd12 hpa hpab hpb hdq hd100 hsa hsab hsb hchk p0 s M hp0a hp0b hsa' hsb' hg
    simp only [checkB1Tree, Bool.and_eq_true] at hchk
    have hdqr : (0 : ℝ) < (dq : ℝ) := by exact_mod_cast hdq
    let mid : ℝ := ((sa + sb : Int) : ℝ) / ((2 * dq : Int) : ℝ)
    have h2dq : 0 < 2 * dq := by omega
    have h100_2 : 100 ∣ 2 * dq := dvd_mul_of_dvd_right hd100 2
    have hdiv2 : 2 * dq / 100 = 2 * (dq / 100) := by omega
    have hc_le : (100 - cB1Num r) * (2 * dq / 100) = 2 * ((100 - cB1Num r) * (dq / 100)) := by
      rw [hdiv2]; ring
    by_cases hcmp : s ≤ mid
    · exact ihl pa pb dp (2 * sa) (sa + sb) (2 * dq) hdp hd12 hpa hpab hpb
        h2dq h100_2 (by omega) (by omega) (by omega) hchk.1 hp0a hp0b
        (by push_cast; rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]; exact hsa') hcmp hg
    · exact ihri pa pb dp (sa + sb) (2 * sb) (2 * dq) hdp hd12 hpa hpab hpb
        h2dq h100_2 (by omega) (by omega) (by omega) hchk.2 hp0a hp0b
        (le_of_not_ge hcmp) (by push_cast; rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]; exact hsb') hg
  | leaf a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 =>
    intro pa pb dp sa sb dq hdp hd12 hpa hpab hpb hdq hd100 hsa hsab hsb hchk p0 s M hp0a hp0b hsa' hsb' hg
    simp only [checkB1Tree, Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨hpar, h00⟩, h01⟩, h10⟩, h11⟩ := hchk
    have hdpr : (0 : ℝ) < (dp : ℝ) := by exact_mod_cast hdp
    have hdqr : (0 : ℝ) < (dq : ℝ) := by exact_mod_cast hdq
    have hp2_eq : ((5 * (dp / 12) : Int) : ℝ) / (dp : ℝ) = 5 / 12 := by
      rw [Int.cast_mul, int_cast_ediv_of_dvd (by decide) hd12]; push_cast; field_simp [hdpr.ne']
    let pA : Fin 3 → ℝ := ![(pa : ℝ) / (dp : ℝ), 5 / 12, 7 / 12 - (pa : ℝ) / (dp : ℝ)]
    let pB : Fin 3 → ℝ := ![(pb : ℝ) / (dp : ℝ), 5 / 12, 7 / 12 - (pb : ℝ) / (dp : ℝ)]
    let qA : Fin 3 → ℝ := qSliceReal r (cB1Num r) ((sa : ℝ) / (dq : ℝ))
    let qB : Fin 3 → ℝ := qSliceReal r (cB1Num r) ((sb : ℝ) / (dq : ℝ))
    have hpA_eq : pA = ![(pa : ℝ) / (dp : ℝ), ((5 * (dp / 12) : Int) : ℝ) / (dp : ℝ),
        1 - (pa : ℝ) / (dp : ℝ) - ((5 * (dp / 12) : Int) : ℝ) / (dp : ℝ)] := by
      rw [hp2_eq]; ext i; match i with | 0 => rfl | 1 => rfl | 2 => simp [pA]; ring
    have hpB_eq : pB = ![(pb : ℝ) / (dp : ℝ), ((5 * (dp / 12) : Int) : ℝ) / (dp : ℝ),
        1 - (pb : ℝ) / (dp : ℝ) - ((5 * (dp / 12) : Int) : ℝ) / (dp : ℝ)] := by
      rw [hp2_eq]; ext i; match i with | 0 => rfl | 1 => rfl | 2 => simp [pB]; ring
    have hqA_eq : qA = ![((qSliceVert r (cB1Num r) sa dq).1 : ℝ) / (dq : ℝ),
        ((qSliceVert r (cB1Num r) sa dq).2.1 : ℝ) / (dq : ℝ),
        1 - ((qSliceVert r (cB1Num r) sa dq).1 : ℝ) / (dq : ℝ) - ((qSliceVert r (cB1Num r) sa dq).2.1 : ℝ) / (dq : ℝ)] :=
      qSliceVert_eq_real r (cB1Num r) sa dq hdq hd100
    have hqB_eq : qB = ![((qSliceVert r (cB1Num r) sb dq).1 : ℝ) / (dq : ℝ),
        ((qSliceVert r (cB1Num r) sb dq).2.1 : ℝ) / (dq : ℝ),
        1 - ((qSliceVert r (cB1Num r) sb dq).1 : ℝ) / (dq : ℝ) - ((qSliceVert r (cB1Num r) sb dq).2.1 : ℝ) / (dq : ℝ)] :=
      qSliceVert_eq_real r (cB1Num r) sb dq hdq hd100
    have hv00 : (5431 : ℝ) / 50000 ≤ dualLagrangian M pA qA a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 := by
      rw [hpA_eq, hqA_eq]; exact checkVertInt9_sound hdp hdq h00 M
    have hv01 : (5431 : ℝ) / 50000 ≤ dualLagrangian M pA qB a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 := by
      rw [hpA_eq, hqB_eq]; exact checkVertInt9_sound hdp hdq h01 M
    have hv10 : (5431 : ℝ) / 50000 ≤ dualLagrangian M pB qA a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 := by
      rw [hpB_eq, hqA_eq]; exact checkVertInt9_sound hdp hdq h10 M
    have hv11 : (5431 : ℝ) / 50000 ≤ dualLagrangian M pB qB a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 := by
      rw [hpB_eq, hqB_eq]; exact checkVertInt9_sound hdp hdq h11 M
    -- Convex combination in p and q!
    have hp712 : (7 * (dp / 12) : Int) * 12 = 7 * dp := by omega
    have hpb_le : (pb : ℝ) / (dp : ℝ) ≤ 7 / 12 := by
      have h1 : (pb : ℝ) ≤ ((7 * (dp / 12) : Int) : ℝ) := by exact_mod_cast hpb
      have h2 : ((7 * (dp / 12) : Int) : ℝ) / (dp : ℝ) = 7 / 12 := by
        rw [Int.cast_mul, int_cast_ediv_of_dvd (by decide) hd12]; push_cast; field_simp [hdpr.ne']
      calc (pb : ℝ) / (dp : ℝ) ≤ ((7 * (dp / 12) : Int) : ℝ) / (dp : ℝ) := div_le_div_of_nonneg_right h1 hdpr.le
      _ = 7 / 12 := h2
    have hpa_ge : 0 ≤ (pa : ℝ) / (dp : ℝ) := div_nonneg (by exact_mod_cast hpa) hdpr.le
    have hpab_r : (pa : ℝ) / (dp : ℝ) ≤ (pb : ℝ) / (dp : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hpab) hdpr.le
    have hsb_le : (sb : ℝ) / (dq : ℝ) ≤ 1 - (cB1Num r : ℝ) / 100 := by
      have h1 : (sb : ℝ) ≤ (((100 - cB1Num r) * (dq / 100) : Int) : ℝ) := by exact_mod_cast hsb
      have h2 : (((100 - cB1Num r) * (dq / 100) : Int) : ℝ) / (dq : ℝ) = 1 - (cB1Num r : ℝ) / 100 := by
        rw [Int.cast_mul, Int.cast_sub, int_cast_ediv_of_dvd (by decide) hd100]; push_cast; field_simp [hdqr.ne']
      calc (sb : ℝ) / (dq : ℝ) ≤ (((100 - cB1Num r) * (dq / 100) : Int) : ℝ) / (dq : ℝ) := div_le_div_of_nonneg_right h1 hdqr.le
      _ = 1 - (cB1Num r : ℝ) / 100 := h2
    have hsa_ge : 0 ≤ (sa : ℝ) / (dq : ℝ) := div_nonneg (by exact_mod_cast hsa) hdqr.le
    have hsab_r : (sa : ℝ) / (dq : ℝ) ≤ (sb : ℝ) / (dq : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hsab) hdqr.le
    have hc_pos : 0 ≤ (cB1Num r : ℝ) / 100 := by match r with | 0 | 1 | 2 => norm_num [cB1Num]
    have hpA_s : Simplex pA := ⟨fun i => by match i with | 0 => simp [pA]; linarith | 1 => norm_num [pA] | 2 => simp [pA]; linarith,
      by simp [pA, Fin.sum_univ_three]; ring⟩
    have hpB_s : Simplex pB := ⟨fun i => by match i with | 0 => simp [pB]; linarith | 1 => norm_num [pB] | 2 => simp [pB]; linarith,
      by simp [pB, Fin.sum_univ_three]; ring⟩
    have hq_s : ∀ u : ℝ, 0 ≤ u → u ≤ 1 - (cB1Num r : ℝ) / 100 → Simplex (qSliceReal r (cB1Num r) u) := fun u hu0 hu1 =>
      ⟨fun i => by match r, i with
        | 0, 0 | 1, 1 | 2, 2 => simp [qSliceReal]; linarith
        | 0, 1 | 1, 0 | 2, 0 => simp [qSliceReal]; linarith
        | 0, 2 | 1, 2 | 2, 1 => simp [qSliceReal]; linarith,
       by match r with
         | 0 | 1 | 2 =>
           simp only [qSliceReal, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
             Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring⟩
    have hqA_s := hq_s _ hsa_ge (by linarith)
    have hqB_s := hq_s _ (by linarith) hsb_le
    -- Obtain convex parameter tp ∈ [0, 1] for p and tq ∈ [0, 1] for q
    have htp : ∃ tp : ℝ, 0 ≤ tp ∧ tp ≤ 1 ∧ ![p0, 5 / 12, 7 / 12 - p0] = fun i => (1 - tp) * pA i + tp * pB i := by
      by_cases heq : (pa : ℝ) / (dp : ℝ) = (pb : ℝ) / (dp : ℝ)
      · refine ⟨0, le_rfl, by norm_num, ?_⟩
        ext i; match i with | 0 => simp [pA]; linarith | 1 => simp [pA] | 2 => simp [pA]; linarith
      · have hlt : (pa : ℝ) / (dp : ℝ) < (pb : ℝ) / (dp : ℝ) := lt_of_le_of_ne hpab_r heq
        let tp := (p0 - (pa : ℝ) / (dp : ℝ)) / ((pb : ℝ) / (dp : ℝ) - (pa : ℝ) / (dp : ℝ))
        refine ⟨tp, div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith), ?_⟩
        have hcomb : (1 - tp) * ((pa : ℝ) / (dp : ℝ)) + tp * ((pb : ℝ) / (dp : ℝ)) = p0 := by
          have hmul : ((pb : ℝ) / (dp : ℝ) - (pa : ℝ) / (dp : ℝ)) * tp = p0 - (pa : ℝ) / (dp : ℝ) :=
            mul_div_cancel₀ _ (show (pb : ℝ) / (dp : ℝ) - (pa : ℝ) / (dp : ℝ) ≠ 0 by linarith)
          linear_combination hmul
        ext i; match i with
        | 0 => simp only [pA, pB, Matrix.cons_val_zero]; exact hcomb.symm
        | 1 => simp only [pA, pB, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
        | 2 => simp only [pA, pB, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; linarith only [hcomb]
    have htq : ∃ tq : ℝ, 0 ≤ tq ∧ tq ≤ 1 ∧ qSliceReal r (cB1Num r) s = fun i => (1 - tq) * qA i + tq * qB i := by
      by_cases heq : (sa : ℝ) / (dq : ℝ) = (sb : ℝ) / (dq : ℝ)
      · refine ⟨0, le_rfl, by norm_num, ?_⟩
        have hs_eq : s = (sa : ℝ) / (dq : ℝ) := by linarith
        ext i; simp [qA, hs_eq]
      · have hlt : (sa : ℝ) / (dq : ℝ) < (sb : ℝ) / (dq : ℝ) := lt_of_le_of_ne hsab_r heq
        let tq := (s - (sa : ℝ) / (dq : ℝ)) / ((sb : ℝ) / (dq : ℝ) - (sa : ℝ) / (dq : ℝ))
        refine ⟨tq, div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith), ?_⟩
        have hcomb : (1 - tq) * ((sa : ℝ) / (dq : ℝ)) + tq * ((sb : ℝ) / (dq : ℝ)) = s := by
          have hmul : ((sb : ℝ) / (dq : ℝ) - (sa : ℝ) / (dq : ℝ)) * tq = s - (sa : ℝ) / (dq : ℝ) :=
            mul_div_cancel₀ _ (show (sb : ℝ) / (dq : ℝ) - (sa : ℝ) / (dq : ℝ) ≠ 0 by linarith)
          linear_combination hmul
        ext i; dsimp only [qA, qB]; match r, i with
        | 0, 0 | 1, 1 | 2, 2 =>
          simp only [qSliceReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]; ring
        | 0, 1 | 1, 0 | 2, 0 =>
          simp only [qSliceReal, Matrix.cons_val_zero, Matrix.cons_val_one]; exact hcomb.symm
        | 0, 2 | 1, 2 | 2, 1 =>
          simp only [qSliceReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]; linarith only [hcomb]
    obtain ⟨tp, htp0, htp1, hp_eq⟩ := htp
    obtain ⟨tq, htq0, htq1, hq_eq⟩ := htq
    -- Combine the 4 vertex Lagrangian bounds via joint concavity of dualLagrangian!
    simp only [checkDualParams, Bool.and_eq_true, decide_eq_true_eq] at hpar
    have ha0r : (0 : ℝ) ≤ (a0 : ℝ) / 10000 := div_nonneg (by exact_mod_cast hpar.1.1.1) (by norm_num)
    have ha1r : (0 : ℝ) ≤ (a1 : ℝ) / 10000 := div_nonneg (by exact_mod_cast hpar.1.1.2.1) (by norm_num)
    have ha2r : (0 : ℝ) ≤ (a2 : ℝ) / 10000 := div_nonneg (by exact_mod_cast hpar.1.1.2.2.1) (by norm_num)
    have hb0r : (0 : ℝ) ≤ (b0 : ℝ) / 10000 := div_nonneg (by exact_mod_cast hpar.1.1.2.2.2.1) (by norm_num)
    have hb1r : (0 : ℝ) ≤ (b1 : ℝ) / 10000 := div_nonneg (by exact_mod_cast hpar.1.1.2.2.2.2.1) (by norm_num)
    have hb2r : (0 : ℝ) ≤ (b2 : ℝ) / 10000 := div_nonneg (by exact_mod_cast hpar.1.1.2.2.2.2.2) (by norm_num)
    have hlag_ge : (5431 : ℝ) / 50000 ≤
        dualLagrangian M ![p0, 5 / 12, 7 / 12 - p0] (qSliceReal r (cB1Num r) s) a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 := by
      have hconv_sum :
          (1 - tp) * (1 - tq) * dualLagrangian M pA qA a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 +
          (1 - tp) * tq * dualLagrangian M pA qB a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 +
          tp * (1 - tq) * dualLagrangian M pB qA a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 +
          tp * tq * dualLagrangian M pB qB a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 ≤
          dualLagrangian M ![p0, 5 / 12, 7 / 12 - p0] (qSliceReal r (cB1Num r) s) a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 := by
        rw [hp_eq, hq_eq]
        unfold dualLagrangian
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have hp_c0 := halfVar_concave2 (M := M) hpA_s hpB_s htp0 htp1 0
        have hp_c1 := halfVar_concave2 (M := M) hpA_s hpB_s htp0 htp1 1
        have hp_c2 := halfVar_concave2 (M := M) hpA_s hpB_s htp0 htp1 2
        have hq_c0 := halfVar_concave2 (M := M) hqA_s hqB_s htq0 htq1 0
        have hq_c1 := halfVar_concave2 (M := M) hqA_s hqB_s htq0 htq1 1
        have hq_c2 := halfVar_concave2 (M := M) hqA_s hqB_s htq0 htq1 2
        have m0 := mul_le_mul_of_nonneg_left hp_c0 ha0r
        have m1 := mul_le_mul_of_nonneg_left hp_c1 ha1r
        have m2 := mul_le_mul_of_nonneg_left hp_c2 ha2r
        have n0 := mul_le_mul_of_nonneg_left hq_c0 hb0r
        have n1 := mul_le_mul_of_nonneg_left hq_c1 hb1r
        have n2 := mul_le_mul_of_nonneg_left hq_c2 hb2r
        linarith
      have hw00 := mul_le_mul_of_nonneg_left hv00 (mul_nonneg (sub_nonneg.mpr htp1) (sub_nonneg.mpr htq1))
      have hw01 := mul_le_mul_of_nonneg_left hv01 (mul_nonneg (sub_nonneg.mpr htp1) htq0)
      have hw10 := mul_le_mul_of_nonneg_left hv10 (mul_nonneg htp0 (sub_nonneg.mpr htq1))
      have hw11 := mul_le_mul_of_nonneg_left hv11 (mul_nonneg htp0 htq0)
      have hsum_hw :
          (1 - tp) * (1 - tq) * (5431 / 50000 : ℝ) + (1 - tp) * tq * (5431 / 50000) +
          tp * (1 - tq) * (5431 / 50000) + tp * tq * (5431 / 50000) = 5431 / 50000 := by ring
      linarith only [hconv_sum, hw00, hw01, hw10, hw11, hsum_hw]
    -- Contradiction if both p and q had all columns < 5431/50000
    by_contra hboth
    push Not at hboth
    have hdp_back : checkDualParams a0 a1 a2 b0 b1 b2 c0 c1 c2 c3 = true := by
      simp only [checkDualParams, Bool.and_eq_true, decide_eq_true_eq]; exact hpar
    have hle := dualLagrangian_le_max (sgn := sgn) (T := max (max (halfVar ![p0, 5 / 12, 7 / 12 - p0] M 0)
      (max (halfVar ![p0, 5 / 12, 7 / 12 - p0] M 1) (halfVar ![p0, 5 / 12, 7 / 12 - p0] M 2)))
      (max (halfVar (qSliceReal r (cB1Num r) s) M 0)
      (max (halfVar (qSliceReal r (cB1Num r) s) M 1) (halfVar (qSliceReal r (cB1Num r) s) M 2))))
      hg hdp_back
      (fun j => by match j with
        | 0 => exact le_trans (le_max_left _ _) (le_max_left _ _)
        | 1 => exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
        | 2 => exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
      (fun j => by match j with
        | 0 => exact le_trans (le_max_left _ _) (le_max_right _ _)
        | 1 => exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
        | 2 => exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
    have hlt_max :
        max (max (halfVar ![p0, 5 / 12, 7 / 12 - p0] M 0)
          (max (halfVar ![p0, 5 / 12, 7 / 12 - p0] M 1) (halfVar ![p0, 5 / 12, 7 / 12 - p0] M 2)))
          (max (halfVar (qSliceReal r (cB1Num r) s) M 0)
          (max (halfVar (qSliceReal r (cB1Num r) s) M 1) (halfVar (qSliceReal r (cB1Num r) s) M 2))) <
        5431 / 50000 :=
      max_lt (max_lt (hboth.1 0) (max_lt (hboth.1 1) (hboth.1 2)))
        (max_lt (hboth.2 0) (max_lt (hboth.2 1) (hboth.2 2)))
    linarith

/-- Simplex containment in a `PTri` (with every vertex inside `Δ_3`). -/
def ValidPTri (T : PTri) : Prop :=
  0 < T.dp ∧
  0 ≤ T.x0 ∧ 0 ≤ T.y0 ∧ T.x0 + T.y0 ≤ T.dp ∧
  0 ≤ T.x1 ∧ 0 ≤ T.y1 ∧ T.x1 + T.y1 ≤ T.dp ∧
  0 ≤ T.x2 ∧ 0 ≤ T.y2 ∧ T.x2 + T.y2 ≤ T.dp

def InPTri (T : PTri) (p0 p1 : ℝ) : Prop :=
  0 < (T.dp : ℝ) ∧
  ∃ l0 l1 l2 : ℝ, 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ l0 + l1 + l2 = 1 ∧
    p0 = (l0 * (T.x0 : ℝ) + l1 * (T.x1 : ℝ) + l2 * (T.x2 : ℝ)) / (T.dp : ℝ) ∧
    p1 = (l0 * (T.y0 : ℝ) + l1 * (T.y1 : ℝ) + l2 * (T.y2 : ℝ)) / (T.dp : ℝ)

lemma bisectPTri_valid {T : PTri} (hV : ValidPTri T) (bi bj : Fin 3) :
    ValidPTri (bisectPTriLeft T bi bj) ∧ ValidPTri (bisectPTriRight T bi bj) := by
  obtain ⟨hdp, hx0, hy0, hs0, hx1, hy1, hs1, hx2, hy2, hs2⟩ := hV
  match bi, bj with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    dsimp only [ValidPTri, bisectPTriLeft, bisectPTriRight]
    simp only [beq_iff_eq, Fin.reduceEq, ite_true, ite_false]
    constructor <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma bisectPTri_cover {T : PTri} {bi bj : Fin 3} (hne : bi ≠ bj) {p0 p1 : ℝ} (hIn : InPTri T p0 p1) :
    InPTri (bisectPTriLeft T bi bj) p0 p1 ∨ InPTri (bisectPTriRight T bi bj) p0 p1 := by
  obtain ⟨hdp, l0, l1, l2, hl0, hl1, hl2, hlsum, hx, hy⟩ := hIn
  have hdp2 : 0 < ((2 * T.dp : Int) : ℝ) := by push_cast; linarith
  have hdp_ne : (T.dp : ℝ) ≠ 0 := hdp.ne'
  match bi, bj with
  | 0, 0 | 1, 1 | 2, 2 => exact False.elim (hne rfl)
  | 0, 1 =>
    by_cases hcmp : l0 ≤ l1
    · right; refine ⟨hdp2, 2 * l0, l1 - l0, l2, by linarith, by linarith, hl2, by linarith, ?_, ?_⟩
      · rw [hx]; simp [bisectPTriRight]; field_simp; ring
      · rw [hy]; simp [bisectPTriRight]; field_simp; ring
    · left; refine ⟨hdp2, l0 - l1, 2 * l1, l2, by linarith, by linarith, hl2, by linarith, ?_, ?_⟩
      · rw [hx]; simp [bisectPTriLeft]; field_simp; ring
      · rw [hy]; simp [bisectPTriLeft]; field_simp; ring
  | 1, 0 =>
    by_cases hcmp : l1 ≤ l0
    · right; refine ⟨hdp2, l0 - l1, 2 * l1, l2, by linarith, by linarith, hl2, by linarith, ?_, ?_⟩
      · rw [hx]; simp [bisectPTriRight]; field_simp; ring
      · rw [hy]; simp [bisectPTriRight]; field_simp; ring
    · left; refine ⟨hdp2, 2 * l0, l1 - l0, l2, by linarith, by linarith, hl2, by linarith, ?_, ?_⟩
      · rw [hx]; simp [bisectPTriLeft]; field_simp; ring
      · rw [hy]; simp [bisectPTriLeft]; field_simp; ring
  | 0, 2 =>
    by_cases hcmp : l0 ≤ l2
    · right; refine ⟨hdp2, 2 * l0, l1, l2 - l0, by linarith, hl1, by linarith, by linarith, ?_, ?_⟩
      · rw [hx]; simp [bisectPTriRight]; field_simp; ring
      · rw [hy]; simp [bisectPTriRight]; field_simp; ring
    · left; refine ⟨hdp2, l0 - l2, l1, 2 * l2, by linarith, hl1, by linarith, by linarith, ?_, ?_⟩
      · rw [hx]; simp [bisectPTriLeft]; field_simp; ring
      · rw [hy]; simp [bisectPTriLeft]; field_simp; ring
  | 2, 0 =>
    by_cases hcmp : l2 ≤ l0
    · right; refine ⟨hdp2, l0 - l2, l1, 2 * l2, by linarith, hl1, by linarith, by linarith, ?_, ?_⟩
      · rw [hx]; simp [bisectPTriRight]; field_simp; ring
      · rw [hy]; simp [bisectPTriRight]; field_simp; ring
    · left; refine ⟨hdp2, 2 * l0, l1, l2 - l0, by linarith, hl1, by linarith, by linarith, ?_, ?_⟩
      · rw [hx]; simp [bisectPTriLeft]; field_simp; ring
      · rw [hy]; simp [bisectPTriLeft]; field_simp; ring
  | 1, 2 =>
    by_cases hcmp : l1 ≤ l2
    · right; refine ⟨hdp2, l0, 2 * l1, l2 - l1, hl0, by linarith, by linarith, by linarith, ?_, ?_⟩
      · rw [hx]; simp [bisectPTriRight]; field_simp; ring
      · rw [hy]; simp [bisectPTriRight]; field_simp; ring
    · left; refine ⟨hdp2, l0, l1 - l2, 2 * l2, hl0, by linarith, by linarith, by linarith, ?_, ?_⟩
      · rw [hx]; simp [bisectPTriLeft]; field_simp; ring
      · rw [hy]; simp [bisectPTriLeft]; field_simp; ring
  | 2, 1 =>
    by_cases hcmp : l2 ≤ l1
    · right; refine ⟨hdp2, l0, l1 - l2, 2 * l2, hl0, by linarith, by linarith, by linarith, ?_, ?_⟩
      · rw [hx]; simp [bisectPTriRight]; field_simp; ring
      · rw [hy]; simp [bisectPTriRight]; field_simp; ring
    · left; refine ⟨hdp2, l0, 2 * l1, l2 - l1, hl0, by linarith, by linarith, by linarith, ?_, ?_⟩
      · rw [hx]; simp [bisectPTriLeft]; field_simp; ring
      · rw [hy]; simp [bisectPTriLeft]; field_simp; ring

/-- Soundness of `checkATree`: if `checkATree r tr T sa sb dq = true`, then for EVERY `(p0, p1)` in `T`,
EVERY `q = qSliceReal r (cANum r) s` with `s ∈ [sa/dq, sb/dq]`, and EVERY unit-gap `M`,
either `p = (p0, p1, 1 - p0 - p1)` or `q` achieves half-variance `≥ 5431/50000`! -/
theorem checkATree_sound (r : Fin 3) (tr : ATree) :
    ∀ (T : PTri) (sa sb dq : Int),
      ValidPTri T →
      0 < dq → 100 ∣ dq → 0 ≤ sa → sa ≤ sb → sb ≤ (100 - cANum r) * (dq / 100) →
      checkATree r tr T sa sb dq = true →
      ∀ {p0 p1 s : ℝ} {M : Fin 3 → Fin 3 → ℝ},
        InPTri T p0 p1 →
        (sa : ℝ) / (dq : ℝ) ≤ s → s ≤ (sb : ℝ) / (dq : ℝ) →
        UnitGap M →
        (∃ j : Fin 3, (5431 : ℝ) / 50000 ≤ halfVar ![p0, p1, 1 - p0 - p1] M j) ∨
        (∃ j : Fin 3, (5431 : ℝ) / 50000 ≤ halfVar (qSliceReal r (cANum r) s) M j) := by
  induction tr with
  | splitT bi bj l ri ihl ihri =>
    intro T sa sb dq hV hdq hd100 hsa hsab hsb hchk p0 p1 s M hIn hsa' hsb' hg
    simp only [checkATree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have ⟨hVL, hVR⟩ := bisectPTri_valid hV bi bj
    rcases bisectPTri_cover hchk.1.1 hIn with hL | hR
    · exact ihl _ sa sb dq hVL hdq hd100 hsa hsab hsb hchk.1.2 hL hsa' hsb' hg
    · exact ihri _ sa sb dq hVR hdq hd100 hsa hsab hsb hchk.2 hR hsa' hsb' hg
  | splitQ l ri ihl ihri =>
    intro T sa sb dq hV hdq hd100 hsa hsab hsb hchk p0 p1 s M hIn hsa' hsb' hg
    simp only [checkATree, Bool.and_eq_true] at hchk
    have hdqr : (0 : ℝ) < (dq : ℝ) := by exact_mod_cast hdq
    let mid : ℝ := ((sa + sb : Int) : ℝ) / ((2 * dq : Int) : ℝ)
    have h2dq : 0 < 2 * dq := by omega
    have h100_2 : 100 ∣ 2 * dq := dvd_mul_of_dvd_right hd100 2
    have hdiv2 : 2 * dq / 100 = 2 * (dq / 100) := by omega
    have hc_le : (100 - cANum r) * (2 * dq / 100) = 2 * ((100 - cANum r) * (dq / 100)) := by
      rw [hdiv2]; ring
    by_cases hcmp : s ≤ mid
    · exact ihl T (2 * sa) (sa + sb) (2 * dq) hV h2dq h100_2 (by omega) (by omega) (by omega)
        hchk.1 hIn (by push_cast; rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]; exact hsa') hcmp hg
    · exact ihri T (sa + sb) (2 * sb) (2 * dq) hV h2dq h100_2 (by omega) (by omega) (by omega)
        hchk.2 hIn (le_of_not_ge hcmp) (by push_cast; rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]; exact hsb') hg
  | leaf a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 =>
    intro T sa sb dq hV hdq hd100 hsa hsab hsb hchk p0 p1 s M hIn hsa' hsb' hg
    simp only [checkATree, Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨hpar, h00⟩, h01⟩, h10⟩, h11⟩, h20⟩, h21⟩ := hchk
    obtain ⟨hdp, hx0, hy0, hs0, hx1, hy1, hs1, hx2, hy2, hs2⟩ := hV
    obtain ⟨hdpr, l0, l1, l2, hl0, hl1, hl2, hlsum, hp0_eq, hp1_eq⟩ := hIn
    have hdqr : (0 : ℝ) < (dq : ℝ) := by exact_mod_cast hdq
    let mkP (x y : Int) : Fin 3 → ℝ :=
      ![(x : ℝ) / (T.dp : ℝ), (y : ℝ) / (T.dp : ℝ), 1 - (x : ℝ) / (T.dp : ℝ) - (y : ℝ) / (T.dp : ℝ)]
    let P0 := mkP T.x0 T.y0
    let P1 := mkP T.x1 T.y1
    let P2 := mkP T.x2 T.y2
    let qA := qSliceReal r (cANum r) ((sa : ℝ) / (dq : ℝ))
    let qB := qSliceReal r (cANum r) ((sb : ℝ) / (dq : ℝ))
    have hqA_eq : qA = ![((qSliceVert r (cANum r) sa dq).1 : ℝ) / (dq : ℝ),
        ((qSliceVert r (cANum r) sa dq).2.1 : ℝ) / (dq : ℝ),
        1 - ((qSliceVert r (cANum r) sa dq).1 : ℝ) / (dq : ℝ) - ((qSliceVert r (cANum r) sa dq).2.1 : ℝ) / (dq : ℝ)] :=
      qSliceVert_eq_real r (cANum r) sa dq hdq hd100
    have hqB_eq : qB = ![((qSliceVert r (cANum r) sb dq).1 : ℝ) / (dq : ℝ),
        ((qSliceVert r (cANum r) sb dq).2.1 : ℝ) / (dq : ℝ),
        1 - ((qSliceVert r (cANum r) sb dq).1 : ℝ) / (dq : ℝ) - ((qSliceVert r (cANum r) sb dq).2.1 : ℝ) / (dq : ℝ)] :=
      qSliceVert_eq_real r (cANum r) sb dq hdq hd100
    have hv00 : (5431 : ℝ) / 50000 ≤ dualLagrangian M P0 qA a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 := by
      rw [hqA_eq]; exact checkVertInt9_sound hdp hdq h00 M
    have hv01 : (5431 : ℝ) / 50000 ≤ dualLagrangian M P0 qB a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 := by
      rw [hqB_eq]; exact checkVertInt9_sound hdp hdq h01 M
    have hv10 : (5431 : ℝ) / 50000 ≤ dualLagrangian M P1 qA a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 := by
      rw [hqA_eq]; exact checkVertInt9_sound hdp hdq h10 M
    have hv11 : (5431 : ℝ) / 50000 ≤ dualLagrangian M P1 qB a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 := by
      rw [hqB_eq]; exact checkVertInt9_sound hdp hdq h11 M
    have hv20 : (5431 : ℝ) / 50000 ≤ dualLagrangian M P2 qA a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 := by
      rw [hqA_eq]; exact checkVertInt9_sound hdp hdq h20 M
    have hv21 : (5431 : ℝ) / 50000 ≤ dualLagrangian M P2 qB a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 := by
      rw [hqB_eq]; exact checkVertInt9_sound hdp hdq h21 M
    have hmkP_s : ∀ (x y : Int), 0 ≤ x → 0 ≤ y → x + y ≤ T.dp → Simplex (mkP x y) := fun x y hx hy hxy => by
      have hxr : (0 : ℝ) ≤ x := by exact_mod_cast hx
      have hyr : (0 : ℝ) ≤ y := by exact_mod_cast hy
      have hxyr : (x : ℝ) + y ≤ (T.dp : ℝ) := by exact_mod_cast hxy
      refine ⟨fun i => by match i with
        | 0 => simp [mkP]; exact div_nonneg hxr hdpr.le
        | 1 => simp [mkP]; exact div_nonneg hyr hdpr.le
        | 2 =>
          simp only [mkP, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          have hle1 : ((x : ℝ) + y) / (T.dp : ℝ) ≤ 1 := (div_le_one hdpr).mpr hxyr
          rw [add_div] at hle1; linarith only [hle1],
        by simp only [mkP, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring⟩
    have hP0_s := hmkP_s T.x0 T.y0 hx0 hy0 hs0
    have hP1_s := hmkP_s T.x1 T.y1 hx1 hy1 hs1
    have hP2_s := hmkP_s T.x2 T.y2 hx2 hy2 hs2
    have hsb_le : (sb : ℝ) / (dq : ℝ) ≤ 1 - (cANum r : ℝ) / 100 := by
      have h1 : (sb : ℝ) ≤ (((100 - cANum r) * (dq / 100) : Int) : ℝ) := by exact_mod_cast hsb
      have h2 : (((100 - cANum r) * (dq / 100) : Int) : ℝ) / (dq : ℝ) = 1 - (cANum r : ℝ) / 100 := by
        rw [Int.cast_mul, Int.cast_sub, int_cast_ediv_of_dvd (by decide) hd100]; push_cast; field_simp [hdqr.ne']
      calc (sb : ℝ) / (dq : ℝ) ≤ (((100 - cANum r) * (dq / 100) : Int) : ℝ) / (dq : ℝ) := div_le_div_of_nonneg_right h1 hdqr.le
      _ = 1 - (cANum r : ℝ) / 100 := h2
    have hsa_ge : 0 ≤ (sa : ℝ) / (dq : ℝ) := div_nonneg (by exact_mod_cast hsa) hdqr.le
    have hsab_r : (sa : ℝ) / (dq : ℝ) ≤ (sb : ℝ) / (dq : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hsab) hdqr.le
    have hc_pos : 0 ≤ (cANum r : ℝ) / 100 := by match r with | 0 | 1 | 2 => norm_num [cANum]
    have hq_s : ∀ u : ℝ, 0 ≤ u → u ≤ 1 - (cANum r : ℝ) / 100 → Simplex (qSliceReal r (cANum r) u) := fun u hu0 hu1 =>
      ⟨fun i => by match r, i with
        | 0, 0 | 1, 1 | 2, 2 => simp [qSliceReal]; linarith
        | 0, 1 | 1, 0 | 2, 0 => simp [qSliceReal]; linarith
        | 0, 2 | 1, 2 | 2, 1 => simp [qSliceReal]; linarith,
       by match r with
         | 0 | 1 | 2 =>
           simp only [qSliceReal, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
             Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring⟩
    have hqA_s := hq_s _ hsa_ge (by linarith)
    have hqB_s := hq_s _ (by linarith) hsb_le
    have hp_comb : ![p0, p1, 1 - p0 - p1] = fun i => l0 * P0 i + l1 * P1 i + l2 * P2 i := by
      ext i; match i with
      | 0 => simp only [P0, P1, P2, mkP, Matrix.cons_val_zero]; rw [hp0_eq]; field_simp [hdpr.ne']
      | 1 => simp only [P0, P1, P2, mkP, Matrix.cons_val_one, Matrix.cons_val_zero]
             rw [hp1_eq]; field_simp [hdpr.ne']
      | 2 => simp only [P0, P1, P2, mkP, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
             rw [hp0_eq, hp1_eq]
             have : l0 + l1 + l2 = 1 := hlsum
             field_simp [hdpr.ne']; nlinarith
    have htq : ∃ tq : ℝ, 0 ≤ tq ∧ tq ≤ 1 ∧ qSliceReal r (cANum r) s = fun i => (1 - tq) * qA i + tq * qB i := by
      by_cases heq : (sa : ℝ) / (dq : ℝ) = (sb : ℝ) / (dq : ℝ)
      · refine ⟨0, le_rfl, by norm_num, ?_⟩
        have hs_eq : s = (sa : ℝ) / (dq : ℝ) := by linarith
        ext i; simp [qA, hs_eq]
      · have hlt : (sa : ℝ) / (dq : ℝ) < (sb : ℝ) / (dq : ℝ) := lt_of_le_of_ne hsab_r heq
        let tq := (s - (sa : ℝ) / (dq : ℝ)) / ((sb : ℝ) / (dq : ℝ) - (sa : ℝ) / (dq : ℝ))
        refine ⟨tq, div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith), ?_⟩
        have hcomb : (1 - tq) * ((sa : ℝ) / (dq : ℝ)) + tq * ((sb : ℝ) / (dq : ℝ)) = s := by
          have hmul : ((sb : ℝ) / (dq : ℝ) - (sa : ℝ) / (dq : ℝ)) * tq = s - (sa : ℝ) / (dq : ℝ) :=
            mul_div_cancel₀ _ (show (sb : ℝ) / (dq : ℝ) - (sa : ℝ) / (dq : ℝ) ≠ 0 by linarith)
          linear_combination hmul
        ext i; dsimp only [qA, qB]; match r, i with
        | 0, 0 | 1, 1 | 2, 2 =>
          simp only [qSliceReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]; ring
        | 0, 1 | 1, 0 | 2, 0 =>
          simp only [qSliceReal, Matrix.cons_val_zero, Matrix.cons_val_one]; exact hcomb.symm
        | 0, 2 | 1, 2 | 2, 1 =>
          simp only [qSliceReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]; linarith only [hcomb]
    obtain ⟨tq, htq0, htq1, hq_eq⟩ := htq
    simp only [checkDualParams, Bool.and_eq_true, decide_eq_true_eq] at hpar
    have ha0r : (0 : ℝ) ≤ (a0 : ℝ) / 10000 := div_nonneg (by exact_mod_cast hpar.1.1.1) (by norm_num)
    have ha1r : (0 : ℝ) ≤ (a1 : ℝ) / 10000 := div_nonneg (by exact_mod_cast hpar.1.1.2.1) (by norm_num)
    have ha2r : (0 : ℝ) ≤ (a2 : ℝ) / 10000 := div_nonneg (by exact_mod_cast hpar.1.1.2.2.1) (by norm_num)
    have hb0r : (0 : ℝ) ≤ (b0 : ℝ) / 10000 := div_nonneg (by exact_mod_cast hpar.1.1.2.2.2.1) (by norm_num)
    have hb1r : (0 : ℝ) ≤ (b1 : ℝ) / 10000 := div_nonneg (by exact_mod_cast hpar.1.1.2.2.2.2.1) (by norm_num)
    have hb2r : (0 : ℝ) ≤ (b2 : ℝ) / 10000 := div_nonneg (by exact_mod_cast hpar.1.1.2.2.2.2.2) (by norm_num)
    have hlag_ge : (5431 : ℝ) / 50000 ≤
        dualLagrangian M ![p0, p1, 1 - p0 - p1] (qSliceReal r (cANum r) s) a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 := by
      have hconv_sum :
          l0 * (1 - tq) * dualLagrangian M P0 qA a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 +
          l0 * tq * dualLagrangian M P0 qB a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 +
          l1 * (1 - tq) * dualLagrangian M P1 qA a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 +
          l1 * tq * dualLagrangian M P1 qB a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 +
          l2 * (1 - tq) * dualLagrangian M P2 qA a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 +
          l2 * tq * dualLagrangian M P2 qB a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 ≤
          dualLagrangian M ![p0, p1, 1 - p0 - p1] (qSliceReal r (cANum r) s) a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 := by
        rw [hp_comb, hq_eq]
        unfold dualLagrangian
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have hp_c0 := halfVar_concave3 (M := M) hP0_s hP1_s hP2_s hl0 hl1 hl2 hlsum 0
        have hp_c1 := halfVar_concave3 (M := M) hP0_s hP1_s hP2_s hl0 hl1 hl2 hlsum 1
        have hp_c2 := halfVar_concave3 (M := M) hP0_s hP1_s hP2_s hl0 hl1 hl2 hlsum 2
        have hq_c0 := halfVar_concave2 (M := M) hqA_s hqB_s htq0 htq1 0
        have hq_c1 := halfVar_concave2 (M := M) hqA_s hqB_s htq0 htq1 1
        have hq_c2 := halfVar_concave2 (M := M) hqA_s hqB_s htq0 htq1 2
        have m0 := mul_le_mul_of_nonneg_left hp_c0 ha0r
        have m1 := mul_le_mul_of_nonneg_left hp_c1 ha1r
        have m2 := mul_le_mul_of_nonneg_left hp_c2 ha2r
        have n0 := mul_le_mul_of_nonneg_left hq_c0 hb0r
        have n1 := mul_le_mul_of_nonneg_left hq_c1 hb1r
        have n2 := mul_le_mul_of_nonneg_left hq_c2 hb2r
        have hl2_eq : l2 = 1 - l0 - l1 := by linarith only [hlsum]
        rw [hl2_eq] at m0 m1 m2 ⊢
        have hdiff :
            ((a0 : ℝ) / 10000 * halfVar (fun i => l0 * P0 i + l1 * P1 i + (1 - l0 - l1) * P2 i) M 0 +
              (b0 : ℝ) / 10000 * halfVar (fun i => (1 - tq) * qA i + tq * qB i) M 0 +
            ((a1 : ℝ) / 10000 * halfVar (fun i => l0 * P0 i + l1 * P1 i + (1 - l0 - l1) * P2 i) M 1 +
              (b1 : ℝ) / 10000 * halfVar (fun i => (1 - tq) * qA i + tq * qB i) M 1) +
            ((a2 : ℝ) / 10000 * halfVar (fun i => l0 * P0 i + l1 * P1 i + (1 - l0 - l1) * P2 i) M 2 +
              (b2 : ℝ) / 10000 * halfVar (fun i => (1 - tq) * qA i + tq * qB i) M 2) +
            ((c0 : ℝ) / 100000 * (1 - (M 0 0 - M 0 1) + (1 - (M 1 1 - M 1 0))) +
             (c1 : ℝ) / 100000 * (1 - (M 0 0 - M 0 2) + (1 - (M 2 2 - M 2 0))) +
             (c2 : ℝ) / 100000 * (1 - (M 1 1 - M 1 2) + (1 - (M 2 2 - M 2 1))) +
             (c3 : ℝ) / 100000 *
               if sgn = true then 1 - (M 0 0 - M 0 1) + (1 - (M 1 1 - M 1 2)) + (1 - (M 2 2 - M 2 0))
               else 1 - (M 0 0 - M 0 2) + (1 - (M 2 2 - M 2 1)) + (1 - (M 1 1 - M 1 0)))) -
            (l0 * (1 - tq) * ((a0 : ℝ) / 10000 * halfVar P0 M 0 + (b0 : ℝ) / 10000 * halfVar qA M 0 +
              ((a1 : ℝ) / 10000 * halfVar P0 M 1 + (b1 : ℝ) / 10000 * halfVar qA M 1) +
              ((a2 : ℝ) / 10000 * halfVar P0 M 2 + (b2 : ℝ) / 10000 * halfVar qA M 2) +
              ((c0 : ℝ) / 100000 * (1 - (M 0 0 - M 0 1) + (1 - (M 1 1 - M 1 0))) +
               (c1 : ℝ) / 100000 * (1 - (M 0 0 - M 0 2) + (1 - (M 2 2 - M 2 0))) +
               (c2 : ℝ) / 100000 * (1 - (M 1 1 - M 1 2) + (1 - (M 2 2 - M 2 1))) +
               (c3 : ℝ) / 100000 *
                 if sgn = true then 1 - (M 0 0 - M 0 1) + (1 - (M 1 1 - M 1 2)) + (1 - (M 2 2 - M 2 0))
                 else 1 - (M 0 0 - M 0 2) + (1 - (M 2 2 - M 2 1)) + (1 - (M 1 1 - M 1 0)))) +
             l0 * tq * ((a0 : ℝ) / 10000 * halfVar P0 M 0 + (b0 : ℝ) / 10000 * halfVar qB M 0 +
              ((a1 : ℝ) / 10000 * halfVar P0 M 1 + (b1 : ℝ) / 10000 * halfVar qB M 1) +
              ((a2 : ℝ) / 10000 * halfVar P0 M 2 + (b2 : ℝ) / 10000 * halfVar qB M 2) +
              ((c0 : ℝ) / 100000 * (1 - (M 0 0 - M 0 1) + (1 - (M 1 1 - M 1 0))) +
               (c1 : ℝ) / 100000 * (1 - (M 0 0 - M 0 2) + (1 - (M 2 2 - M 2 0))) +
               (c2 : ℝ) / 100000 * (1 - (M 1 1 - M 1 2) + (1 - (M 2 2 - M 2 1))) +
               (c3 : ℝ) / 100000 *
                 if sgn = true then 1 - (M 0 0 - M 0 1) + (1 - (M 1 1 - M 1 2)) + (1 - (M 2 2 - M 2 0))
                 else 1 - (M 0 0 - M 0 2) + (1 - (M 2 2 - M 2 1)) + (1 - (M 1 1 - M 1 0)))) +
             l1 * (1 - tq) * ((a0 : ℝ) / 10000 * halfVar P1 M 0 + (b0 : ℝ) / 10000 * halfVar qA M 0 +
              ((a1 : ℝ) / 10000 * halfVar P1 M 1 + (b1 : ℝ) / 10000 * halfVar qA M 1) +
              ((a2 : ℝ) / 10000 * halfVar P1 M 2 + (b2 : ℝ) / 10000 * halfVar qA M 2) +
              ((c0 : ℝ) / 100000 * (1 - (M 0 0 - M 0 1) + (1 - (M 1 1 - M 1 0))) +
               (c1 : ℝ) / 100000 * (1 - (M 0 0 - M 0 2) + (1 - (M 2 2 - M 2 0))) +
               (c2 : ℝ) / 100000 * (1 - (M 1 1 - M 1 2) + (1 - (M 2 2 - M 2 1))) +
               (c3 : ℝ) / 100000 *
                 if sgn = true then 1 - (M 0 0 - M 0 1) + (1 - (M 1 1 - M 1 2)) + (1 - (M 2 2 - M 2 0))
                 else 1 - (M 0 0 - M 0 2) + (1 - (M 2 2 - M 2 1)) + (1 - (M 1 1 - M 1 0)))) +
             l1 * tq * ((a0 : ℝ) / 10000 * halfVar P1 M 0 + (b0 : ℝ) / 10000 * halfVar qB M 0 +
              ((a1 : ℝ) / 10000 * halfVar P1 M 1 + (b1 : ℝ) / 10000 * halfVar qB M 1) +
              ((a2 : ℝ) / 10000 * halfVar P1 M 2 + (b2 : ℝ) / 10000 * halfVar qB M 2) +
              ((c0 : ℝ) / 100000 * (1 - (M 0 0 - M 0 1) + (1 - (M 1 1 - M 1 0))) +
               (c1 : ℝ) / 100000 * (1 - (M 0 0 - M 0 2) + (1 - (M 2 2 - M 2 0))) +
               (c2 : ℝ) / 100000 * (1 - (M 1 1 - M 1 2) + (1 - (M 2 2 - M 2 1))) +
               (c3 : ℝ) / 100000 *
                 if sgn = true then 1 - (M 0 0 - M 0 1) + (1 - (M 1 1 - M 1 2)) + (1 - (M 2 2 - M 2 0))
                 else 1 - (M 0 0 - M 0 2) + (1 - (M 2 2 - M 2 1)) + (1 - (M 1 1 - M 1 0)))) +
             (1 - l0 - l1) * (1 - tq) * ((a0 : ℝ) / 10000 * halfVar P2 M 0 + (b0 : ℝ) / 10000 * halfVar qA M 0 +
              ((a1 : ℝ) / 10000 * halfVar P2 M 1 + (b1 : ℝ) / 10000 * halfVar qA M 1) +
              ((a2 : ℝ) / 10000 * halfVar P2 M 2 + (b2 : ℝ) / 10000 * halfVar qA M 2) +
              ((c0 : ℝ) / 100000 * (1 - (M 0 0 - M 0 1) + (1 - (M 1 1 - M 1 0))) +
               (c1 : ℝ) / 100000 * (1 - (M 0 0 - M 0 2) + (1 - (M 2 2 - M 2 0))) +
               (c2 : ℝ) / 100000 * (1 - (M 1 1 - M 1 2) + (1 - (M 2 2 - M 2 1))) +
               (c3 : ℝ) / 100000 *
                 if sgn = true then 1 - (M 0 0 - M 0 1) + (1 - (M 1 1 - M 1 2)) + (1 - (M 2 2 - M 2 0))
                 else 1 - (M 0 0 - M 0 2) + (1 - (M 2 2 - M 2 1)) + (1 - (M 1 1 - M 1 0)))) +
             (1 - l0 - l1) * tq * ((a0 : ℝ) / 10000 * halfVar P2 M 0 + (b0 : ℝ) / 10000 * halfVar qB M 0 +
              ((a1 : ℝ) / 10000 * halfVar P2 M 1 + (b1 : ℝ) / 10000 * halfVar qB M 1) +
              ((a2 : ℝ) / 10000 * halfVar P2 M 2 + (b2 : ℝ) / 10000 * halfVar qB M 2) +
              ((c0 : ℝ) / 100000 * (1 - (M 0 0 - M 0 1) + (1 - (M 1 1 - M 1 0))) +
               (c1 : ℝ) / 100000 * (1 - (M 0 0 - M 0 2) + (1 - (M 2 2 - M 2 0))) +
               (c2 : ℝ) / 100000 * (1 - (M 1 1 - M 1 2) + (1 - (M 2 2 - M 2 1))) +
               (c3 : ℝ) / 100000 *
                 if sgn = true then 1 - (M 0 0 - M 0 1) + (1 - (M 1 1 - M 1 2)) + (1 - (M 2 2 - M 2 0))
                 else 1 - (M 0 0 - M 0 2) + (1 - (M 2 2 - M 2 1)) + (1 - (M 1 1 - M 1 0))))) =
            ((a0 : ℝ) / 10000 * halfVar (fun i => l0 * P0 i + l1 * P1 i + (1 - l0 - l1) * P2 i) M 0 -
              (a0 : ℝ) / 10000 * (l0 * halfVar P0 M 0 + l1 * halfVar P1 M 0 + (1 - l0 - l1) * halfVar P2 M 0)) +
            ((a1 : ℝ) / 10000 * halfVar (fun i => l0 * P0 i + l1 * P1 i + (1 - l0 - l1) * P2 i) M 1 -
              (a1 : ℝ) / 10000 * (l0 * halfVar P0 M 1 + l1 * halfVar P1 M 1 + (1 - l0 - l1) * halfVar P2 M 1)) +
            ((a2 : ℝ) / 10000 * halfVar (fun i => l0 * P0 i + l1 * P1 i + (1 - l0 - l1) * P2 i) M 2 -
              (a2 : ℝ) / 10000 * (l0 * halfVar P0 M 2 + l1 * halfVar P1 M 2 + (1 - l0 - l1) * halfVar P2 M 2)) +
            ((b0 : ℝ) / 10000 * halfVar (fun i => (1 - tq) * qA i + tq * qB i) M 0 -
              (b0 : ℝ) / 10000 * ((1 - tq) * halfVar qA M 0 + tq * halfVar qB M 0)) +
            ((b1 : ℝ) / 10000 * halfVar (fun i => (1 - tq) * qA i + tq * qB i) M 1 -
              (b1 : ℝ) / 10000 * ((1 - tq) * halfVar qA M 1 + tq * halfVar qB M 1)) +
            ((b2 : ℝ) / 10000 * halfVar (fun i => (1 - tq) * qA i + tq * qB i) M 2 -
              (b2 : ℝ) / 10000 * ((1 - tq) * halfVar qA M 2 + tq * halfVar qB M 2)) := by ring
        linarith only [hdiff, m0, m1, m2, n0, n1, n2]
      have hw00 := mul_le_mul_of_nonneg_left hv00 (mul_nonneg hl0 (sub_nonneg.mpr htq1))
      have hw01 := mul_le_mul_of_nonneg_left hv01 (mul_nonneg hl0 htq0)
      have hw10 := mul_le_mul_of_nonneg_left hv10 (mul_nonneg hl1 (sub_nonneg.mpr htq1))
      have hw11 := mul_le_mul_of_nonneg_left hv11 (mul_nonneg hl1 htq0)
      have hw20 := mul_le_mul_of_nonneg_left hv20 (mul_nonneg hl2 (sub_nonneg.mpr htq1))
      have hw21 := mul_le_mul_of_nonneg_left hv21 (mul_nonneg hl2 htq0)
      have hsum_hw :
          l0 * (1 - tq) * (5431 / 50000 : ℝ) + l0 * tq * (5431 / 50000) +
          l1 * (1 - tq) * (5431 / 50000) + l1 * tq * (5431 / 50000) +
          l2 * (1 - tq) * (5431 / 50000) + l2 * tq * (5431 / 50000) = 5431 / 50000 := by
        linear_combination (5431 / 50000 : ℝ) * hlsum
      linarith only [hconv_sum, hw00, hw01, hw10, hw11, hw20, hw21, hsum_hw]
    by_contra hboth
    push Not at hboth
    have hdp_back : checkDualParams a0 a1 a2 b0 b1 b2 c0 c1 c2 c3 = true := by
      simp only [checkDualParams, Bool.and_eq_true, decide_eq_true_eq]; exact hpar
    have hle := dualLagrangian_le_max (sgn := sgn) (T := max (max (halfVar ![p0, p1, 1 - p0 - p1] M 0)
      (max (halfVar ![p0, p1, 1 - p0 - p1] M 1) (halfVar ![p0, p1, 1 - p0 - p1] M 2)))
      (max (halfVar (qSliceReal r (cANum r) s) M 0)
      (max (halfVar (qSliceReal r (cANum r) s) M 1) (halfVar (qSliceReal r (cANum r) s) M 2))))
      hg hdp_back
      (fun j => by match j with
        | 0 => exact le_trans (le_max_left _ _) (le_max_left _ _)
        | 1 => exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
        | 2 => exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
      (fun j => by match j with
        | 0 => exact le_trans (le_max_left _ _) (le_max_right _ _)
        | 1 => exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
        | 2 => exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
    have hlt_max :
        max (max (halfVar ![p0, p1, 1 - p0 - p1] M 0)
          (max (halfVar ![p0, p1, 1 - p0 - p1] M 1) (halfVar ![p0, p1, 1 - p0 - p1] M 2)))
          (max (halfVar (qSliceReal r (cANum r) s) M 0)
          (max (halfVar (qSliceReal r (cANum r) s) M 1) (halfVar (qSliceReal r (cANum r) s) M 2))) <
        5431 / 50000 :=
      max_lt (max_lt (hboth.1 0) (max_lt (hboth.1 1) (hboth.1 2)))
        (max_lt (hboth.2 0) (max_lt (hboth.2 1) (hboth.2 2)))
    linarith

/-- Concrete cutoff vectors `c_B1 = (37/100, 44/100, 19/100)` and `c_A = (19/50, 19/50, 6/25)`. -/
def cB1Vec : Fin 3 → ℝ := ![37 / 100, 44 / 100, 19 / 100]
def cAVec : Fin 3 → ℝ := ![19 / 50, 19 / 50, 6 / 25]

set_option maxHeartbeats 1200000 in
/-- **Theorem 9, Part B (Universal 3-Instance Floor `≥ 5431/50000 > 543/5000`):**
For EVERY general 8-parameter unit-gap `3 × 3` matrix `M`, at least one of:
- `S_1(5/12)`,
- `S_1(c_B1 ∘ e)` for some permutation `e : Fin 3 ≃ Fin 3`, or
- `S_1(c_A ∘ e)` for some permutation `e : Fin 3 ≃ Fin 3`,
guarantees `∃ j, 5431 / 50000 ≤ halfVar q M j` for ALL `q` in that cutoff set! -/
theorem theorem9B_universal_3inst_floor {M : Fin 3 → Fin 3 → ℝ} (hg : UnitGap M) :
    (∀ p : Fin 3 → ℝ, InS1Cut (5 / 12) p → ∃ j : Fin 3, (5431 : ℝ) / 50000 ≤ halfVar p M j) ∨
    (∃ e : Fin 3 ≃ Fin 3, ∀ q : Fin 3 → ℝ, InS1Vec (cB1Vec ∘ e) q →
      ∃ j : Fin 3, (5431 : ℝ) / 50000 ≤ halfVar q M j) ∨
    (∃ e : Fin 3 ≃ Fin 3, ∀ q : Fin 3 → ℝ, InS1Vec (cAVec ∘ e) q →
      ∃ j : Fin 3, (5431 : ℝ) / 50000 ≤ halfVar q M j) := by
  by_cases h512 : ∀ p : Fin 3 → ℝ, InS1Cut (5 / 12) p →
      ∃ j : Fin 3, (5431 : ℝ) / 50000 ≤ halfVar p M j
  · exact Or.inl h512
  push Not at h512
  obtain ⟨p0, hp0, hlt0⟩ := h512
  let e : Fin 3 ≃ Fin 3 := Tuple.sortDesc p0
  let p : Fin 3 → ℝ := p0 ∘ e
  let M' : Fin 3 → Fin 3 → ℝ := fun i j => M (e i) (e j)
  have ho : Antitone p := Tuple.antitone_sortDesc p0
  have hp : InS1Cut (5 / 12) p := by
    refine ⟨⟨fun i => hp0.1.1 (e i), (e.sum_comp p0).trans hp0.1.2⟩, ?_⟩
    rcases hp0.2 with hall | ⟨i, hi⟩
    · exact Or.inl fun k => hall (e k)
    · exact Or.inr ⟨e.symm i, by simp [p, hi]⟩
  have hg' : UnitGap M' := fun i k hik => hg _ _ (e.injective.ne hik)
  have hlt : ∀ j : Fin 3, halfVar p M' j < 5431 / 50000 := by
    intro j
    have heq : halfVar p M' j = halfVar p0 M (e j) := by
      unfold halfVar column; congr 1
      simp only [p, M', Function.comp_apply]
      rw [e.sum_comp (fun i => p0 i * M i (e j))]
      exact e.sum_comp (fun i => p0 i * (M i (e j) - ∑ k, p0 k * M k (e j)) ^ 2)
    rw [heq]; exact hlt0 (e j)
  have hsum : p 0 + p 1 + p 2 = 1 := by simpa [Fin.sum_univ_three] using hp.1.2
  have h01 : p 1 ≤ p 0 := ho (by decide)
  have h12 : p 2 ≤ p 1 := ho (by decide)
  have hQ_eq : moment p = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by simp [moment, Fin.sum_univ_three]
  have hC_eq : (∑ i : Fin 3, p i ^ 3) = p 0 ^ 3 + p 1 ^ 3 + p 2 ^ 3 := by simp [Fin.sum_univ_three]
  -- Exact localization of p into either Case B1 (p 1 = 5/12, p 0 ∈ [5/12, 89/200])
  -- or Case A (p 0 ∈ [203/500, 5/12], p 1 ∈ [9/25, p 0])!
  by_cases hA : p 0 ≤ 5 / 12
  · -- Case A localization
    have hQ_le : moment p ≤ 1 - p 0 := by
      rw [hQ_eq]
      let w := ((3 * p 0 - 1) / 2) ^ 2 - (p 1 - (1 - p 0) / 2) ^ 2
      have hw0 : 0 ≤ w := by
        dsimp only [w]
        have h1 : 0 ≤ p 1 - (1 - p 0) / 2 := by linarith
        have h2 : p 1 - (1 - p 0) / 2 ≤ (3 * p 0 - 1) / 2 := by linarith
        nlinarith only [h1, h2]
      have hid : 1 - p 0 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) = 3 * p 0 * (1 - 2 * p 0) + 2 * w := by
        have hp2e : p 2 = 1 - p 0 - p 1 := by linarith
        dsimp only [w]; rw [hp2e]; ring
      nlinarith only [hid, hw0, hA, hp.1.1 0]
    obtain ⟨j0, hj0⟩ := halfVar_ge_centered_of_no_bad hp.1.1 hp.1.2 hg'
      (k3_nobad_of_antitone hp.1.2 ho hQ_le)
    have hH_lt : (moment p - 2 * (∑ i, p i ^ 3) + moment p ^ 2) / 2 < 5431 / 50000 :=
      lt_of_le_of_lt hj0 (hlt j0)
    rw [hQ_eq, hC_eq] at hH_lt
    have hid := k3_caseA_identity (p 0) (p 1) (p 2) hsum
    dsimp only at hid
    let w := ((3 * p 0 - 1) / 2) ^ 2 - (p 1 - (1 - p 0) / 2) ^ 2
    have hw0 : 0 ≤ w := by
      dsimp only [w]
      have h1 : 0 ≤ p 1 - (1 - p 0) / 2 := by linarith
      have h2 : p 1 - (1 - p 0) / 2 ≤ (3 * p 0 - 1) / 2 := by linarith
      nlinarith only [h1, h2]
    have hp0_lo : 203 / 500 ≤ p 0 := by
      by_contra hlt_p0
      push Not at hlt_p0
      -- bdry(z) = (5-z)^2*((z-1)^2-6)/1152 is decreasing on z ∈ [4, 5],
      -- and at z = 12*(203/500) = 609/125, 125/1152 + bdry > 5431/50000!
      have hz_lo : 4 ≤ 12 * p 0 := by linarith
      have hz_hi : 12 * p 0 < 609 / 125 := by linarith
      have hbdry_ge : (5 - 609 / 125 : ℝ) ^ 2 * ((609 / 125 - 1) ^ 2 - 6) / 1152 ≤
          (12 * p 0 - 5) ^ 2 * ((12 * p 0 - 1) ^ 2 - 6) / 1152 := by
        -- Difference factors with (609/125 - 12*p0) > 0!
        let z := 12 * p 0
        have hz1 : 4 ≤ z := hz_lo
        have hz2 : z ≤ 609 / 125 := hz_hi.le
        -- f(z) - f(c) = (c - z) * g(z) where g(z) ≥ 0 on [4, 609/125]
        have hdiff :
            (z - 5) ^ 2 * ((z - 1) ^ 2 - 6) - (609 / 125 - 5 : ℝ) ^ 2 * ((609 / 125 - 1) ^ 2 - 6) =
            (609 / 125 - z) *
              (-(z - 4) ^ 3 - (609 / 125) * (z - 4) ^ 2 + (58619 / 15625) * (z - 4) + 6389471 / 1953125) := by
          ring
        have ht0 : 0 ≤ z - 4 := by linarith
        have ht1 : z - 4 ≤ 109 / 125 := by linarith
        have hg_pos : 0 ≤ -(z - 4) ^ 3 - (609 / 125) * (z - 4) ^ 2 +
            (58619 / 15625) * (z - 4) + 6389471 / 1953125 := by
          have hcub : (z - 4) ^ 3 ≤ (109 / 125) * (z - 4) ^ 2 := by nlinarith only [ht0, ht1, sq_nonneg (z - 4)]
          have hsq : (z - 4) ^ 2 ≤ (109 / 125) * (z - 4) := by nlinarith only [ht0, ht1]
          linarith only [ht0, ht1, hcub, hsq]
        have hmul := mul_nonneg (show 0 ≤ 609 / 125 - z by linarith) hg_pos
        dsimp only [z] at hdiff hmul
        linarith
      have hterm2 : 0 ≤ p 0 * (5 - 12 * p 0) * w :=
        mul_nonneg (mul_nonneg (hp.1.1 0) (by linarith)) hw0
      dsimp only [w] at hterm2
      have hnum : (5431 : ℝ) / 50000 < 125 / 1152 + (5 - 609 / 125) ^ 2 * ((609 / 125 - 1) ^ 2 - 6) / 1152 := by
        norm_num
      linarith [sq_nonneg (((3 * p 0 - 1) / 2) ^ 2 - (p 1 - (1 - p 0) / 2) ^ 2)]
    have hp1_lo : 9 / 25 ≤ p 1 := by
      by_contra hlt_p1
      push Not at hlt_p1
      have hw_eq : w = (p 0 - p 1) * (2 * p 0 + p 1 - 1) := by dsimp only [w]; ring
      have hw_ge : 989 / 125000 ≤ w := by
        -- w(p0, p1) - w(203/500, 9/25) = (p0 - 203/500)*(2*p0 + 203/250 - p1 - 1) + (9/25 - p1)*(p1 + 9/25 + 203/500 - 1)
        --Wait: direct factorization!
        have hdiff : (p 0 - p 1) * (2 * p 0 + p 1 - 1) - 989 / 125000 =
            (p 0 - 203 / 500) * (2 * (p 0 + 203 / 500) - p 1 - 1) +
            (9 / 25 - p 1) * (203 / 500 + p 1 + 9 / 25 - 1) := by ring
        have h1 : 0 ≤ 2 * (p 0 + 203 / 500) - p 1 - 1 := by linarith
        have h2 : 0 ≤ 203 / 500 + p 1 + 9 / 25 - 1 := by linarith
        have hm1 := mul_nonneg (show 0 ≤ p 0 - 203 / 500 by linarith) h1
        have hm2 := mul_nonneg (show 0 ≤ 9 / 25 - p 1 by linarith) h2
        linarith
      have hterm1 : 0 ≤ (12 * p 0 - 5) ^ 2 * ((12 * p 0 - 1) ^ 2 - 6) / 1152 := by
        have h3 : (3 : ℝ) ≤ (12 * p 0 - 1) ^ 2 - 6 := by nlinarith only [hp0_lo]
        have : 0 ≤ (12 * p 0 - 5) ^ 2 * ((12 * p 0 - 1) ^ 2 - 6) :=
          mul_nonneg (sq_nonneg _) (by linarith)
        linarith
      have hterm2 : 0 ≤ p 0 * (5 - 12 * p 0) * w :=
        mul_nonneg (mul_nonneg (hp.1.1 0) (by linarith)) hw0
      have h2w2 : (5431 : ℝ) / 50000 < 125 / 1152 + 2 * w ^ 2 := by nlinarith only [hw_ge]
      dsimp only [w] at hterm2 h2w2
      linarith
    -- Now (p 0, p 1) lies in micro-trapezoid T_A = triA0 ∪ triA1!
    have hInTA : InPTri triA0 (p 0) (p 1) ∨ InPTri triA1 (p 0) (p 1) := by
      -- Diagonal of trapezoid from (203/500, 203/500) to (5/12, 9/25):
      -- (p0 - 203/500)/(5/12 - 203/500) + (p1 - 9/25)/(203/500 - 9/25) vs 1
      let α := (p 0 - 203 / 500) / (5 / 12 - 203 / 500)
      let β := (p 1 - 9 / 25) / (203 / 500 - 9 / 25)
      -- Wait: triA0 = [(203/500, 203/500), (5/12, 5/12), (5/12, 9/25)]
      --       triA1 = [(203/500, 203/500), (5/12, 9/25), (203/500, 9/25)]
      -- Split along line joining (203/500, 203/500) and (5/12, 9/25):
      --   l_diag(p0, p1) := (5/12 - 203/500) * (p1 - 9/25) + (203/500 - 9/25) * (p0 - 5/12)
      --   = (2/187.5) * (p1 - 9/25) + (23/500) * (p0 - 5/12)
      by_cases hdiag : (5 / 12 - 203 / 500 : ℝ) * (p 1 - 9 / 25) + (203 / 500 - 9 / 25) * (p 0 - 5 / 12) ≥ 0
      · left
        -- Inside triA0: l0 = (5/12 - p0) / (5/12 - 203/500), l2 = (p0 - p1) / (5/12 - 9/25)... wait:
        -- Vertices: V0 = (203/500, 203/500), V1 = (5/12, 5/12), V2 = (5/12, 9/25).
        -- x = l0*(203/500) + (l1 + l2)*(5/12) = 5/12 - l0*(5/12 - 203/500) ⇒ l0 = (5/12 - p0)/(5/12 - 203/500)
        -- x - y = l2*(5/12 - 9/25) ⇒ l2 = (p0 - p1)/(5/12 - 9/25)
        -- l1 = 1 - l0 - l2 ≥ 0 ⇔ hdiag ≥ 0!
        let l0 := (5 / 12 - p 0) / (5 / 12 - 203 / 500)
        let l2 := (p 0 - p 1) / (5 / 12 - 9 / 25)
        let l1 := 1 - l0 - l2
        refine ⟨by norm_num [triA0], l0, l1, l2, div_nonneg (by linarith) (by norm_num), ?_,
          div_nonneg (by linarith) (by norm_num), by ring, ?_, ?_⟩
        · dsimp only [l1, l0, l2]; norm_num at hdiag ⊢; linarith only [hdiag]
        · simp only [triA0]; dsimp only [l0, l1, l2]; norm_num; ring
        · simp only [triA0]; dsimp only [l0, l1, l2]; norm_num; ring
      · right
        push Not at hdiag
        -- Inside triA1: V0 = (203/500, 203/500), V1 = (5/12, 9/25), V2 = (203/500, 9/25)
        -- x = (l0 + l2)*(203/500) + l1*(5/12) ⇒ l1 = (p0 - 203/500)/(5/12 - 203/500)
        -- y = l0*(203/500) + (l1 + l2)*(9/25) ⇒ l0 = (p1 - 9/25)/(203/500 - 9/25)
        -- l2 = 1 - l0 - l1 ≥ 0 ⇔ hdiag ≤ 0!
        let l0 := (p 1 - 9 / 25) / (203 / 500 - 9 / 25)
        let l1 := (p 0 - 203 / 500) / (5 / 12 - 203 / 500)
        let l2 := 1 - l0 - l1
        refine ⟨by norm_num [triA1], l0, l1, l2, div_nonneg (by linarith) (by norm_num),
          div_nonneg (by linarith) (by norm_num), ?_, by ring, ?_, ?_⟩
        · dsimp only [l2, l0, l1]; norm_num at hdiag ⊢; linarith only [hdiag]
        · simp only [triA1]; dsimp only [l0, l1, l2]; norm_num; ring
        · simp only [triA1]; dsimp only [l0, l1, l2]; norm_num; ring
    -- Apply kernel-verified Case A certificate (6,440 leaves) to prove M' ≥ 5431/50000 on S_1(cAVec)!
    right; right
    refine ⟨e.symm, fun q hq => ?_⟩
    let q' : Fin 3 → ℝ := q ∘ e
    have hq'_s : Simplex q' := ⟨fun i => hq.1.1 (e i), (e.sum_comp q).trans hq.1.2⟩
    have hq'_sum : q' 0 + q' 1 + q' 2 = 1 := by simpa [Fin.sum_univ_three] using hq'_s.2
    have hq'_slice : q' 0 = 19 / 50 ∨ q' 1 = 19 / 50 ∨ q' 2 = 6 / 25 := by
      rcases hq.2 with hall | ⟨i, hi⟩
      · have h0 := hall (e 0); have h1 := hall (e 1); have h2 := hall (e 2)
        simp only [Function.comp_apply, Equiv.symm_apply_apply, cAVec,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
        dsimp only [q', Function.comp_apply] at hq'_sum ⊢
        left; linarith
      · have heq : q' (e.symm i) = cAVec (e.symm i) := by simp [q', hi]
        match hidx : e.symm i with
        | 0 => rw [hidx] at heq; left; simpa [cAVec] using heq
        | 1 => rw [hidx] at heq; right; left; simpa [cAVec] using heq
        | 2 => rw [hidx] at heq; right; right; simpa [cAVec] using heq
    have hp_vec : p = ![p 0, p 1, 1 - p 0 - p 1] := by
      ext i; match i with | 0 => simp | 1 => simp | 2 => simp; linarith
    have hq'_win : ∃ j : Fin 3, (5431 : ℝ) / 50000 ≤ halfVar q' M' j := by
      have hVA0 : ValidPTri triA0 := by unfold ValidPTri triA0; norm_num
      have hVA1 : ValidPTri triA1 := by unfold ValidPTri triA1; norm_num
      rcases hq'_slice with hq0 | hq1 | hq2
      · have hq'_eq : q' = qSliceReal 0 (cANum 0) (q' 1) := by
          ext i; match i with
          | 0 => simp [qSliceReal, cANum, hq0]; norm_num
          | 1 => simp [qSliceReal]
          | 2 => simp [qSliceReal, cANum]; linarith
        rw [hq'_eq]
        rcases hInTA with hT0 | hT1
        · rcases checkATree_sound 0 rootA_0_0 triA0 0 62 100 hVA0 (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [cANum]) ok_rootA_0_0 hT0
            (by norm_num; exact hq'_s.1 1) (by norm_num; linarith [hq'_s.1 2]) hg' with hp_win | hq_win
          · rw [← hp_vec] at hp_win; obtain ⟨j, hj⟩ := hp_win; exact False.elim ((hlt j).not_ge hj)
          · exact hq_win
        · rcases checkATree_sound 0 rootA_0_1 triA1 0 62 100 hVA1 (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [cANum]) ok_rootA_0_1 hT1
            (by norm_num; exact hq'_s.1 1) (by norm_num; linarith [hq'_s.1 2]) hg' with hp_win | hq_win
          · rw [← hp_vec] at hp_win; obtain ⟨j, hj⟩ := hp_win; exact False.elim ((hlt j).not_ge hj)
          · exact hq_win
      · have hq'_eq : q' = qSliceReal 1 (cANum 1) (q' 0) := by
          ext i; match i with
          | 0 => simp [qSliceReal]
          | 1 => simp [qSliceReal, cANum, hq1]; norm_num
          | 2 => simp [qSliceReal, cANum]; linarith
        rw [hq'_eq]
        rcases hInTA with hT0 | hT1
        · rcases checkATree_sound 1 rootA_1_0 triA0 0 62 100 hVA0 (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [cANum]) ok_rootA_1_0 hT0
            (by norm_num; exact hq'_s.1 0) (by norm_num; linarith [hq'_s.1 2]) hg' with hp_win | hq_win
          · rw [← hp_vec] at hp_win; obtain ⟨j, hj⟩ := hp_win; exact False.elim ((hlt j).not_ge hj)
          · exact hq_win
        · rcases checkATree_sound 1 rootA_1_1 triA1 0 62 100 hVA1 (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [cANum]) ok_rootA_1_1 hT1
            (by norm_num; exact hq'_s.1 0) (by norm_num; linarith [hq'_s.1 2]) hg' with hp_win | hq_win
          · rw [← hp_vec] at hp_win; obtain ⟨j, hj⟩ := hp_win; exact False.elim ((hlt j).not_ge hj)
          · exact hq_win
      · have hq'_eq : q' = qSliceReal 2 (cANum 2) (q' 0) := by
          ext i; match i with
          | 0 => simp [qSliceReal]
          | 1 => simp [qSliceReal, cANum]; linarith
          | 2 => simp [qSliceReal, cANum, hq2]; norm_num
        rw [hq'_eq]
        rcases hInTA with hT0 | hT1
        · rcases checkATree_sound 2 rootA_2_0 triA0 0 76 100 hVA0 (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [cANum]) ok_rootA_2_0 hT0
            (by norm_num; exact hq'_s.1 0) (by norm_num; linarith [hq'_s.1 1]) hg' with hp_win | hq_win
          · rw [← hp_vec] at hp_win; obtain ⟨j, hj⟩ := hp_win; exact False.elim ((hlt j).not_ge hj)
          · exact hq_win
        · rcases checkATree_sound 2 rootA_2_1 triA1 0 76 100 hVA1 (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num [cANum]) ok_rootA_2_1 hT1
            (by norm_num; exact hq'_s.1 0) (by norm_num; linarith [hq'_s.1 1]) hg' with hp_win | hq_win
          · rw [← hp_vec] at hp_win; obtain ⟨j, hj⟩ := hp_win; exact False.elim ((hlt j).not_ge hj)
          · exact hq_win
    exact exists_halfVar_perm e hq'_win
  · -- Case B: p 0 > 5/12 ⇒ p 1 = 5/12; rule out B2 (p 0 ≥ 23/50) and localize to p 0 ∈ [5/12, 89/200]
    push Not at hA
    have hp1_eq : p 1 = 5 / 12 := by
      rcases hp.2 with hall | ⟨i, hi⟩
      · exact False.elim (hA.not_ge (hall 0))
      · match i with
        | 0 => linarith
        | 1 => exact hi
        | 2 => linarith
    have hp0_lt_23_50 : p 0 < 23 / 50 := by
      by_contra hge; push Not at hge
      obtain ⟨j, hj⟩ := halfVar_two_row_cauchy hp.1.1 hg' (show (0 : Fin 3) ≠ 1 by decide) (by linarith)
      have hbad : (5431 : ℝ) / 50000 ≤ p 0 * p 1 / (2 * (p 0 + p 1)) := by
        rw [hp1_eq, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      exact (hlt j).not_ge (hbad.trans hj)
    have hQ_le : moment p ≤ 1 - p 0 := by
      rw [hQ_eq, hp1_eq, show p 2 = 7 / 12 - p 0 by linarith]
      nlinarith only [hA, hp0_lt_23_50]
    obtain ⟨j0, hj0⟩ := halfVar_ge_centered_of_no_bad hp.1.1 hp.1.2 hg'
      (k3_nobad_of_antitone hp.1.2 ho hQ_le)
    have hH_lt : (moment p - 2 * (∑ i, p i ^ 3) + moment p ^ 2) / 2 < 5431 / 50000 :=
      lt_of_le_of_lt hj0 (hlt j0)
    rw [hQ_eq, hC_eq, hp1_eq] at hH_lt
    have hid := k3_caseB1_identity (p 0) (p 2) (by linarith)
    dsimp only at hid
    have hp0_hi : p 0 ≤ 89 / 200 := by
      by_contra hgt; push Not at hgt
      have hmono : (6 * (89 / 200 : ℝ) - 1) ^ 2 * (12 * (89 / 200) - 5) ^ 2 ≤
          (6 * p 0 - 1) ^ 2 * (12 * p 0 - 5) ^ 2 := by
        have h1 : (6 * (89 / 200 : ℝ) - 1) ^ 2 ≤ (6 * p 0 - 1) ^ 2 := by nlinarith only [hgt]
        have h2 : (12 * (89 / 200 : ℝ) - 5) ^ 2 ≤ (12 * p 0 - 5) ^ 2 := by nlinarith only [hgt]
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
    -- Apply kernel-verified Case B1 certificate (968 leaves) to prove M' ≥ 5431/50000 on S_1(cB1Vec)!
    right; left
    refine ⟨e.symm, fun q hq => ?_⟩
    let q' : Fin 3 → ℝ := q ∘ e
    have hq'_s : Simplex q' := ⟨fun i => hq.1.1 (e i), (e.sum_comp q).trans hq.1.2⟩
    have hq'_sum : q' 0 + q' 1 + q' 2 = 1 := by simpa [Fin.sum_univ_three] using hq'_s.2
    have hq'_slice : q' 0 = 37 / 100 ∨ q' 1 = 44 / 100 ∨ q' 2 = 19 / 100 := by
      rcases hq.2 with hall | ⟨i, hi⟩
      · have h0 := hall (e 0); have h1 := hall (e 1); have h2 := hall (e 2)
        simp only [Function.comp_apply, Equiv.symm_apply_apply, cB1Vec,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
        dsimp only [q', Function.comp_apply] at hq'_sum ⊢
        left; linarith
      · have heq : q' (e.symm i) = cB1Vec (e.symm i) := by simp [q', hi]
        match hidx : e.symm i with
        | 0 => rw [hidx] at heq; left; simpa [cB1Vec] using heq
        | 1 => rw [hidx] at heq; right; left; simpa [cB1Vec] using heq
        | 2 => rw [hidx] at heq; right; right; simpa [cB1Vec] using heq
    have hp_vec : p = ![p 0, 5 / 12, 7 / 12 - p 0] := by
      ext i; match i with | 0 => simp | 1 => simp [hp1_eq] | 2 => simp; linarith
    have hq'_win : ∃ j : Fin 3, (5431 : ℝ) / 50000 ≤ halfVar q' M' j := by
      rcases hq'_slice with hq0 | hq1 | hq2
      · have hq'_eq : q' = qSliceReal 0 (cB1Num 0) (q' 1) := by
          ext i; match i with
          | 0 => simp [qSliceReal, cB1Num, hq0]
          | 1 => simp [qSliceReal]
          | 2 => simp [qSliceReal, cB1Num]; linarith
        rw [hq'_eq]
        rcases checkB1Tree_sound 0 rootB1_0 250 267 600 0 63 100
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [cB1Num])
          ok_rootB1_0 (by norm_num; exact hA.le) (by norm_num; exact hp0_hi)
          (by norm_num; exact hq'_s.1 1) (by norm_num; linarith [hq'_s.1 2]) hg' with hp_win | hq_win
        · rw [← hp_vec] at hp_win; obtain ⟨j, hj⟩ := hp_win; exact False.elim ((hlt j).not_ge hj)
        · exact hq_win
      · have hq'_eq : q' = qSliceReal 1 (cB1Num 1) (q' 0) := by
          ext i; match i with
          | 0 => simp [qSliceReal]
          | 1 => simp [qSliceReal, cB1Num, hq1]
          | 2 => simp [qSliceReal, cB1Num]; linarith
        rw [hq'_eq]
        rcases checkB1Tree_sound 1 rootB1_1 250 267 600 0 56 100
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [cB1Num])
          ok_rootB1_1 (by norm_num; exact hA.le) (by norm_num; exact hp0_hi)
          (by norm_num; exact hq'_s.1 0) (by norm_num; linarith [hq'_s.1 2]) hg' with hp_win | hq_win
        · rw [← hp_vec] at hp_win; obtain ⟨j, hj⟩ := hp_win; exact False.elim ((hlt j).not_ge hj)
        · exact hq_win
      · have hq'_eq : q' = qSliceReal 2 (cB1Num 2) (q' 0) := by
          ext i; match i with
          | 0 => simp [qSliceReal]
          | 1 => simp [qSliceReal, cB1Num]; linarith
          | 2 => simp [qSliceReal, cB1Num, hq2]
        rw [hq'_eq]
        rcases checkB1Tree_sound 2 rootB1_2 250 267 600 0 81 100
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [cB1Num])
          ok_rootB1_2 (by norm_num; exact hA.le) (by norm_num; exact hp0_hi)
          (by norm_num; exact hq'_s.1 0) (by norm_num; linarith [hq'_s.1 1]) hg' with hp_win | hq_win
        · rw [← hp_vec] at hp_win; obtain ⟨j, hj⟩ := hp_win; exact False.elim ((hlt j).not_ge hj)
        · exact hq_win
    exact exists_halfVar_perm e hq'_win

/-- **Four-tier strict separation chain (Theorems 3, 6, 7, 8, 9):**
`125/1152 < 543/5000 < 5431/50000 < (13√13 - 46)/8 < 7/64 < 1/9`. -/
theorem four_tier_separation_chain :
    (125 : ℝ) / 1152 < 543 / 5000 ∧
    (543 : ℝ) / 5000 < 5431 / 50000 ∧
    (5431 : ℝ) / 50000 < Theorem2.BSharp ∧
    Theorem2.BSharp < 7 / 64 ∧
    (7 : ℝ) / 64 < benchmark 3 := by
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Theorem2.sqrt13_sq
  have hpos13 : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg 13
  refine ⟨by norm_num, by norm_num, ?_, Theorem2.BSharp_lt_7_64, Theorem1.rate_lt_benchmark3⟩
  unfold Theorem2.BSharp
  nlinarith

end Theorem9

end GaussianBAI
