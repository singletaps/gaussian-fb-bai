module

public import GaussianBAI.Defs
public import GaussianBAI.K4.IntDual

@[expose] public section
namespace GaussianBAI

namespace K4

open scoped BigOperators
open Finset

/-!
# K = 4 Adaptive Two-Stage Core (Theorem 5: `E*(4) = 3/32`)

This module formalizes the mathematical foundation of Theorem 5:
1. The exact amortized two-stage objective `Phi4 mu p M` with `α = 11/25`,
   translation invariance, and adaptive thresholds `c1Of`, `aOf`, `InS1Adapt`.
2. **Primal-Dual Soundness (`primal_dual_sound`)**: for any column weights
   `λ ∈ Δ_4` and nonpositive off-diagonal zero-row-sum flow `F`,
   `dualLB4 lam F mu p ≤ Phi4 mu p M`, plus concavity in `p`.
3. **Perspective 3-Arm Dual Soundness (`primal_dual_persp3_sound`)** for Tail B2
   (`d3 ≥ 5/2`, `p 3 ≤ 1/5`), plus joint concavity in `p` (via Cauchy-Schwarz
   perspective inequality) and affineness in `(h, d2)`.
4. **3D Box Quadratic Hessian Lower Bound (`box3_quad_lower`)**: exact corner-min
   minus positive-diagonal-Hessian penalty bound on `[h0, h1] × [d20, d21] × [d30, d31]`.
5. **Coupled 3-Regime Polytope Tiling (`coupled_3regime_tiling`)**: exact convex
   decomposition of `{p ∈ Δ_4 | p 0 ≤ c1, p 1, p 2, p 3 ≤ a}` into:
   - Regime 1 (`a ≤ 1/3`): 1 tetrahedron (`pieceR1`),
   - Regime 2 (`a ≥ 1/3 ∧ c1 + 2a ≤ 1`): 1 triangular prism (`pieceR2`),
   - Regime 3 (`c1 + 2a ≥ 1`): 5 triangular prisms (`pieceR3_0`..`pieceR3_4`).
6. **Pure-Integer Dual Unpacker and Checkers** (`checkB2PerspInt`,
   `checkSliceLinearInt`, `checkCoupledModeInt`) proved sound against `Phi4`,
   shared by both kernel `decide` (Part 3 Tail B2) and the compiled Lean 4
   certificate replayer `k4_replay` (Parts 6–7).
-/

/-- Maximum of four real numbers. -/
noncomputable def max4 (a b c d : ℝ) : ℝ := max (max a b) (max c d)

lemma le_max4_fin (f : Fin 4 → ℝ) (j : Fin 4) :
    f j ≤ max4 (f 0) (f 1) (f 2) (f 3) := by
  unfold max4
  match j with
  | 0 => exact le_trans (le_max_left _ _) (le_max_left _ _)
  | 1 => exact le_trans (le_max_right _ _) (le_max_left _ _)
  | 2 => exact le_trans (le_max_left _ _) (le_max_right _ _)
  | 3 => exact le_trans (le_max_right _ _) (le_max_right _ _)

lemma weighted_le_max4 {lam f : Fin 4 → ℝ} (hlam : Simplex lam) :
    (∑ j : Fin 4, lam j * f j) ≤ max4 (f 0) (f 1) (f 2) (f 3) := by
  let m := max4 (f 0) (f 1) (f 2) (f 3)
  calc
    ∑ j : Fin 4, lam j * f j ≤ ∑ j : Fin 4, lam j * m :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_max4_fin f j) (hlam.1 j)
    _ = (∑ j : Fin 4, lam j) * m := by rw [sum_mul]
    _ = m := by rw [hlam.2, one_mul]

/-- The exact amortized two-stage functional `Φ_{11/25}(μ, p, M)` from Eq. (K4). -/
noncomputable def Phi4 (mu p : Fin 4 → ℝ) (M : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (11 / 200 : ℝ) * (∑ i : Fin 4, p i * ∑ j : Fin 4, (M i j - mu j) ^ 2) +
  (14 / 25 : ℝ) * max4 (halfVar p M 0) (halfVar p M 1) (halfVar p M 2) (halfVar p M 3)

/-- Translation invariance of `Phi4`: shifting both `M` and `mu` by any constant `s` preserves `Phi4`. -/
lemma Phi4_shift (mu p : Fin 4 → ℝ) (M : Fin 4 → Fin 4 → ℝ) (s : ℝ) (hp : Simplex p) :
    Phi4 (fun j => mu j - s) p (fun i j => M i j - s) = Phi4 mu p M := by
  unfold Phi4
  have h1 : ∀ i j : Fin 4, (M i j - s - (mu j - s)) ^ 2 = (M i j - mu j) ^ 2 := fun i j => by ring
  have h2 : ∀ j : Fin 4, halfVar p (fun i k => M i k - s) j = halfVar p M j := by
    intro j
    have := halfVar_shift_col (p := p) (M := M) hp.2 j (-s)
    simpa [sub_eq_add_neg] using this
  simp only [h1, h2]

/-- Canonical gap-parameterized mean vector `μ(h, d2, d3) = (h + d2 + d3, d2 + d3, d3, 0)`. -/
def muOfGaps (h d2 d3 : ℝ) : Fin 4 → ℝ := ![h + d2 + d3, d2 + d3, d3, 0]

/-- Adaptive threshold for the empirical-best arm: `c₁(μ) = min(1/4 + (11/25)(d2 + d3/2), 11/25)`. -/
noncomputable def c1Of (d2 d3 : ℝ) : ℝ := min (1 / 4 + 11 / 25 * (d2 + d3 / 2)) (11 / 25)

/-- Adaptive threshold for the remaining three arms: `a(μ) = min(1/4 + (13/25)(h + d2 + d3/2), 11/25)`. -/
noncomputable def aOf (h d2 d3 : ℝ) : ℝ := min (1 / 4 + 13 / 25 * (h + d2 + d3 / 2)) (11 / 25)

/-- Adaptive `S_1(c(μ))` set for `K = 4`: either all `p_i ≤ c_i(μ)` (interior),
or at least one coordinate saturates its threshold `p_i = c_i(μ)` (Slices 0–3). -/
def InS1Adapt (h d2 d3 : ℝ) (p : Fin 4 → ℝ) : Prop :=
  Simplex p ∧
    ((p 0 ≤ c1Of d2 d3 ∧ p 1 ≤ aOf h d2 d3 ∧ p 2 ≤ aOf h d2 d3 ∧ p 3 ≤ aOf h d2 d3) ∨
      p 0 = c1Of d2 d3 ∨ p 1 = aOf h d2 d3 ∨ p 2 = aOf h d2 d3 ∨ p 3 = aOf h d2 d3)

lemma c1Of_bounds {d2 d3 : ℝ} (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) :
    1 / 4 ≤ c1Of d2 d3 ∧ c1Of d2 d3 ≤ 11 / 25 := by
  unfold c1Of
  exact ⟨le_min (by linarith) (by norm_num), min_le_right _ _⟩

lemma aOf_bounds {h d2 d3 : ℝ} (hh : 0 ≤ h) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) :
    1 / 4 ≤ aOf h d2 d3 ∧ aOf h d2 d3 ≤ 11 / 25 := by
  unfold aOf
  exact ⟨le_min (by linarith) (by norm_num), min_le_right _ _⟩

lemma c1Of_le_aOf {h d2 d3 : ℝ} (hh : 0 ≤ h) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) :
    c1Of d2 d3 ≤ aOf h d2 d3 := by
  unfold c1Of aOf
  exact min_le_min (by linarith) le_rfl

/-! ### Part 1: Exact 4-Arm Primal-Dual Soundness -/

/-- Dual effective column weight `W_j = α/4 + (1 - α) λ_j = 11/100 + (14/25) λ_j`. -/
noncomputable def dualW {K : ℕ} (lam : Fin K → ℝ) (j : Fin K) : ℝ :=
  11 / 100 + 14 / 25 * lam j

lemma dualW_ge {K : ℕ} {lam : Fin K → ℝ} (hlam : ∀ j, 0 ≤ lam j) (j : Fin K) :
    11 / 100 ≤ dualW lam j := by
  unfold dualW; linarith [hlam j]

lemma dualW_pos {K : ℕ} {lam : Fin K → ℝ} (hlam : ∀ j, 0 ≤ lam j) (j : Fin K) :
    0 < dualW lam j := by
  linarith [dualW_ge hlam j]

/-- Dual quadratic penalty coefficient `q_j = 2/α - 1/(2 W_j) = 50/11 - 1/(2 W_j) ≥ 0`. -/
noncomputable def dualQ {K : ℕ} (lam : Fin K → ℝ) (j : Fin K) : ℝ :=
  50 / 11 - 1 / (2 * dualW lam j)

lemma dualQ_nonneg {K : ℕ} {lam : Fin K → ℝ} (hlam : ∀ j, 0 ≤ lam j) (j : Fin K) :
    0 ≤ dualQ lam j := by
  unfold dualQ
  have hW : 11 / 100 ≤ dualW lam j := dualW_ge hlam j
  have hWpos : 0 < dualW lam j := by linarith
  have hdiv : 1 / (2 * dualW lam j) ≤ 50 / 11 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- Dual linear row coefficient `c_i = F_{ii} - (1/2) ∑_j F_{ij}^2 / W_j`. -/
noncomputable def dualC {K : ℕ} (lam : Fin K → ℝ) (F : Fin K → Fin K → ℝ) (i : Fin K) : ℝ :=
  F i i - (1 / 2) * ∑ j : Fin K, F i j ^ 2 / dualW lam j

/-- Dual lower bound functional `L(λ, F; μ, p)`. -/
noncomputable def dualLB4 (lam : Fin 4 → ℝ) (F : Fin 4 → Fin 4 → ℝ) (mu p : Fin 4 → ℝ) : ℝ :=
  (∑ i : Fin 4, p i * dualC lam F i) -
  (∑ j : Fin 4, (∑ i : Fin 4, p i * F i j) * mu j) -
  (∑ j : Fin 4, dualQ lam j * (∑ i : Fin 4, p i * F i j) ^ 2)

/-- **Core 4-Arm Primal-Dual Soundness Theorem:**
For EVERY simplex `p`, unit-gap matrix `M`, column weights `λ ∈ Δ_4`, and
nonpositive off-diagonal zero-row-sum flow `F`, `dualLB4 lam F mu p ≤ Phi4 mu p M`. -/
theorem primal_dual_sound {mu p lam : Fin 4 → ℝ} {M F : Fin 4 → Fin 4 → ℝ}
    (hp : Simplex p) (hg : UnitGap M) (hlam : Simplex lam)
    (hFoff : ∀ i j : Fin 4, i ≠ j → F i j ≤ 0)
    (hFrow : ∀ i : Fin 4, ∑ j : Fin 4, F i j = 0) :
    dualLB4 lam F mu p ≤ Phi4 mu p M := by
  let m : Fin 4 → ℝ := fun j => ∑ i : Fin 4, p i * M i j
  let d : Fin 4 → Fin 4 → ℝ := fun i j => M i j - m j
  let s : Fin 4 → ℝ := fun j => m j - mu j
  let fbar : Fin 4 → ℝ := fun j => ∑ i : Fin 4, p i * F i j
  -- Step 1: Bound Phi4 below using column weights lam
  have hphi_ge :
      (11 / 200 : ℝ) * (∑ i : Fin 4, p i * ∑ j : Fin 4, (M i j - mu j) ^ 2) +
      (14 / 25 : ℝ) * (∑ j : Fin 4, lam j * halfVar p M j) ≤ Phi4 mu p M := by
    unfold Phi4
    have hmax := weighted_le_max4 (f := fun j => halfVar p M j) hlam
    linarith
  -- Step 2: Orthogonal decomposition for each column j:
  -- ∑_i p_i (M_{ij} - μ_j)^2 = ∑_i p_i d_{ij}^2 + s_j^2
  have hd_zero : ∀ j : Fin 4, ∑ i : Fin 4, p i * d i j = 0 := by
    intro j
    calc
      ∑ i : Fin 4, p i * (M i j - m j)
          = (∑ i : Fin 4, p i * M i j) - (∑ i : Fin 4, p i) * m j := by
            simp only [mul_sub, sum_sub_distrib, sum_mul]
      _ = m j - 1 * m j := by rw [hp.2]
      _ = 0 := by ring
  have horth : ∀ j : Fin 4,
      ∑ i : Fin 4, p i * (M i j - mu j) ^ 2 = (∑ i : Fin 4, p i * d i j ^ 2) + s j ^ 2 := by
    intro j
    have h1 : ∀ i : Fin 4, p i * (M i j - mu j) ^ 2 =
        p i * d i j ^ 2 + 2 * s j * (p i * d i j) + p i * s j ^ 2 := by
      intro i; dsimp only [d, s]; ring
    simp only [h1, sum_add_distrib, ← mul_sum, ← sum_mul, hd_zero j, hp.2]
    ring
  have hquad_eq :
      (11 / 200 : ℝ) * (∑ i : Fin 4, p i * ∑ j : Fin 4, (M i j - mu j) ^ 2) +
      (14 / 25 : ℝ) * (∑ j : Fin 4, lam j * halfVar p M j) =
      (11 / 200 : ℝ) * (∑ j : Fin 4, s j ^ 2) +
      (1 / 2 : ℝ) * ∑ j : Fin 4, dualW lam j * (∑ i : Fin 4, p i * d i j ^ 2) := by
    have hswap : (∑ i : Fin 4, p i * ∑ j : Fin 4, (M i j - mu j) ^ 2) =
        ∑ j : Fin 4, ∑ i : Fin 4, p i * (M i j - mu j) ^ 2 := by
      simp_rw [mul_sum]; rw [sum_comm]
    have hhv : ∀ j : Fin 4, halfVar p M j = (1 / 2 : ℝ) * ∑ i : Fin 4, p i * d i j ^ 2 := by
      intro j; unfold halfVar Base.column; dsimp only [d, m]; ring
    have hcomb :
        (11 / 200 : ℝ) * (∑ j : Fin 4, ∑ i : Fin 4, p i * d i j ^ 2) +
        (14 / 25 : ℝ) * (∑ j : Fin 4, lam j * ((1 / 2 : ℝ) * ∑ i : Fin 4, p i * d i j ^ 2)) =
        (1 / 2 : ℝ) * ∑ j : Fin 4, dualW lam j * (∑ i : Fin 4, p i * d i j ^ 2) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold dualW; ring
    rw [hswap]; simp_rw [horth, sum_add_distrib, hhv]; linarith
  -- Step 3: Complete the square on d_{ij} against (F_{ij} - fbar_j) and on s_j against fbar_j
  have hcol_lb : ∀ j : Fin 4,
      (∑ i : Fin 4, p i * F i j * d i j) -
      (1 / (2 * dualW lam j)) * ((∑ i : Fin 4, p i * F i j ^ 2) - fbar j ^ 2) ≤
      (1 / 2 : ℝ) * dualW lam j * (∑ i : Fin 4, p i * d i j ^ 2) := by
    intro j
    have hWpos : 0 < dualW lam j := dualW_pos hlam.1 j
    have hsq : 0 ≤ ∑ i : Fin 4, p i * (dualW lam j * d i j - (F i j - fbar j)) ^ 2 :=
      sum_nonneg fun i _ => mul_nonneg (hp.1 i) (sq_nonneg _)
    have hexp : ∑ i : Fin 4, p i * (dualW lam j * d i j - (F i j - fbar j)) ^ 2 =
        dualW lam j ^ 2 * (∑ i : Fin 4, p i * d i j ^ 2) -
        2 * dualW lam j * (∑ i : Fin 4, p i * F i j * d i j) +
        ((∑ i : Fin 4, p i * F i j ^ 2) - fbar j ^ 2) := by
      have hterm : ∀ i : Fin 4, p i * (dualW lam j * d i j - (F i j - fbar j)) ^ 2 =
          dualW lam j ^ 2 * (p i * d i j ^ 2) - 2 * dualW lam j * (p i * F i j * d i j) +
          2 * dualW lam j * fbar j * (p i * d i j) +
          p i * F i j ^ 2 - 2 * fbar j * (p i * F i j) + p i * fbar j ^ 2 := by
        intro i; ring
      simp only [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hd_zero j, hp.2]
      dsimp only [fbar]; ring
    have hdiv := div_nonneg (hexp ▸ hsq) (show 0 ≤ 2 * dualW lam j by positivity)
    have hne : dualW lam j ≠ 0 := hWpos.ne'
    have hrew :
        (dualW lam j ^ 2 * (∑ i : Fin 4, p i * d i j ^ 2) -
          2 * dualW lam j * (∑ i : Fin 4, p i * F i j * d i j) +
          ((∑ i : Fin 4, p i * F i j ^ 2) - fbar j ^ 2)) / (2 * dualW lam j) =
        (1 / 2 : ℝ) * dualW lam j * (∑ i : Fin 4, p i * d i j ^ 2) -
        (∑ i : Fin 4, p i * F i j * d i j) +
        (1 / (2 * dualW lam j)) * ((∑ i : Fin 4, p i * F i j ^ 2) - fbar j ^ 2) := by
      field_simp [hne]
    linarith
  have hs_lb : ∀ j : Fin 4,
      fbar j * s j - (50 / 11 : ℝ) * fbar j ^ 2 ≤ (11 / 200 : ℝ) * s j ^ 2 := by
    intro j
    have hsq : 0 ≤ (11 / 200 : ℝ) * (s j - (100 / 11 : ℝ) * fbar j) ^ 2 := by positivity
    linarith
  -- Step 4: Unit-gap flow lower bound: ∑_j F_{ij} M_{ij} ≥ F_{ii}
  have hflow_lb : ∀ i : Fin 4, F i i ≤ ∑ j : Fin 4, F i j * M i j := by
    intro i
    have h0 : ∑ j : Fin 4, F i j * M i i = 0 := by rw [← sum_mul, hFrow i, zero_mul]
    have hdiff : (∑ j : Fin 4, F i j * M i j) - F i i =
        ∑ j : Fin 4, if j = i then 0 else (-F i j) * (M i i - M i j - 1) := by
      have hterm : ∀ j : Fin 4,
          (if j = i then (0 : ℝ) else (-F i j) * (M i i - M i j - 1)) =
          F i j * M i j - F i j * M i i + (if j = i then 0 else F i j) := by
        intro j; split_ifs with hji
        · subst hji; ring
        · ring
      simp_rw [hterm, sum_add_distrib, sum_sub_distrib]
      have hsum_off : (∑ j : Fin 4, if j = i then (0 : ℝ) else F i j) = -F i i := by
        have htot := hFrow i
        have hsplit : ∑ j : Fin 4, F i j = F i i + ∑ j : Fin 4, if j = i then (0 : ℝ) else F i j := by
          fin_cases i <;> simp [Fin.sum_univ_four] <;> ring
        linarith
      rw [h0, hsum_off]; ring
    have hnn : 0 ≤ ∑ j : Fin 4, if j = i then (0 : ℝ) else (-F i j) * (M i i - M i j - 1) := by
      refine sum_nonneg fun j _ => ?_
      split_ifs with hji
      · exact le_rfl
      · exact mul_nonneg (by linarith [hFoff i j (Ne.symm hji)]) (by linarith [hg i j (Ne.symm hji)])
    linarith
  -- Step 5: Assemble all bounds
  have hsum_col :
      (∑ j : Fin 4, ((∑ i : Fin 4, p i * F i j * d i j) -
        (1 / (2 * dualW lam j)) * ((∑ i : Fin 4, p i * F i j ^ 2) - fbar j ^ 2))) ≤
      (1 / 2 : ℝ) * ∑ j : Fin 4, dualW lam j * (∑ i : Fin 4, p i * d i j ^ 2) := by
    rw [mul_sum]; exact sum_le_sum fun j _ => by linarith [hcol_lb j]
  have hsum_s :
      (∑ j : Fin 4, (fbar j * s j - (50 / 11 : ℝ) * fbar j ^ 2)) ≤
      (11 / 200 : ℝ) * ∑ j : Fin 4, s j ^ 2 := by
    rw [mul_sum]; exact sum_le_sum fun j _ => hs_lb j
  have hsum_flow :
      ∑ i : Fin 4, p i * F i i ≤ ∑ i : Fin 4, p i * ∑ j : Fin 4, F i j * M i j :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hflow_lb i) (hp.1 i)
  have hlin_id :
      (∑ j : Fin 4, (∑ i : Fin 4, p i * F i j * d i j)) + (∑ j : Fin 4, fbar j * s j) =
      (∑ i : Fin 4, p i * ∑ j : Fin 4, F i j * M i j) - (∑ j : Fin 4, fbar j * mu j) := by
    have h1 : ∀ j : Fin 4, (∑ i : Fin 4, p i * F i j * d i j) =
        (∑ i : Fin 4, p i * F i j * M i j) - fbar j * m j := by
      intro j
      dsimp only [d, fbar]
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
    simp_rw [h1, sum_sub_distrib]
    have h2 : ∑ j : Fin 4, ∑ i : Fin 4, p i * F i j * M i j =
        ∑ i : Fin 4, p i * ∑ j : Fin 4, F i j * M i j := by
      rw [sum_comm]; refine sum_congr rfl fun i _ => ?_; rw [mul_sum]
      refine sum_congr rfl fun j _ => by ring
    rw [h2]
    have h3 : (∑ j : Fin 4, fbar j * s j) - (∑ j : Fin 4, fbar j * m j) = -(∑ j : Fin 4, fbar j * mu j) := by
      rw [← sum_sub_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun j _ => by dsimp only [s]; ring
    linarith
  have hdual_id :
      dualLB4 lam F mu p =
      (∑ i : Fin 4, p i * F i i) - (∑ j : Fin 4, fbar j * mu j) -
      (∑ j : Fin 4, (1 / (2 * dualW lam j)) * ((∑ i : Fin 4, p i * F i j ^ 2) - fbar j ^ 2)) -
      (∑ j : Fin 4, (50 / 11 : ℝ) * fbar j ^ 2) := by
    unfold dualLB4 dualC dualQ
    dsimp only [fbar]
    have hpen : (∑ i : Fin 4, p i * (F i i - (1 / 2) * ∑ j : Fin 4, F i j ^ 2 / dualW lam j)) =
        (∑ i : Fin 4, p i * F i i) -
        ∑ j : Fin 4, (1 / (2 * dualW lam j)) * (∑ i : Fin 4, p i * F i j ^ 2) := by
      simp_rw [mul_sub, sum_sub_distrib]
      congr 1
      have hcomm : ∑ i : Fin 4, p i * ((1 / 2 : ℝ) * ∑ j : Fin 4, F i j ^ 2 / dualW lam j) =
          ∑ j : Fin 4, ∑ i : Fin 4, (1 / (2 * dualW lam j)) * (p i * F i j ^ 2) := by
        simp_rw [mul_sum]; rw [sum_comm]
        refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
      rw [hcomm]
      refine sum_congr rfl fun j _ => by rw [← mul_sum]
    rw [hpen]
    have hq_exp :
        (∑ j : Fin 4, (50 / 11 - 1 / (2 * dualW lam j)) * (∑ i : Fin 4, p i * F i j) ^ 2) =
        (∑ j : Fin 4, (50 / 11 : ℝ) * (∑ i : Fin 4, p i * F i j) ^ 2) -
        (∑ j : Fin 4, (1 / (2 * dualW lam j)) * (∑ i : Fin 4, p i * F i j) ^ 2) := by
      simp_rw [sub_mul, sum_sub_distrib]
    have hsub_exp :
        (∑ j : Fin 4, (1 / (2 * dualW lam j)) * ((∑ i : Fin 4, p i * F i j ^ 2) - (∑ i : Fin 4, p i * F i j) ^ 2)) =
        (∑ j : Fin 4, (1 / (2 * dualW lam j)) * (∑ i : Fin 4, p i * F i j ^ 2)) -
        (∑ j : Fin 4, (1 / (2 * dualW lam j)) * (∑ i : Fin 4, p i * F i j) ^ 2) := by
      simp_rw [mul_sub, sum_sub_distrib]
    linarith
  simp only [sum_sub_distrib] at hsum_col hsum_s
  linarith

/-- Concavity of `dualLB4` on a finite convex combination of weight vectors `p`. -/
lemma dualLB4_concave_fin {N : ℕ} (lam : Fin 4 → ℝ) (F : Fin 4 → Fin 4 → ℝ) (mu : Fin 4 → ℝ)
    (hlam : ∀ j, 0 ≤ lam j)
    (V : Fin N → Fin 4 → ℝ) (w : Fin N → ℝ) (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∑ r, w r = 1)
    {B : ℝ} (hV : ∀ r, B ≤ dualLB4 lam F mu (V r)) :
    B ≤ dualLB4 lam F mu (fun i => ∑ r, w r * V r i) := by
  have havg : B ≤ ∑ r : Fin N, w r * dualLB4 lam F mu (V r) := by
    calc
      B = (∑ r : Fin N, w r) * B := by rw [hw1, one_mul]
      _ = ∑ r : Fin N, w r * B := by rw [sum_mul]
      _ ≤ ∑ r : Fin N, w r * dualLB4 lam F mu (V r) :=
        sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hV r) (hw0 r)
  -- Jensen on each quadratic term q_j * (∑_r w_r f_j(V_r))^2 ≤ ∑_r w_r q_j f_j(V_r)^2
  have hjensen : ∀ (a : Fin N → ℝ), (∑ r : Fin N, w r * a r) ^ 2 ≤ ∑ r : Fin N, w r * a r ^ 2 := by
    intro a
    let m := ∑ r : Fin N, w r * a r
    have hnn : 0 ≤ ∑ r : Fin N, w r * (a r - m) ^ 2 :=
      sum_nonneg fun r _ => mul_nonneg (hw0 r) (sq_nonneg _)
    have hexp : ∑ r : Fin N, w r * (a r - m) ^ 2 = (∑ r : Fin N, w r * a r ^ 2) - m ^ 2 := by
      have ht : ∀ r : Fin N, w r * (a r - m) ^ 2 = w r * a r ^ 2 - 2 * m * (w r * a r) + w r * m ^ 2 :=
        fun r => by ring
      simp only [ht, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hw1]
      dsimp only [m]; ring
    linarith
  have hlin1 : (∑ i : Fin 4, (∑ r : Fin N, w r * V r i) * dualC lam F i) =
      ∑ r : Fin N, w r * (∑ i : Fin 4, V r i * dualC lam F i) := by
    simp_rw [sum_mul]; rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_; rw [mul_sum]
    refine sum_congr rfl fun i _ => by ring
  have hfbar : ∀ j : Fin 4,
      (∑ i : Fin 4, (∑ r : Fin N, w r * V r i) * F i j) =
      ∑ r : Fin N, w r * (∑ i : Fin 4, V r i * F i j) := by
    intro j; simp_rw [sum_mul]; rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_; rw [mul_sum]
    refine sum_congr rfl fun i _ => by ring
  have hlin2 : (∑ j : Fin 4, (∑ i : Fin 4, (∑ r : Fin N, w r * V r i) * F i j) * mu j) =
      ∑ r : Fin N, w r * (∑ j : Fin 4, (∑ i : Fin 4, V r i * F i j) * mu j) := by
    conv_lhs => arg 2; ext j; rw [hfbar j, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_; rw [mul_sum]
    refine sum_congr rfl fun j _ => by ring
  have hq_le :
      (∑ j : Fin 4, dualQ lam j * (∑ i : Fin 4, (∑ r : Fin N, w r * V r i) * F i j) ^ 2) ≤
      ∑ r : Fin N, w r * (∑ j : Fin 4, dualQ lam j * (∑ i : Fin 4, V r i * F i j) ^ 2) := by
    have h1 : ∀ j : Fin 4,
        dualQ lam j * (∑ r : Fin N, w r * (∑ i : Fin 4, V r i * F i j)) ^ 2 ≤
        dualQ lam j * (∑ r : Fin N, w r * (∑ i : Fin 4, V r i * F i j) ^ 2) :=
      fun j => mul_le_mul_of_nonneg_left (hjensen _) (dualQ_nonneg hlam j)
    calc
      (∑ j : Fin 4, dualQ lam j * (∑ i : Fin 4, (∑ r : Fin N, w r * V r i) * F i j) ^ 2)
          = ∑ j : Fin 4, dualQ lam j * (∑ r : Fin N, w r * (∑ i : Fin 4, V r i * F i j)) ^ 2 := by
            simp_rw [hfbar]
      _ ≤ ∑ j : Fin 4, dualQ lam j * (∑ r : Fin N, w r * (∑ i : Fin 4, V r i * F i j) ^ 2) :=
            sum_le_sum fun j _ => h1 j
      _ = ∑ r : Fin N, w r * (∑ j : Fin 4, dualQ lam j * (∑ i : Fin 4, V r i * F i j) ^ 2) := by
            simp_rw [mul_sum]; rw [sum_comm]
            refine sum_congr rfl fun r _ => sum_congr rfl fun j _ => by ring
  have hexp_avg :
      ∑ r : Fin N, w r * dualLB4 lam F mu (V r) =
      (∑ r : Fin N, w r * (∑ i : Fin 4, V r i * dualC lam F i)) -
      (∑ r : Fin N, w r * (∑ j : Fin 4, (∑ i : Fin 4, V r i * F i j) * mu j)) -
      (∑ r : Fin N, w r * (∑ j : Fin 4, dualQ lam j * (∑ i : Fin 4, V r i * F i j) ^ 2)) := by
    unfold dualLB4; simp_rw [mul_sub, sum_sub_distrib]
  unfold dualLB4
  linarith

/-! ### Part 2: Perspective 3-Arm Dual Soundness (Tail B2, `d3 ≥ 5/2`) -/

/-- Row-4 Cauchy-Schwarz lower bound for Tail B2 (`d3 = μ_3 - μ_4 ≥ 5/2`):
for any `M` with unit gap and sorted `μ_0 ≥ μ_1 ≥ μ_2 ≥ μ_3 + 5/2`,
`(11 / 200) * ∑_j (M 3 j - μ_j)^2 ≥ 1617 / 3200`. -/
lemma tailB2_row4_bound {mu : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ} (hg : UnitGap M)
    (h01 : mu 1 ≤ mu 0) (h12 : mu 2 ≤ mu 1) (hd3 : 5 / 2 ≤ mu 2 - mu 3) :
    (1617 / 3200 : ℝ) ≤ (11 / 200 : ℝ) * ∑ j : Fin 4, (M 3 j - mu j) ^ 2 := by
  let a := M 3 3 - mu 3
  let b0 := mu 0 - M 3 0
  let b1 := mu 1 - M 3 1
  let b2 := mu 2 - M 3 2
  have hsum_sq : ∑ j : Fin 4, (M 3 j - mu j) ^ 2 = a ^ 2 + b0 ^ 2 + b1 ^ 2 + b2 ^ 2 := by
    simp only [Fin.sum_univ_four]; dsimp only [a, b0, b1, b2]; ring
  have hab0 : 7 / 2 ≤ a + b0 := by
    have := hg 3 0 (by decide); dsimp only [a, b0]; linarith
  have hab1 : 7 / 2 ≤ a + b1 := by
    have := hg 3 1 (by decide); dsimp only [a, b1]; linarith
  have hab2 : 7 / 2 ≤ a + b2 := by
    have := hg 3 2 (by decide); dsimp only [a, b2]; linarith
  have hsos :
      12 * (a ^ 2 + b0 ^ 2 + b1 ^ 2 + b2 ^ 2) - (3 * a + b0 + b1 + b2) ^ 2 =
      (a - 3 * b0) ^ 2 + (a - 3 * b1) ^ 2 + (a - 3 * b2) ^ 2 +
      (b0 - b1) ^ 2 + (b0 - b2) ^ 2 + (b1 - b2) ^ 2 := by ring
  have hge21 : 21 / 2 ≤ 3 * a + b0 + b1 + b2 := by linarith
  have hge_sq : (21 / 2 : ℝ) ^ 2 ≤ (3 * a + b0 + b1 + b2) ^ 2 := by nlinarith
  have hnn : 0 ≤ (a - 3 * b0) ^ 2 + (a - 3 * b1) ^ 2 + (a - 3 * b2) ^ 2 +
      (b0 - b1) ^ 2 + (b0 - b2) ^ 2 + (b1 - b2) ^ 2 := by positivity
  rw [hsum_sq]
  linarith

private lemma castSucc_two_3 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl

/-- Perspective 3-arm dual lower bound functional for Tail B2 (`d3 ≥ 5/2`, `p 3 ≤ 1/5`). -/
noncomputable def dualPersp3 (lam : Fin 3 → ℝ) (F : Fin 3 → Fin 3 → ℝ) (u3 : Fin 3 → ℝ) (p : Fin 4 → ℝ) : ℝ :=
  (1617 / 3200 : ℝ) * p 3 +
  (∑ i : Fin 3, p i.castSucc * dualC lam F i) -
  (∑ j : Fin 3, (∑ i : Fin 3, p i.castSucc * F i j) * u3 j) -
  (1 / (1 - p 3)) * (∑ j : Fin 3, dualQ lam j * (∑ i : Fin 3, p i.castSucc * F i j) ^ 2)

/-- **Perspective 3-Arm Primal-Dual Soundness Theorem (Tail B2):**
For sorted `μ` with `d3 = μ 2 - μ 3 ≥ 5/2` and `p ∈ Δ_4` with `p 3 < 1`,
for any 3-arm `λ ∈ Δ_3` and zero-row-sum nonpositive off-diagonal `3 × 3` flow `F`,
`dualPersp3 lam F (fun j => mu j.castSucc) p ≤ Phi4 mu p M`! -/
theorem primal_dual_persp3_sound {mu p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    {lam : Fin 3 → ℝ} {F : Fin 3 → Fin 3 → ℝ}
    (hp : Simplex p) (hp3_lt : p 3 < 1) (hg : UnitGap M)
    (h01 : mu 1 ≤ mu 0) (h12 : mu 2 ≤ mu 1) (hd3 : 5 / 2 ≤ mu 2 - mu 3)
    (hlam : Simplex lam)
    (hFoff : ∀ i j : Fin 3, i ≠ j → F i j ≤ 0)
    (hFrow : ∀ i : Fin 3, ∑ j : Fin 3, F i j = 0) :
    dualPersp3 lam F (fun j => mu j.castSucc) p ≤ Phi4 mu p M := by
  let S : ℝ := 1 - p 3
  have hSpos : 0 < S := by dsimp only [S]; linarith
  have hS_eq : ∑ i : Fin 3, p i.castSucc = S := by
    have h4 : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.2
    simp only [Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two_3]
    dsimp only [S]; linarith
  let pt : Fin 3 → ℝ := fun i => p i.castSucc / S
  have hpt : Simplex pt := by
    refine ⟨fun i => div_nonneg (hp.1 i.castSucc) hSpos.le, ?_⟩
    simp only [pt, ← sum_div, hS_eq, div_self hSpos.ne']
  let m : Fin 3 → ℝ := fun j => ∑ i : Fin 3, pt i * M i.castSucc j.castSucc
  let d : Fin 3 → Fin 3 → ℝ := fun i j => M i.castSucc j.castSucc - m j
  let s : Fin 3 → ℝ := fun j => m j - mu j.castSucc
  let fbar : Fin 3 → ℝ := fun j => ∑ i : Fin 3, p i.castSucc * F i j
  let fbt : Fin 3 → ℝ := fun j => ∑ i : Fin 3, pt i * F i j
  have hfbt_eq : ∀ j : Fin 3, fbt j = fbar j / S := by
    intro j; dsimp only [fbt, fbar, pt]; simp_rw [div_mul_eq_mul_div, ← sum_div]
  -- Drop column 3 and row 3 in phase 2 via center optimality on rows {0, 1, 2}
  have hhv3 : ∀ j : Fin 3,
      (1 / 2 : ℝ) * S * (∑ i : Fin 3, pt i * d i j ^ 2) ≤ halfVar p M j.castSucc := by
    intro j
    let cj := ∑ k : Fin 4, p k * M k j.castSucc
    have hdrop : (∑ i : Fin 3, p i.castSucc * (M i.castSucc j.castSucc - cj) ^ 2) ≤
        ∑ i : Fin 4, p i * (M i j.castSucc - cj) ^ 2 := by
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two_3]
      linarith [mul_nonneg (hp.1 3) (sq_nonneg (M 3 j.castSucc - cj))]
    have hcenter : (∑ i : Fin 3, pt i * (M i.castSucc j.castSucc - m j) ^ 2) ≤
        ∑ i : Fin 3, pt i * (M i.castSucc j.castSucc - cj) ^ 2 := by
      have := var_le_center (p := pt) (X := fun i => M i.castSucc j.castSucc) hpt.2 cj
      simpa [m] using this
    have hmul := mul_le_mul_of_nonneg_left hcenter hSpos.le
    have hrew : S * (∑ i : Fin 3, pt i * (M i.castSucc j.castSucc - cj) ^ 2) =
        ∑ i : Fin 3, p i.castSucc * (M i.castSucc j.castSucc - cj) ^ 2 := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
      dsimp only [pt]; field_simp [hSpos.ne']
    unfold halfVar Base.column
    dsimp only [d]
    linarith
  have hmax3 :
      (∑ j : Fin 3, lam j * ((1 / 2 : ℝ) * S * (∑ i : Fin 3, pt i * d i j ^ 2))) ≤
      max4 (halfVar p M 0) (halfVar p M 1) (halfVar p M 2) (halfVar p M 3) := by
    let mv := max4 (halfVar p M 0) (halfVar p M 1) (halfVar p M 2) (halfVar p M 3)
    calc
      ∑ j : Fin 3, lam j * ((1 / 2 : ℝ) * S * (∑ i : Fin 3, pt i * d i j ^ 2))
          ≤ ∑ j : Fin 3, lam j * mv := sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left ((hhv3 j).trans (le_max4_fin (halfVar p M) j.castSucc)) (hlam.1 j)
      _ = (∑ j : Fin 3, lam j) * mv := by rw [sum_mul]
      _ = mv := by rw [hlam.2, one_mul]
  -- Phase 1 lower bound: split row 3 (using tailB2_row4_bound) + rows {0,1,2} × cols {0,1,2}
  have hrow4 := tailB2_row4_bound hg h01 h12 hd3
  have hp1_split :
      (1617 / 3200 : ℝ) * p 3 +
      (11 / 200 : ℝ) * S * (∑ j : Fin 3, ∑ i : Fin 3, pt i * (M i.castSucc j.castSucc - mu j.castSucc) ^ 2) ≤
      (11 / 200 : ℝ) * (∑ i : Fin 4, p i * ∑ j : Fin 4, (M i j - mu j) ^ 2) := by
    have hr3 := mul_le_mul_of_nonneg_left hrow4 (hp.1 3)
    have h43 : (∑ i : Fin 4, p i * ∑ j : Fin 4, (M i j - mu j) ^ 2) =
        p 3 * (∑ j : Fin 4, (M 3 j - mu j) ^ 2) +
        ∑ i : Fin 3, p i.castSucc * ∑ j : Fin 4, (M i.castSucc j - mu j) ^ 2 := by
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two_3]
      ring
    have hdrop_c3 : (∑ i : Fin 3, p i.castSucc * ∑ j : Fin 3, (M i.castSucc j.castSucc - mu j.castSucc) ^ 2) ≤
        ∑ i : Fin 3, p i.castSucc * ∑ j : Fin 4, (M i.castSucc j - mu j) ^ 2 := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp.1 i.castSucc)
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two_3]
      linarith [sq_nonneg (M i.castSucc 3 - mu 3)]
    have hrew : S * (∑ j : Fin 3, ∑ i : Fin 3, pt i * (M i.castSucc j.castSucc - mu j.castSucc) ^ 2) =
        ∑ i : Fin 3, p i.castSucc * ∑ j : Fin 3, (M i.castSucc j.castSucc - mu j.castSucc) ^ 2 := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      dsimp only [pt]; field_simp [hSpos.ne']
    linarith
  -- Now apply the exact same 3-arm primal-dual completing-the-square on pt!
  have hd_zero : ∀ j : Fin 3, ∑ i : Fin 3, pt i * d i j = 0 := by
    intro j
    calc
      ∑ i : Fin 3, pt i * (M i.castSucc j.castSucc - m j)
          = (∑ i : Fin 3, pt i * M i.castSucc j.castSucc) - (∑ i : Fin 3, pt i) * m j := by
            simp only [mul_sub, sum_sub_distrib, sum_mul]
      _ = m j - 1 * m j := by rw [hpt.2]
      _ = 0 := by ring
  have horth : ∀ j : Fin 3,
      ∑ i : Fin 3, pt i * (M i.castSucc j.castSucc - mu j.castSucc) ^ 2 =
      (∑ i : Fin 3, pt i * d i j ^ 2) + s j ^ 2 := by
    intro j
    have h1 : ∀ i : Fin 3, pt i * (M i.castSucc j.castSucc - mu j.castSucc) ^ 2 =
        pt i * d i j ^ 2 + 2 * s j * (pt i * d i j) + pt i * s j ^ 2 := by
      intro i; dsimp only [d, s]; ring
    simp only [h1, sum_add_distrib, ← mul_sum, ← sum_mul, hd_zero j, hpt.2]; ring
  have hcol_lb : ∀ j : Fin 3,
      (∑ i : Fin 3, pt i * F i j * d i j) -
      (1 / (2 * dualW lam j)) * ((∑ i : Fin 3, pt i * F i j ^ 2) - fbt j ^ 2) ≤
      (1 / 2 : ℝ) * dualW lam j * (∑ i : Fin 3, pt i * d i j ^ 2) := by
    intro j
    have hWpos : 0 < dualW lam j := dualW_pos hlam.1 j
    have hsq : 0 ≤ ∑ i : Fin 3, pt i * (dualW lam j * d i j - (F i j - fbt j)) ^ 2 :=
      sum_nonneg fun i _ => mul_nonneg (hpt.1 i) (sq_nonneg _)
    have hexp : ∑ i : Fin 3, pt i * (dualW lam j * d i j - (F i j - fbt j)) ^ 2 =
        dualW lam j ^ 2 * (∑ i : Fin 3, pt i * d i j ^ 2) -
        2 * dualW lam j * (∑ i : Fin 3, pt i * F i j * d i j) +
        ((∑ i : Fin 3, pt i * F i j ^ 2) - fbt j ^ 2) := by
      have hterm : ∀ i : Fin 3, pt i * (dualW lam j * d i j - (F i j - fbt j)) ^ 2 =
          dualW lam j ^ 2 * (pt i * d i j ^ 2) - 2 * dualW lam j * (pt i * F i j * d i j) +
          2 * dualW lam j * fbt j * (pt i * d i j) +
          pt i * F i j ^ 2 - 2 * fbt j * (pt i * F i j) + pt i * fbt j ^ 2 := fun i => by ring
      simp only [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hd_zero j, hpt.2]
      dsimp only [fbt]; ring
    have hdiv := div_nonneg (hexp ▸ hsq) (show 0 ≤ 2 * dualW lam j by positivity)
    have hne : dualW lam j ≠ 0 := hWpos.ne'
    have hrew :
        (dualW lam j ^ 2 * (∑ i : Fin 3, pt i * d i j ^ 2) -
          2 * dualW lam j * (∑ i : Fin 3, pt i * F i j * d i j) +
          ((∑ i : Fin 3, pt i * F i j ^ 2) - fbt j ^ 2)) / (2 * dualW lam j) =
        (1 / 2 : ℝ) * dualW lam j * (∑ i : Fin 3, pt i * d i j ^ 2) -
        (∑ i : Fin 3, pt i * F i j * d i j) +
        (1 / (2 * dualW lam j)) * ((∑ i : Fin 3, pt i * F i j ^ 2) - fbt j ^ 2) := by
      field_simp [hne]
    linarith
  have hs_lb : ∀ j : Fin 3, fbt j * s j - (50 / 11 : ℝ) * fbt j ^ 2 ≤ (11 / 200 : ℝ) * s j ^ 2 := by
    intro j; have hsq : 0 ≤ (11 / 200 : ℝ) * (s j - (100 / 11 : ℝ) * fbt j) ^ 2 := by positivity
    linarith
  have hflow_lb : ∀ i : Fin 3, F i i ≤ ∑ j : Fin 3, F i j * M i.castSucc j.castSucc := by
    intro i
    have h0 : ∑ j : Fin 3, F i j * M i.castSucc i.castSucc = 0 := by rw [← sum_mul, hFrow i, zero_mul]
    have hdiff : (∑ j : Fin 3, F i j * M i.castSucc j.castSucc) - F i i =
        ∑ j : Fin 3, if j = i then 0 else (-F i j) * (M i.castSucc i.castSucc - M i.castSucc j.castSucc - 1) := by
      have hterm : ∀ j : Fin 3,
          (if j = i then (0 : ℝ) else (-F i j) * (M i.castSucc i.castSucc - M i.castSucc j.castSucc - 1)) =
          F i j * M i.castSucc j.castSucc - F i j * M i.castSucc i.castSucc + (if j = i then 0 else F i j) := by
        intro j; split_ifs with hji
        · subst hji; ring
        · ring
      simp_rw [hterm, sum_add_distrib, sum_sub_distrib]
      have hsum_off : (∑ j : Fin 3, if j = i then (0 : ℝ) else F i j) = -F i i := by
        have htot := hFrow i
        have hsplit : ∑ j : Fin 3, F i j = F i i + ∑ j : Fin 3, if j = i then (0 : ℝ) else F i j := by
          fin_cases i <;> simp [Fin.sum_univ_three] <;> ring
        linarith
      rw [h0, hsum_off]; ring
    have hnn : 0 ≤ ∑ j : Fin 3,
        if j = i then (0 : ℝ) else (-F i j) * (M i.castSucc i.castSucc - M i.castSucc j.castSucc - 1) := by
      refine sum_nonneg fun j _ => ?_
      split_ifs with hji
      · exact le_rfl
      · have hne : i.castSucc ≠ j.castSucc := fun h => hji (Fin.castSucc_injective 3 h).symm
        exact mul_nonneg (by linarith [hFoff i j (Ne.symm hji)]) (by linarith [hg _ _ hne])
    linarith
  -- Combine normalized 3-arm dual bound
  have hnorm3 :
      (∑ i : Fin 3, pt i * dualC lam F i) -
      (∑ j : Fin 3, fbt j * mu j.castSucc) -
      (∑ j : Fin 3, dualQ lam j * fbt j ^ 2) ≤
      (11 / 200 : ℝ) * (∑ j : Fin 3, ∑ i : Fin 3, pt i * (M i.castSucc j.castSucc - mu j.castSucc) ^ 2) +
      (14 / 25 : ℝ) * (∑ j : Fin 3, lam j * ((1 / 2 : ℝ) * ∑ i : Fin 3, pt i * d i j ^ 2)) := by
    have hq3 :
        (11 / 200 : ℝ) * (∑ j : Fin 3, ∑ i : Fin 3, pt i * (M i.castSucc j.castSucc - mu j.castSucc) ^ 2) +
        (14 / 25 : ℝ) * (∑ j : Fin 3, lam j * ((1 / 2 : ℝ) * ∑ i : Fin 3, pt i * d i j ^ 2)) =
        (11 / 200 : ℝ) * (∑ j : Fin 3, s j ^ 2) +
        (1 / 2 : ℝ) * ∑ j : Fin 3, dualW lam j * (∑ i : Fin 3, pt i * d i j ^ 2) := by
      have hcomb :
          (11 / 200 : ℝ) * (∑ j : Fin 3, ∑ i : Fin 3, pt i * d i j ^ 2) +
          (14 / 25 : ℝ) * (∑ j : Fin 3, lam j * ((1 / 2 : ℝ) * ∑ i : Fin 3, pt i * d i j ^ 2)) =
          (1 / 2 : ℝ) * ∑ j : Fin 3, dualW lam j * (∑ i : Fin 3, pt i * d i j ^ 2) := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        unfold dualW; ring
      simp_rw [horth, sum_add_distrib]; linarith
    rw [hq3]
    have hsum_col :
        (∑ j : Fin 3, (∑ i : Fin 3, pt i * F i j * d i j)) -
        (∑ j : Fin 3, (1 / (2 * dualW lam j)) * ((∑ i : Fin 3, pt i * F i j ^ 2) - fbt j ^ 2)) ≤
        (1 / 2 : ℝ) * ∑ j : Fin 3, dualW lam j * (∑ i : Fin 3, pt i * d i j ^ 2) := by
      rw [← sum_sub_distrib, mul_sum]; exact sum_le_sum fun j _ => by linarith [hcol_lb j]
    have hsum_s :
        (∑ j : Fin 3, fbt j * s j) - (∑ j : Fin 3, (50 / 11 : ℝ) * fbt j ^ 2) ≤
        (11 / 200 : ℝ) * ∑ j : Fin 3, s j ^ 2 := by
      rw [← sum_sub_distrib, mul_sum]; exact sum_le_sum fun j _ => hs_lb j
    have hsum_flow :
        ∑ i : Fin 3, pt i * F i i ≤ ∑ i : Fin 3, pt i * ∑ j : Fin 3, F i j * M i.castSucc j.castSucc :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hflow_lb i) (hpt.1 i)
    have hlin_id :
        (∑ j : Fin 3, (∑ i : Fin 3, pt i * F i j * d i j)) + (∑ j : Fin 3, fbt j * s j) =
        (∑ i : Fin 3, pt i * ∑ j : Fin 3, F i j * M i.castSucc j.castSucc) -
        (∑ j : Fin 3, fbt j * mu j.castSucc) := by
      have h1 : ∀ j : Fin 3, (∑ i : Fin 3, pt i * F i j * d i j) =
          (∑ i : Fin 3, pt i * F i j * M i.castSucc j.castSucc) - fbt j * m j := by
        intro j; dsimp only [d, fbt]; simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
      simp_rw [h1, sum_sub_distrib]
      have h2 : ∑ j : Fin 3, ∑ i : Fin 3, pt i * F i j * M i.castSucc j.castSucc =
          ∑ i : Fin 3, pt i * ∑ j : Fin 3, F i j * M i.castSucc j.castSucc := by
        rw [sum_comm]; refine sum_congr rfl fun i _ => ?_; rw [mul_sum]
        refine sum_congr rfl fun j _ => by ring
      rw [h2]
      have h3 : (∑ j : Fin 3, fbt j * s j) - (∑ j : Fin 3, fbt j * m j) =
          -(∑ j : Fin 3, fbt j * mu j.castSucc) := by
        rw [← sum_sub_distrib, ← sum_neg_distrib]
        refine sum_congr rfl fun j _ => by dsimp only [s]; ring
      linarith
    have hdual_id :
        (∑ i : Fin 3, pt i * dualC lam F i) - (∑ j : Fin 3, fbt j * mu j.castSucc) -
        (∑ j : Fin 3, dualQ lam j * fbt j ^ 2) =
        (∑ i : Fin 3, pt i * F i i) - (∑ j : Fin 3, fbt j * mu j.castSucc) -
        (∑ j : Fin 3, (1 / (2 * dualW lam j)) * ((∑ i : Fin 3, pt i * F i j ^ 2) - fbt j ^ 2)) -
        (∑ j : Fin 3, (50 / 11 : ℝ) * fbt j ^ 2) := by
      unfold dualC dualQ
      have hpen : (∑ i : Fin 3, pt i * (F i i - (1 / 2) * ∑ j : Fin 3, F i j ^ 2 / dualW lam j)) =
          (∑ i : Fin 3, pt i * F i i) -
          ∑ j : Fin 3, (1 / (2 * dualW lam j)) * (∑ i : Fin 3, pt i * F i j ^ 2) := by
        simp_rw [mul_sub, sum_sub_distrib]
        congr 1
        have hcomm : ∑ i : Fin 3, pt i * ((1 / 2 : ℝ) * ∑ j : Fin 3, F i j ^ 2 / dualW lam j) =
            ∑ j : Fin 3, ∑ i : Fin 3, (1 / (2 * dualW lam j)) * (pt i * F i j ^ 2) := by
          simp_rw [mul_sum]; rw [sum_comm]
          refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
        rw [hcomm]; refine sum_congr rfl fun j _ => by rw [← mul_sum]
      rw [hpen]
      have hq_exp : (∑ j : Fin 3, (50 / 11 - 1 / (2 * dualW lam j)) * fbt j ^ 2) =
          (∑ j : Fin 3, (50 / 11 : ℝ) * fbt j ^ 2) - (∑ j : Fin 3, (1 / (2 * dualW lam j)) * fbt j ^ 2) := by
        simp_rw [sub_mul, sum_sub_distrib]
      have hsub_exp : (∑ j : Fin 3, (1 / (2 * dualW lam j)) * ((∑ i : Fin 3, pt i * F i j ^ 2) - fbt j ^ 2)) =
          (∑ j : Fin 3, (1 / (2 * dualW lam j)) * (∑ i : Fin 3, pt i * F i j ^ 2)) -
          (∑ j : Fin 3, (1 / (2 * dualW lam j)) * fbt j ^ 2) := by
        simp_rw [mul_sub, sum_sub_distrib]
      linarith
    linarith
  -- Multiply hnorm3 by S > 0 and add (1617/3200)*p 3
  have hmulS := mul_le_mul_of_nonneg_left hnorm3 hSpos.le
  have hlhs_S :
      S * ((∑ i : Fin 3, pt i * dualC lam F i) - (∑ j : Fin 3, fbt j * mu j.castSucc) -
        (∑ j : Fin 3, dualQ lam j * fbt j ^ 2)) =
      (∑ i : Fin 3, p i.castSucc * dualC lam F i) -
      (∑ j : Fin 3, fbar j * mu j.castSucc) -
      (1 / S) * (∑ j : Fin 3, dualQ lam j * fbar j ^ 2) := by
    rw [mul_sub, mul_sub]
    have h1 : S * ∑ i : Fin 3, pt i * dualC lam F i = ∑ i : Fin 3, p i.castSucc * dualC lam F i := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => by dsimp only [pt]; field_simp [hSpos.ne']
    have h2 : S * ∑ j : Fin 3, fbt j * mu j.castSucc = ∑ j : Fin 3, fbar j * mu j.castSucc := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => by rw [hfbt_eq j]; field_simp [hSpos.ne']
    have h3 : S * ∑ j : Fin 3, dualQ lam j * fbt j ^ 2 = (1 / S) * ∑ j : Fin 3, dualQ lam j * fbar j ^ 2 := by
      rw [mul_sum, mul_sum]; refine sum_congr rfl fun j _ => by rw [hfbt_eq j]; field_simp [hSpos.ne']
    rw [h1, h2, h3]
  have hrhs_S :
      S * ((11 / 200 : ℝ) * (∑ j : Fin 3, ∑ i : Fin 3, pt i * (M i.castSucc j.castSucc - mu j.castSucc) ^ 2) +
        (14 / 25 : ℝ) * (∑ j : Fin 3, lam j * ((1 / 2 : ℝ) * ∑ i : Fin 3, pt i * d i j ^ 2))) =
      (11 / 200 : ℝ) * S * (∑ j : Fin 3, ∑ i : Fin 3, pt i * (M i.castSucc j.castSucc - mu j.castSucc) ^ 2) +
      (14 / 25 : ℝ) * (∑ j : Fin 3, lam j * ((1 / 2 : ℝ) * S * ∑ i : Fin 3, pt i * d i j ^ 2)) := by
    rw [mul_add]; congr 1
    · ring
    · rw [mul_left_comm]; congr 1
      rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
  unfold dualPersp3 Phi4
  dsimp only [S, fbar] at hlhs_S hrhs_S hmulS hmax3 hp1_split ⊢
  linarith

/-- Perspective Cauchy-Schwarz inequality: `(∑ w_r x_r)^2 / (∑ w_r s_r) ≤ ∑ w_r x_r^2 / s_r`. -/
lemma persp_sq_convex {N : ℕ} (w x s : Fin N → ℝ)
    (hw0 : ∀ r, 0 ≤ w r) (hs : ∀ r, 0 < s r) (hS : 0 < ∑ r, w r * s r) :
    (∑ r : Fin N, w r * x r) ^ 2 / (∑ r : Fin N, w r * s r) ≤
    ∑ r : Fin N, w r * (x r ^ 2 / s r) := by
  let t : ℝ := (∑ r : Fin N, w r * x r) / (∑ r : Fin N, w r * s r)
  have hnn : 0 ≤ ∑ r : Fin N, w r * s r * (x r / s r - t) ^ 2 :=
    sum_nonneg fun r _ => mul_nonneg (mul_nonneg (hw0 r) (hs r).le) (sq_nonneg _)
  have hexp : ∑ r : Fin N, w r * s r * (x r / s r - t) ^ 2 =
      (∑ r : Fin N, w r * (x r ^ 2 / s r)) - (∑ r : Fin N, w r * x r) ^ 2 / (∑ r : Fin N, w r * s r) := by
    have hterm : ∀ r : Fin N, w r * s r * (x r / s r - t) ^ 2 =
        w r * (x r ^ 2 / s r) - 2 * t * (w r * x r) + t ^ 2 * (w r * s r) := by
      intro r; have hsr : s r ≠ 0 := (hs r).ne'; field_simp [hsr]; ring
    simp only [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    dsimp only [t]; field_simp [hS.ne']; ring
  linarith

/-- Joint concavity in `p` (and affineness in `u3`) of `dualPersp3` over any convex polytope! -/
lemma dualPersp3_concave_fin {N : ℕ} (lam : Fin 3 → ℝ) (F : Fin 3 → Fin 3 → ℝ) (u3 : Fin 3 → ℝ)
    (hlam : ∀ j, 0 ≤ lam j)
    (V : Fin N → Fin 4 → ℝ) (w : Fin N → ℝ) (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∑ r, w r = 1)
    (hVlt : ∀ r, V r 3 < 1) {B : ℝ} (hV : ∀ r, B ≤ dualPersp3 lam F u3 (V r)) :
    B ≤ dualPersp3 lam F u3 (fun i => ∑ r, w r * V r i) := by
  let S : Fin N → ℝ := fun r => 1 - V r 3
  have hSpos : ∀ r, 0 < S r := fun r => by dsimp only [S]; linarith [hVlt r]
  have hSbar : (∑ r : Fin N, w r * S r) = 1 - ∑ r : Fin N, w r * V r 3 := by
    simp only [S, mul_sub, mul_one, sum_sub_distrib, hw1]
  have hSbar_pos : 0 < ∑ r : Fin N, w r * S r := by
    have hlt1 : ∑ r : Fin N, w r * V r 3 < 1 := by
      by_contra hge; push Not at hge
      have hle : ∑ r : Fin N, w r * V r 3 ≤ ∑ r : Fin N, w r * 1 :=
        sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hVlt r).le (hw0 r)
      have hne_all : ∃ r, 0 < w r := by
        by_contra hall; push Not at hall
        have hz : ∑ r : Fin N, w r = 0 := sum_eq_zero fun r _ => le_antisymm (hall r) (hw0 r)
        linarith
      obtain ⟨r0, hr0⟩ := hne_all
      have hstrict : ∑ r : Fin N, w r * V r 3 < ∑ r : Fin N, w r * 1 :=
        sum_lt_sum (fun r _ => mul_le_mul_of_nonneg_left (hVlt r).le (hw0 r))
          ⟨r0, mem_univ r0, mul_lt_mul_of_pos_left (hVlt r0) hr0⟩
      simp only [mul_one, hw1] at hstrict; linarith
    linarith
  have havg : B ≤ ∑ r : Fin N, w r * dualPersp3 lam F u3 (V r) := by
    calc
      B = (∑ r : Fin N, w r) * B := by rw [hw1, one_mul]
      _ = ∑ r : Fin N, w r * B := by rw [sum_mul]
      _ ≤ ∑ r : Fin N, w r * dualPersp3 lam F u3 (V r) :=
        sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hV r) (hw0 r)
  have hfbar : ∀ j : Fin 3,
      (∑ i : Fin 3, (∑ r : Fin N, w r * V r i.castSucc) * F i j) =
      ∑ r : Fin N, w r * (∑ i : Fin 3, V r i.castSucc * F i j) := by
    intro j; simp_rw [sum_mul]; rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_; rw [mul_sum]
    refine sum_congr rfl fun i _ => by ring
  have hq_le :
      (1 / (1 - ∑ r : Fin N, w r * V r 3)) *
        (∑ j : Fin 3, dualQ lam j * (∑ i : Fin 3, (∑ r : Fin N, w r * V r i.castSucc) * F i j) ^ 2) ≤
      ∑ r : Fin N, w r * ((1 / (1 - V r 3)) *
        (∑ j : Fin 3, dualQ lam j * (∑ i : Fin 3, V r i.castSucc * F i j) ^ 2)) := by
    rw [← hSbar, mul_sum]
    have hstep : ∀ j : Fin 3,
        (1 / (∑ r : Fin N, w r * S r)) * (dualQ lam j * (∑ r : Fin N, w r * (∑ i : Fin 3, V r i.castSucc * F i j)) ^ 2) ≤
        dualQ lam j * (∑ r : Fin N, w r * ((∑ i : Fin 3, V r i.castSucc * F i j) ^ 2 / S r)) := by
      intro j
      have hc := persp_sq_convex w (fun r => ∑ i : Fin 3, V r i.castSucc * F i j) S hw0 hSpos hSbar_pos
      have hm := mul_le_mul_of_nonneg_left hc (dualQ_nonneg hlam j)
      have hrew : (1 / ∑ r : Fin N, w r * S r) *
          (dualQ lam j * (∑ r : Fin N, w r * ∑ i : Fin 3, V r i.castSucc * F i j) ^ 2) =
          dualQ lam j * ((∑ r : Fin N, w r * ∑ i : Fin 3, V r i.castSucc * F i j) ^ 2 /
          ∑ r : Fin N, w r * S r) := by ring
      linarith
    calc
      ∑ j : Fin 3, (1 / ∑ r : Fin N, w r * S r) *
          (dualQ lam j * (∑ i : Fin 3, (∑ r : Fin N, w r * V r i.castSucc) * F i j) ^ 2)
          = ∑ j : Fin 3, (1 / ∑ r : Fin N, w r * S r) *
              (dualQ lam j * (∑ r : Fin N, w r * (∑ i : Fin 3, V r i.castSucc * F i j)) ^ 2) := by
            simp_rw [hfbar]
      _ ≤ ∑ j : Fin 3, dualQ lam j *
            (∑ r : Fin N, w r * ((∑ i : Fin 3, V r i.castSucc * F i j) ^ 2 / S r)) :=
            sum_le_sum fun j _ => hstep j
      _ = ∑ r : Fin N, w r * ((1 / (1 - V r 3)) *
            (∑ j : Fin 3, dualQ lam j * (∑ i : Fin 3, V r i.castSucc * F i j) ^ 2)) := by
            simp_rw [mul_sum]; rw [sum_comm]
            refine sum_congr rfl fun r _ => sum_congr rfl fun j _ => by dsimp only [S]; ring
  have hlin_c : (∑ i : Fin 3, (∑ r : Fin N, w r * V r i.castSucc) * dualC lam F i) =
      ∑ r : Fin N, w r * (∑ i : Fin 3, V r i.castSucc * dualC lam F i) := by
    simp_rw [sum_mul]; rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_; rw [mul_sum]
    refine sum_congr rfl fun i _ => by ring
  have hlin_u : (∑ j : Fin 3, (∑ i : Fin 3, (∑ r : Fin N, w r * V r i.castSucc) * F i j) * u3 j) =
      ∑ r : Fin N, w r * (∑ j : Fin 3, (∑ i : Fin 3, V r i.castSucc * F i j) * u3 j) := by
    conv_lhs => arg 2; ext j; rw [hfbar j, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_; rw [mul_sum]
    refine sum_congr rfl fun j _ => by ring
  have hlin_p3 : (1617 / 3200 : ℝ) * (∑ r : Fin N, w r * V r 3) =
      ∑ r : Fin N, w r * ((1617 / 3200 : ℝ) * V r 3) := by
    rw [mul_sum]; refine sum_congr rfl fun r _ => by ring
  have hexp_avg :
      ∑ r : Fin N, w r * dualPersp3 lam F u3 (V r) =
      (∑ r : Fin N, w r * ((1617 / 3200 : ℝ) * V r 3)) +
      (∑ r : Fin N, w r * (∑ i : Fin 3, V r i.castSucc * dualC lam F i)) -
      (∑ r : Fin N, w r * (∑ j : Fin 3, (∑ i : Fin 3, V r i.castSucc * F i j) * u3 j)) -
      (∑ r : Fin N, w r * ((1 / (1 - V r 3)) *
        (∑ j : Fin 3, dualQ lam j * (∑ i : Fin 3, V r i.castSucc * F i j) ^ 2))) := by
    unfold dualPersp3; simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  unfold dualPersp3
  linarith

/-! ### Part 3: 3D Box Quadratic Hessian Lower Bound -/

/-- Exact 1D quadratic endpoint lower bound on `[a, b]`:
for `f(x) = (H/2) x^2 + B x + C` and `a ≤ x ≤ b`,
`min (f a) (f b) - (1/2) max H 0 * ((b - a)/2)^2 ≤ f x`. -/
lemma quad1D_lower {H B C a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    min ((H / 2) * a ^ 2 + B * a + C) ((H / 2) * b ^ 2 + B * b + C) -
      (1 / 2) * max H 0 * ((b - a) / 2) ^ 2 ≤
    (H / 2) * x ^ 2 + B * x + C := by
  by_cases hab : a = b
  · subst hab
    have hx : x = a := le_antisymm hxb hax
    subst hx; simp
  · have hlt : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (hax.trans hxb) hab)
    let t := (x - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hlt.le
    have ht1 : t ≤ 1 := (div_le_one hlt).mpr (by linarith)
    have hx_eq : x = (1 - t) * a + t * b := by
      have hm : t * (b - a) = x - a := div_mul_cancel₀ _ hlt.ne'
      linear_combination -hm
    have hid :
        (1 - t) * ((H / 2) * a ^ 2 + B * a + C) + t * ((H / 2) * b ^ 2 + B * b + C) -
        ((H / 2) * x ^ 2 + B * x + C) =
        (H / 2) * t * (1 - t) * (b - a) ^ 2 := by
      rw [hx_eq]; ring
    have ht_prod : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hpen : (H / 2) * t * (1 - t) * (b - a) ^ 2 ≤ (1 / 2) * max H 0 * ((b - a) / 2) ^ 2 := by
      have hH : H ≤ max H 0 := le_max_left H 0
      have hH0 : 0 ≤ max H 0 := le_max_right H 0
      have hnn : 0 ≤ t * (1 - t) * (b - a) ^ 2 := mul_nonneg (mul_nonneg ht0 (by linarith)) (sq_nonneg _)
      have h1 : (H / 2) * (t * (1 - t) * (b - a) ^ 2) ≤ (max H 0 / 2) * (t * (1 - t) * (b - a) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hnn
      have h2 : (max H 0 / 2) * (t * (1 - t) * (b - a) ^ 2) ≤ (max H 0 / 2) * ((1 / 4) * (b - a) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_prod (sq_nonneg _)) (by linarith)
      have h3 : (max H 0 / 2) * ((1 / 4) * (b - a) ^ 2) = (1 / 2) * max H 0 * ((b - a) / 2) ^ 2 := by ring
      linarith
    have hmin_le :
        min ((H / 2) * a ^ 2 + B * a + C) ((H / 2) * b ^ 2 + B * b + C) ≤
        (1 - t) * ((H / 2) * a ^ 2 + B * a + C) + t * ((H / 2) * b ^ 2 + B * b + C) := by
      have h1 := mul_le_mul_of_nonneg_left (min_le_left ((H / 2) * a ^ 2 + B * a + C)
        ((H / 2) * b ^ 2 + B * b + C)) (show 0 ≤ 1 - t by linarith)
      have h2 := mul_le_mul_of_nonneg_left (min_le_right ((H / 2) * a ^ 2 + B * a + C)
        ((H / 2) * b ^ 2 + B * b + C)) ht0
      linarith
    linarith

/-- **3D Box Quadratic Hessian Lower Bound (`box3_quad_lower`):**
If `Q(h, d2, d3)` has constant second partial derivatives `H0, H1, H2` along each axis
and `B + pen ≤ Q(v)` at all 8 corners `v ∈ {h0, h1} × {d20, d21} × {d30, d31}`,
then `B ≤ Q(h, d2, d3)` everywhere on the box `[h0, h1] × [d20, d21] × [d30, d31]`! -/
theorem box3_quad_lower (Q : ℝ → ℝ → ℝ → ℝ) (H0 H1 H2 : ℝ)
    (hQ0 : ∀ d2 d3, ∃ B C, ∀ h, Q h d2 d3 = (H0 / 2) * h ^ 2 + B * h + C)
    (hQ1 : ∀ h d3, ∃ B C, ∀ d2, Q h d2 d3 = (H1 / 2) * d2 ^ 2 + B * d2 + C)
    (hQ2 : ∀ h d2, ∃ B C, ∀ d3, Q h d2 d3 = (H2 / 2) * d3 ^ 2 + B * d3 + C)
    {h0 h1 d20 d21 d30 d31 h d2 d3 B : ℝ}
    (hh0 : h0 ≤ h) (hh1 : h ≤ h1) (hd20 : d20 ≤ d2) (hd21 : d2 ≤ d21)
    (hd30 : d30 ≤ d3) (hd31 : d3 ≤ d31)
    (hverts : ∀ hh ∈ ({h0, h1} : Finset ℝ), ∀ dd2 ∈ ({d20, d21} : Finset ℝ),
      ∀ dd3 ∈ ({d30, d31} : Finset ℝ),
        B + (1 / 2) * max H0 0 * ((h1 - h0) / 2) ^ 2 +
            (1 / 2) * max H1 0 * ((d21 - d20) / 2) ^ 2 +
            (1 / 2) * max H2 0 * ((d31 - d30) / 2) ^ 2 ≤ Q hh dd2 dd3) :
    B ≤ Q h d2 d3 := by
  let p0 := (1 / 2) * max H0 0 * ((h1 - h0) / 2) ^ 2
  let p1 := (1 / 2) * max H1 0 * ((d21 - d20) / 2) ^ 2
  let p2 := (1 / 2) * max H2 0 * ((d31 - d30) / 2) ^ 2
  -- Eliminate d3 first at all 4 (hh, dd2) corners
  have step3 : ∀ hh ∈ ({h0, h1} : Finset ℝ), ∀ dd2 ∈ ({d20, d21} : Finset ℝ),
      B + p0 + p1 ≤ Q hh dd2 d3 := by
    intro hh hhh dd2 hdd2
    obtain ⟨B2, C2, hq2⟩ := hQ2 hh dd2
    have hlow := quad1D_lower (H := H2) (B := B2) (C := C2) hd30 hd31
    rw [← hq2 d30, ← hq2 d31, ← hq2 d3] at hlow
    have hv0 := hverts hh hhh dd2 hdd2 d30 (by simp)
    have hv1 := hverts hh hhh dd2 hdd2 d31 (by simp)
    have hmin : B + p0 + p1 + p2 ≤ min (Q hh dd2 d30) (Q hh dd2 d31) := le_min hv0 hv1
    dsimp only [p0, p1, p2] at hmin ⊢
    linarith
  -- Eliminate d2 at both hh corners
  have step2 : ∀ hh ∈ ({h0, h1} : Finset ℝ), B + p0 ≤ Q hh d2 d3 := by
    intro hh hhh
    obtain ⟨B1, C1, hq1⟩ := hQ1 hh d3
    have hlow := quad1D_lower (H := H1) (B := B1) (C := C1) hd20 hd21
    rw [← hq1 d20, ← hq1 d21, ← hq1 d2] at hlow
    have hv0 := step3 hh hhh d20 (by simp)
    have hv1 := step3 hh hhh d21 (by simp)
    have hmin : B + p0 + p1 ≤ min (Q hh d20 d3) (Q hh d21 d3) := le_min hv0 hv1
    dsimp only [p0, p1] at hmin ⊢
    linarith
  -- Eliminate h
  obtain ⟨B0, C0, hq0⟩ := hQ0 d2 d3
  have hlow := quad1D_lower (H := H0) (B := B0) (C := C0) hh0 hh1
  rw [← hq0 h0, ← hq0 h1, ← hq0 h] at hlow
  have hv0 := step2 h0 (by simp)
  have hv1 := step2 h1 (by simp)
  have hmin : B + p0 ≤ min (Q h0 d2 d3) (Q h1 d2 d3) := le_min hv0 hv1
  dsimp only [p0] at hmin ⊢
  linarith

/-! ### Part 4: Exact Coupled 3-Regime Interior Polytope Tiling -/

/-- Vertices of the coupled 3-regime polytope decomposition (matching `verify_k4_exact_proof.py`). -/
def intV1 (_c1 a : ℝ) : Fin 4 → ℝ := ![1 - 3 * a, a, a, a]
def intV2 (c1 a : ℝ) : Fin 4 → ℝ := ![c1, 1 - c1 - 2 * a, a, a]
def intV3 (c1 a : ℝ) : Fin 4 → ℝ := ![c1, a, 1 - c1 - 2 * a, a]
def intV4 (c1 a : ℝ) : Fin 4 → ℝ := ![c1, a, a, 1 - c1 - 2 * a]

def intU2 (_c1 a : ℝ) : Fin 4 → ℝ := ![0, 1 - 2 * a, a, a]
def intU3 (_c1 a : ℝ) : Fin 4 → ℝ := ![0, a, 1 - 2 * a, a]
def intU4 (_c1 a : ℝ) : Fin 4 → ℝ := ![0, a, a, 1 - 2 * a]

def intQ2 (_c1 a : ℝ) : Fin 4 → ℝ := ![1 - 2 * a, 0, a, a]
def intQ3 (_c1 a : ℝ) : Fin 4 → ℝ := ![1 - 2 * a, a, 0, a]
def intQ4 (_c1 a : ℝ) : Fin 4 → ℝ := ![1 - 2 * a, a, a, 0]

def intZ1 (c1 a : ℝ) : Fin 4 → ℝ := ![c1, a, 1 - c1 - a, 0]
def intZ2 (c1 a : ℝ) : Fin 4 → ℝ := ![c1, 1 - c1 - a, a, 0]
def intZ3 (c1 a : ℝ) : Fin 4 → ℝ := ![c1, 0, a, 1 - c1 - a]
def intZ4 (c1 a : ℝ) : Fin 4 → ℝ := ![c1, 0, 1 - c1 - a, a]
def intZ5 (c1 a : ℝ) : Fin 4 → ℝ := ![c1, 1 - c1 - a, 0, a]
def intZ6 (c1 a : ℝ) : Fin 4 → ℝ := ![c1, a, 0, 1 - c1 - a]

/-- `InConv V p` means `p` lies in the convex hull of the finite vertex list `V : Fin N → Fin 4 → ℝ`. -/
def InConv {N : ℕ} (V : Fin N → Fin 4 → ℝ) (p : Fin 4 → ℝ) : Prop :=
  ∃ w : Fin N → ℝ, (∀ r, 0 ≤ w r) ∧ (∑ r, w r = 1) ∧ (∀ j : Fin 4, p j = ∑ r, w r * V r j)

/-- Helper: if `p` is a convex combination of `(1 - t) B_k + t T_k` (`k ∈ Fin 3`), then `p` lies
in the convex hull of the 6-vertex triangular prism `[B 0, B 1, B 2, T 0, T 1, T 2]`. -/
lemma inConv_prism {B T : Fin 3 → Fin 4 → ℝ} {p : Fin 4 → ℝ}
    {t w0 w1 w2 : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hwsum : w0 + w1 + w2 = 1)
    (hp : ∀ j : Fin 4,
      p j = w0 * ((1 - t) * B 0 j + t * T 0 j) +
            w1 * ((1 - t) * B 1 j + t * T 1 j) +
            w2 * ((1 - t) * B 2 j + t * T 2 j)) :
    InConv ![B 0, B 1, B 2, T 0, T 1, T 2] p := by
  let wt : Fin 6 → ℝ := ![(1 - t) * w0, (1 - t) * w1, (1 - t) * w2, t * w0, t * w1, t * w2]
  refine ⟨wt, ?_, ?_, ?_⟩
  · intro r
    fin_cases r <;> simp [wt] <;>
      first | exact mul_nonneg (by linarith) hw0
            | exact mul_nonneg (by linarith) hw1
            | exact mul_nonneg (by linarith) hw2
  · simp [Fin.sum_univ_six, wt]
    linear_combination hwsum
  · intro j
    rw [hp j]
    simp [Fin.sum_univ_six, wt]
    ring

/-- **Regime 1 Tiling (`a ≤ 1/3`):** `p ∈ conv(V1, V2, V3, V4)`. -/
theorem regime1_tiling {c1 a : ℝ} {p : Fin 4 → ℝ}
    (hc1_lo : 1 / 4 ≤ c1) (ha_lo : 1 / 4 ≤ a) (_ha_hi : a ≤ 1 / 3)
    (hp : Simplex p) (h0 : p 0 ≤ c1) (h1 : p 1 ≤ a) (h2 : p 2 ≤ a) (h3 : p 3 ≤ a) :
    InConv ![intV1 c1 a, intV2 c1 a, intV3 c1 a, intV4 c1 a] p := by
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.2
  let D : ℝ := 3 * a + c1 - 1
  by_cases hD0 : D = 0
  · -- Degenerate origin case c1 = a = 1/4, so p = (1/4, 1/4, 1/4, 1/4) = V1
    have hp0 : p 0 = c1 := by dsimp only [D] at hD0; linarith
    have hp1 : p 1 = a := by dsimp only [D] at hD0; linarith
    have hp2 : p 2 = a := by dsimp only [D] at hD0; linarith
    have hp3 : p 3 = a := by dsimp only [D] at hD0; linarith
    refine ⟨![1, 0, 0, 0], fun r => by fin_cases r <;> norm_num, by simp [Fin.sum_univ_four], ?_⟩
    intro j; match j with
    | 0 | 1 | 2 | 3 =>
      simp only [Fin.sum_univ_four, intV1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      dsimp only [D] at hD0; linarith
  · have hDpos : 0 < D := lt_of_le_of_ne (by dsimp only [D]; linarith) (Ne.symm hD0)
    let w : Fin 4 → ℝ := ![(c1 - p 0) / D, (a - p 1) / D, (a - p 2) / D, (a - p 3) / D]
    refine ⟨w, ?_, ?_, ?_⟩
    · intro r; match r with
      | 0 => simp only [w, Matrix.cons_val_zero]; exact div_nonneg (by linarith) hDpos.le
      | 1 => simp only [w, Matrix.cons_val_one, Matrix.cons_val_zero]; exact div_nonneg (by linarith) hDpos.le
      | 2 => simp only [w, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; exact div_nonneg (by linarith) hDpos.le
      | 3 => simp only [w, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; exact div_nonneg (by linarith) hDpos.le
    · simp only [Fin.sum_univ_four, w, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hDpos.ne']; dsimp only [D]; linarith
    · intro j; match j with
      | 0 =>
        simp only [Fin.sum_univ_four, w, intV1, intV2, intV3, intV4,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        field_simp [hDpos.ne']; dsimp only [D]; linear_combination c1 * hsum
      | 1 =>
        simp only [Fin.sum_univ_four, w, intV1, intV2, intV3, intV4,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        field_simp [hDpos.ne']; dsimp only [D]; linear_combination a * hsum
      | 2 =>
        simp only [Fin.sum_univ_four, w, intV1, intV2, intV3, intV4,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        field_simp [hDpos.ne']; dsimp only [D]; linear_combination a * hsum
      | 3 =>
        simp only [Fin.sum_univ_four, w, intV1, intV2, intV3, intV4,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        field_simp [hDpos.ne']; dsimp only [D]; linear_combination a * hsum

/-- **Regime 2 Tiling (`a ≥ 1/3 ∧ c1 + 2a ≤ 1`):** `p ∈ conv(U2, U3, U4, V2, V3, V4)`. -/
theorem regime2_tiling {c1 a : ℝ} {p : Fin 4 → ℝ}
    (hc1_pos : 0 < c1) (ha_lo : 1 / 3 ≤ a) (_hsum_le : c1 + 2 * a ≤ 1)
    (hp : Simplex p) (h0 : p 0 ≤ c1) (h1 : p 1 ≤ a) (h2 : p 2 ≤ a) (h3 : p 3 ≤ a) :
    InConv ![intU2 c1 a, intU3 c1 a, intU4 c1 a, intV2 c1 a, intV3 c1 a, intV4 c1 a] p := by
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.2
  let t : ℝ := p 0 / c1
  have ht0 : 0 ≤ t := div_nonneg (hp.1 0) hc1_pos.le
  have ht1 : t ≤ 1 := (div_le_one hc1_pos).mpr h0
  have htc : t * c1 = p 0 := div_mul_cancel₀ _ hc1_pos.ne'
  let D : ℝ := 3 * a + p 0 - 1
  by_cases hD0 : D = 0
  · -- Degenerate: a = 1/3, p 0 = 0, p 1 = p 2 = p 3 = 1/3 = U2 = U3 = U4
    have hp0 : p 0 = 0 := by dsimp only [D] at hD0; linarith [hp.1 0]
    have ht0_eq : t = 0 := by dsimp only [t]; rw [hp0, zero_div]
    have hp1 : p 1 = a := by dsimp only [D] at hD0; linarith
    have hp2 : p 2 = a := by dsimp only [D] at hD0; linarith
    have hp3 : p 3 = a := by dsimp only [D] at hD0; linarith
    exact inConv_prism (B := ![intU2 c1 a, intU3 c1 a, intU4 c1 a])
      (T := ![intV2 c1 a, intV3 c1 a, intV4 c1 a])
      (t := t) (w0 := 0) (w1 := 0) (w2 := 1)
      ht0 ht1 le_rfl le_rfl (by norm_num) (by norm_num) (fun j => by
        match j with
        | 0 | 1 | 2 | 3 =>
          simp only [intU2, intU3, intU4, intV2, intV3, intV4,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons]
          rw [ht0_eq]; dsimp only [D] at hD0; linarith)
  · have hDpos : 0 < D := lt_of_le_of_ne (by dsimp only [D]; linarith [hp.1 0]) (Ne.symm hD0)
    exact inConv_prism (B := ![intU2 c1 a, intU3 c1 a, intU4 c1 a])
      (T := ![intV2 c1 a, intV3 c1 a, intV4 c1 a])
      (t := t) (w0 := (a - p 1) / D) (w1 := (a - p 2) / D) (w2 := (a - p 3) / D)
      ht0 ht1 (div_nonneg (by linarith) hDpos.le) (div_nonneg (by linarith) hDpos.le)
      (div_nonneg (by linarith) hDpos.le)
      (by field_simp [hDpos.ne']; dsimp only [D]; linarith)
      (fun j => by
        match j with
        | 0 =>
          simp only [intU2, intU3, intU4, intV2, intV3, intV4,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          field_simp [hDpos.ne']; dsimp only [D]; linear_combination -(3 * a + p 0 - 1) * htc + t * c1 * hsum
        | 1 =>
          simp only [intU2, intU3, intU4, intV2, intV3, intV4,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          field_simp [hDpos.ne']; dsimp only [D]; linear_combination (a - p 1) * htc + a * hsum
        | 2 =>
          simp only [intU2, intU3, intU4, intV2, intV3, intV4,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          field_simp [hDpos.ne']; dsimp only [D]; linear_combination (a - p 2) * htc + a * hsum
        | 3 =>
          simp only [intU2, intU3, intU4, intV2, intV3, intV4,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons]
          field_simp [hDpos.ne']; dsimp only [D]; linear_combination (a - p 3) * htc + a * hsum)

/-- **Regime 3 Tiling (`c1 + 2a ≥ 1`, `c1 + a < 1`, `1/3 ≤ a < 1/2`):**
`p` lies in the convex hull of one of the 5 triangular prisms `PIECES_R3_Q[0..4]`. -/
theorem regime3_tiling {c1 a : ℝ} {p : Fin 4 → ℝ}
    (ha_lo : 1 / 3 ≤ a) (ha_lt : a < 1 / 2) (hca_lt : c1 + a < 1) (_hsum_ge : 1 ≤ c1 + 2 * a)
    (hp : Simplex p) (h0 : p 0 ≤ c1) (h1 : p 1 ≤ a) (h2 : p 2 ≤ a) (h3 : p 3 ≤ a) :
    InConv ![intU2 c1 a, intU3 c1 a, intU4 c1 a, intQ2 c1 a, intQ3 c1 a, intQ4 c1 a] p ∨
    InConv ![intQ4 c1 a, intQ4 c1 a, intQ2 c1 a, intZ1 c1 a, intZ2 c1 a, intZ3 c1 a] p ∨
    InConv ![intQ4 c1 a, intQ2 c1 a, intQ2 c1 a, intZ1 c1 a, intZ3 c1 a, intZ4 c1 a] p ∨
    InConv ![intQ4 c1 a, intQ2 c1 a, intQ3 c1 a, intZ1 c1 a, intZ4 c1 a, intZ5 c1 a] p ∨
    InConv ![intQ4 c1 a, intQ3 c1 a, intQ3 c1 a, intZ1 c1 a, intZ5 c1 a, intZ6 c1 a] p := by
  have ha_pos : 0 < a := by linarith
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.2
  have h1m2a_pos : 0 < 1 - 2 * a := by linarith
  by_cases hlow : p 0 ≤ 1 - 2 * a
  · -- Piece 0: p 0 ∈ [0, 1 - 2a] (prism [U2, U3, U4, Q2, Q3, Q4])
    left
    let t : ℝ := p 0 / (1 - 2 * a)
    have ht0 : 0 ≤ t := div_nonneg (hp.1 0) h1m2a_pos.le
    have ht1 : t ≤ 1 := (div_le_one h1m2a_pos).mpr hlow
    have htm : t * (1 - 2 * a) = p 0 := div_mul_cancel₀ _ h1m2a_pos.ne'
    let D : ℝ := 3 * a + p 0 - 1
    by_cases hD0 : D = 0
    · have hp0 : p 0 = 0 := by dsimp only [D] at hD0; linarith [hp.1 0]
      have ht0_eq : t = 0 := by dsimp only [t]; rw [hp0, zero_div]
      have hp1 : p 1 = a := by dsimp only [D] at hD0; linarith
      have hp2 : p 2 = a := by dsimp only [D] at hD0; linarith
      have hp3 : p 3 = a := by dsimp only [D] at hD0; linarith
      exact inConv_prism (B := ![intU2 c1 a, intU3 c1 a, intU4 c1 a])
        (T := ![intQ2 c1 a, intQ3 c1 a, intQ4 c1 a])
        (t := t) (w0 := 0) (w1 := 0) (w2 := 1)
        ht0 ht1 le_rfl le_rfl (by norm_num) (by norm_num) (fun j => by
          match j with
          | 0 | 1 | 2 | 3 =>
            simp only [intU2, intU3, intU4, intQ2, intQ3, intQ4,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
              Matrix.head_cons, Matrix.tail_cons]
            rw [ht0_eq]; dsimp only [D] at hD0; linarith)
    · have hDpos : 0 < D := lt_of_le_of_ne (by dsimp only [D]; linarith) (Ne.symm hD0)
      exact inConv_prism (B := ![intU2 c1 a, intU3 c1 a, intU4 c1 a])
        (T := ![intQ2 c1 a, intQ3 c1 a, intQ4 c1 a])
        (t := t) (w0 := (a - p 1) / D) (w1 := (a - p 2) / D) (w2 := (a - p 3) / D)
        ht0 ht1 (div_nonneg (by linarith) hDpos.le) (div_nonneg (by linarith) hDpos.le)
        (div_nonneg (by linarith) hDpos.le)
        (by field_simp [hDpos.ne']; dsimp only [D]; linarith)
        (fun j => by
          match j with
          | 0 =>
            simp only [intU2, intU3, intU4, intQ2, intQ3, intQ4,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            field_simp [hDpos.ne']; dsimp only [D]; linear_combination -(3 * a + p 0 - 1) * htm + t * (1 - 2 * a) * hsum
          | 1 =>
            simp only [intU2, intU3, intU4, intQ2, intQ3, intQ4,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            field_simp [hDpos.ne']; dsimp only [D]; linear_combination (a - p 1) * htm + a * hsum
          | 2 =>
            simp only [intU2, intU3, intU4, intQ2, intQ3, intQ4,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            field_simp [hDpos.ne']; dsimp only [D]; linear_combination (a - p 2) * htm + a * hsum
          | 3 =>
            simp only [intU2, intU3, intU4, intQ2, intQ3, intQ4,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
              Matrix.head_cons, Matrix.tail_cons]
            field_simp [hDpos.ne']; dsimp only [D]; linear_combination (a - p 3) * htm + a * hsum)
  · -- Pieces 1–4: 1 - 2a < p 0 ≤ c1 (fan triangulation of hexagon slice from S_Z1 = (a, r, 0)!)
    push Not at hlow
    have hgap : 0 < c1 + 2 * a - 1 := by linarith
    let t : ℝ := (p 0 - (1 - 2 * a)) / (c1 + 2 * a - 1)
    have ht0 : 0 < t := div_pos (by linarith) hgap
    have ht1 : t ≤ 1 := (div_le_one hgap).mpr (by linarith)
    have htm : t * (c1 + 2 * a - 1) = p 0 - (1 - 2 * a) := div_mul_cancel₀ _ hgap.ne'
    let r : ℝ := 1 - p 0 - a
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    have har_pos : 0 < a - r := by dsimp only [r]; linarith
    have hp123 : p 1 + p 2 + p 3 = a + r := by dsimp only [r]; linarith
    -- Helper: value of (1-t)*Q_k + t*Z_m at each coordinate in terms of (p 0, a, r)
    have h_p0 : (1 - t) * (1 - 2 * a) + t * c1 = p 0 := by linear_combination htm
    have h_r : (1 - t) * a + t * (1 - c1 - a) = r := by dsimp only [r]; linear_combination -htm
    have h_a : (1 - t) * a + t * a = a := by ring
    by_cases hline1 : a ^ 2 ≤ (a - r) * p 1 + a * p 2
    · -- Piece 1: conv(S_Z1, S_Z2, S_Z3)
      right; left
      let w0 := (a - p 2) / (a - r)
      let w1 := ((a - r) * p 1 + a * p 2 - a ^ 2) / (r * (a - r))
      let w2 := p 3 / r
      exact inConv_prism (B := ![intQ4 c1 a, intQ4 c1 a, intQ2 c1 a])
        (T := ![intZ1 c1 a, intZ2 c1 a, intZ3 c1 a])
        (t := t) (w0 := w0) (w1 := w1) (w2 := w2)
        ht0.le ht1
        (div_nonneg (by linarith) har_pos.le)
        (div_nonneg (by linarith) (mul_nonneg hr_pos.le har_pos.le))
        (div_nonneg (hp.1 3) hr_pos.le)
        (by dsimp only [w0, w1, w2]; field_simp [hr_pos.ne', har_pos.ne']; linear_combination (a - r) * hp123)
        (fun j => by
          match j with
          | 0 =>
            simp only [intQ4, intQ2, intZ1, intZ2, intZ3, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            rw [h_p0]
            dsimp only [w0, w1, w2]; field_simp [hr_pos.ne', har_pos.ne']
            linear_combination -p 0 * (a - r) * hp123
          | 1 =>
            simp only [intQ4, intQ2, intZ1, intZ2, intZ3, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
            rw [h_a, h_r]
            dsimp only [w0, w1, w2]; field_simp [hr_pos.ne', har_pos.ne']; ring
          | 2 =>
            simp only [intQ4, intQ2, intZ1, intZ2, intZ3, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            rw [h_r, h_a]
            dsimp only [w0, w1, w2]; field_simp [hr_pos.ne', har_pos.ne']
            linear_combination -a * (a - r) * hp123
          | 3 =>
            simp only [intQ4, intQ2, intZ1, intZ2, intZ3, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
            rw [h_r]
            dsimp only [w0, w1, w2]; field_simp [hr_pos.ne', har_pos.ne']; ring)
    · push Not at hline1
      by_cases hline2 : r ≤ p 2
      · -- Piece 2: conv(S_Z1, S_Z3, S_Z4)
        right; right; left
        let w0 := p 1 / a
        let w1 := (p 2 - r) / (a - r)
        let w2 := (a ^ 2 - (a - r) * p 1 - a * p 2) / (a * (a - r))
        exact inConv_prism (B := ![intQ4 c1 a, intQ2 c1 a, intQ2 c1 a])
          (T := ![intZ1 c1 a, intZ3 c1 a, intZ4 c1 a])
          (t := t) (w0 := w0) (w1 := w1) (w2 := w2)
          ht0.le ht1
          (div_nonneg (hp.1 1) ha_pos.le)
          (div_nonneg (by linarith) har_pos.le)
          (div_nonneg (by linarith) (mul_nonneg ha_pos.le har_pos.le))
          (by dsimp only [w0, w1, w2]; field_simp [ha_pos.ne', har_pos.ne']; ring)
          (fun j => by
            match j with
            | 0 =>
              simp only [intQ4, intQ2, intZ1, intZ3, intZ4, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
              rw [h_p0]
              dsimp only [w0, w1, w2]; field_simp [ha_pos.ne', har_pos.ne']; ring
            | 1 =>
              simp only [intQ4, intQ2, intZ1, intZ3, intZ4, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
              rw [h_a]
              dsimp only [w0, w1, w2]; field_simp [ha_pos.ne', har_pos.ne']
            | 2 =>
              simp only [intQ4, intQ2, intZ1, intZ3, intZ4, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
              rw [h_r, h_a]
              dsimp only [w0, w1, w2]; field_simp [ha_pos.ne', har_pos.ne']; ring
            | 3 =>
              simp only [intQ4, intQ2, intZ1, intZ3, intZ4, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
              rw [h_r, h_a]
              dsimp only [w0, w1, w2]; field_simp [ha_pos.ne', har_pos.ne']
              linear_combination (a - r) * hp123)
      · push Not at hline2
        by_cases hline3 : a * r ≤ a * p 2 + r * p 3
        · -- Piece 3: conv(S_Z1, S_Z4, S_Z5)
          right; right; right; left
          let w0 := (a - p 3) / a
          let w1 := (a * p 2 + r * p 3 - a * r) / (a * r)
          let w2 := (r - p 2) / r
          exact inConv_prism (B := ![intQ4 c1 a, intQ2 c1 a, intQ3 c1 a])
            (T := ![intZ1 c1 a, intZ4 c1 a, intZ5 c1 a])
            (t := t) (w0 := w0) (w1 := w1) (w2 := w2)
            ht0.le ht1
            (div_nonneg (by linarith) ha_pos.le)
            (div_nonneg (by linarith) (mul_nonneg ha_pos.le hr_pos.le))
            (div_nonneg (by linarith) hr_pos.le)
            (by dsimp only [w0, w1, w2]; field_simp [ha_pos.ne', hr_pos.ne']; ring)
            (fun j => by
              match j with
              | 0 =>
                simp only [intQ4, intQ2, intQ3, intZ1, intZ4, intZ5, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
                rw [h_p0]
                dsimp only [w0, w1, w2]; field_simp [ha_pos.ne', hr_pos.ne']; ring
              | 1 =>
                simp only [intQ4, intQ2, intQ3, intZ1, intZ4, intZ5, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
                rw [h_a, h_r]
                dsimp only [w0, w1, w2]; field_simp [ha_pos.ne', hr_pos.ne']
                linear_combination hp123
              | 2 =>
                simp only [intQ4, intQ2, intQ3, intZ1, intZ4, intZ5, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
                rw [h_r]
                dsimp only [w0, w1, w2]; field_simp [ha_pos.ne', hr_pos.ne']; ring
              | 3 =>
                simp only [intQ4, intQ2, intQ3, intZ1, intZ4, intZ5, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
                rw [h_a]
                dsimp only [w0, w1, w2]; field_simp [ha_pos.ne', hr_pos.ne']; ring)
        · -- Piece 4: conv(S_Z1, S_Z5, S_Z6)
          push Not at hline3
          right; right; right; right
          let w0 := p 2 / r
          let w1 := (a - p 1) / (a - r)
          let w2 := (a * r - a * p 2 - r * p 3) / (r * (a - r))
          exact inConv_prism (B := ![intQ4 c1 a, intQ3 c1 a, intQ3 c1 a])
            (T := ![intZ1 c1 a, intZ5 c1 a, intZ6 c1 a])
            (t := t) (w0 := w0) (w1 := w1) (w2 := w2)
            ht0.le ht1
            (div_nonneg (hp.1 2) hr_pos.le)
            (div_nonneg (by linarith) har_pos.le)
            (div_nonneg (by linarith) (mul_nonneg hr_pos.le har_pos.le))
            (by dsimp only [w0, w1, w2]; field_simp [hr_pos.ne', har_pos.ne']; linear_combination -r * hp123)
            (fun j => by
              match j with
              | 0 =>
                simp only [intQ4, intQ3, intZ1, intZ5, intZ6, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
                rw [h_p0]
                dsimp only [w0, w1, w2]; field_simp [hr_pos.ne', har_pos.ne']
                linear_combination p 0 * r * hp123
              | 1 =>
                simp only [intQ4, intQ3, intZ1, intZ5, intZ6, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
                rw [h_a, h_r]
                dsimp only [w0, w1, w2]; field_simp [hr_pos.ne', har_pos.ne']
                linear_combination a * r * hp123
              | 2 =>
                simp only [intQ4, intQ3, intZ1, intZ5, intZ6, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
                rw [h_r]
                dsimp only [w0, w1, w2]; field_simp [hr_pos.ne', har_pos.ne']
              | 3 =>
                simp only [intQ4, intQ3, intZ1, intZ5, intZ6, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
                rw [h_a, h_r]
                dsimp only [w0, w1, w2]; field_simp [hr_pos.ne', har_pos.ne']
                linear_combination a * hp123)

/-- **Master Coupled 3-Regime Interior Tiling Theorem:**
Every interior point `p ∈ Δ_4` with `p 0 ≤ c1`, `p 1, p 2, p 3 ≤ a` (`1/4 ≤ c1 ≤ a ≤ 11/25`)
is covered by Regime 1 (`a ≤ 1/3`), Regime 2 (`a ≥ 1/3 ∧ c1 + 2a ≤ 1`), or Regime 3 (`c1 + 2a ≥ 1`). -/
theorem coupled_3regime_tiling {c1 a : ℝ} {p : Fin 4 → ℝ}
    (hc1_lo : 1 / 4 ≤ c1) (hc1_le : c1 ≤ a) (ha_hi : a ≤ 11 / 25)
    (hp : Simplex p) (h0 : p 0 ≤ c1) (h1 : p 1 ≤ a) (h2 : p 2 ≤ a) (h3 : p 3 ≤ a) :
    (a ≤ 1 / 3 ∧ InConv ![intV1 c1 a, intV2 c1 a, intV3 c1 a, intV4 c1 a] p) ∨
    (1 / 3 ≤ a ∧ c1 + 2 * a ≤ 1 ∧
      InConv ![intU2 c1 a, intU3 c1 a, intU4 c1 a, intV2 c1 a, intV3 c1 a, intV4 c1 a] p) ∨
    (1 ≤ c1 + 2 * a ∧
      (InConv ![intU2 c1 a, intU3 c1 a, intU4 c1 a, intQ2 c1 a, intQ3 c1 a, intQ4 c1 a] p ∨
       InConv ![intQ4 c1 a, intQ4 c1 a, intQ2 c1 a, intZ1 c1 a, intZ2 c1 a, intZ3 c1 a] p ∨
       InConv ![intQ4 c1 a, intQ2 c1 a, intQ2 c1 a, intZ1 c1 a, intZ3 c1 a, intZ4 c1 a] p ∨
       InConv ![intQ4 c1 a, intQ2 c1 a, intQ3 c1 a, intZ1 c1 a, intZ4 c1 a, intZ5 c1 a] p ∨
       InConv ![intQ4 c1 a, intQ3 c1 a, intQ3 c1 a, intZ1 c1 a, intZ5 c1 a, intZ6 c1 a] p)) := by
  by_cases ha13 : a ≤ 1 / 3
  · exact Or.inl ⟨ha13, regime1_tiling hc1_lo (by linarith) ha13 hp h0 h1 h2 h3⟩
  · push Not at ha13
    by_cases hsum : c1 + 2 * a ≤ 1
    · exact Or.inr (Or.inl ⟨ha13.le, hsum, regime2_tiling (by linarith) ha13.le hsum hp h0 h1 h2 h3⟩)
    · push Not at hsum
      exact Or.inr (Or.inr ⟨hsum.le,
        regime3_tiling ha13.le (by linarith) (by linarith) hsum.le hp h0 h1 h2 h3⟩)

/-! ### Part 5: Exact Integer Dual Checkers & Soundness (Shared by Kernel `decide` & `k4_replay`) -/

/-- Exact integer 3-arm dual unpacked from `(li, foff)` with denominators `D_LAM = 10000, D_F = 100000`. -/
structure Dual3Int where
  l0 : ℤ
  l1 : ℤ
  l2 : ℤ
  f01 : ℤ
  f02 : ℤ
  f10 : ℤ
  f12 : ℤ
  f20 : ℤ
  f21 : ℤ
  deriving Repr, DecidableEq

/-- Exact integer check of `dualPersp3` at a single rational vertex `v = (p0,p1,p2,p3)/Dp`
and gap corner `u = (h+d2, d2, 0)/Du` against `3/32`, with ZERO divisions and ZERO floats! -/
def checkB2PerspVertInt (d : Dual3Int) (dLam dF : ℤ)
    (p0 p1 p2 p3 dp : ℤ) (hn d2n du : ℤ) : Bool :=
  if 0 < dLam ∧ 0 < dF ∧ 0 < dp ∧ 0 < du ∧
     0 ≤ d.l0 ∧ 0 ≤ d.l1 ∧ 0 ≤ d.l2 ∧ d.l0 + d.l1 + d.l2 = dLam ∧
     d.f01 ≤ 0 ∧ d.f02 ≤ 0 ∧ d.f10 ≤ 0 ∧ d.f12 ≤ 0 ∧ d.f20 ≤ 0 ∧ d.f21 ≤ 0 ∧
     0 ≤ p3 ∧ 5 * p3 ≤ dp ∧ p0 + p1 + p2 + p3 = dp then
    let f00 := -(d.f01 + d.f02)
    let f11 := -(d.f10 + d.f12)
    let f22 := -(d.f20 + d.f21)
    let dW := 100 * dLam
    let w0 := 11 * dLam + 56 * d.l0
    let w1 := 11 * dLam + 56 * d.l1
    let w2 := 11 * dLam + 56 * d.l2
    let pW := w0 * w1 * w2
    let r0 := w1 * w2
    let r1 := w0 * w2
    let r2 := w0 * w1
    let c0 := 2 * dF * pW * f00 - dW * (f00 * f00 * r0 + d.f01 * d.f01 * r1 + d.f02 * d.f02 * r2)
    let c1 := 2 * dF * pW * f11 - dW * (d.f10 * d.f10 * r0 + f11 * f11 * r1 + d.f12 * d.f12 * r2)
    let c2 := 2 * dF * pW * f22 - dW * (d.f20 * d.f20 * r0 + d.f21 * d.f21 * r1 + f22 * f22 * r2)
    let q0 := 100 * pW - 11 * dW * r0
    let q1 := 100 * pW - 11 * dW * r1
    let q2 := 100 * pW - 11 * dW * r2
    let fb0 := p0 * f00 + p1 * d.f10 + p2 * d.f20
    let fb1 := p0 * d.f01 + p1 * f11 + p2 * d.f21
    let fb2 := p0 * d.f02 + p1 * d.f12 + p2 * f22
    let ps := dp - p3
    let t0 := 1617 * 11 * pW * ps * dF * dF * du * p3
    let t1 := 17600 * ps * du * (p0 * c0 + p1 * c1 + p2 * c2)
    let t2 := 35200 * pW * ps * dF * (fb0 * (hn + d2n) + fb1 * d2n)
    let t3 := 1600 * du * (q0 * fb0 * fb0 + q1 * fb1 * fb1 + q2 * fb2 * fb2)
    let rhs := 3300 * pW * dp * ps * dF * dF * du
    decide (rhs ≤ t0 + t1 - t2 - t3)
  else false

/-- Soundness of `checkB2PerspVertInt`: if it returns `true`, then `3/32 ≤ dualPersp3` at the
corresponding real vertex `(p0..p3)/dp` and `(hn+d2n, d2n, 0)/du`! -/
theorem checkB2PerspVertInt_sound {d : Dual3Int} {dLam dF p0 p1 p2 p3 dp hn d2n du : ℤ}
    (hchk : checkB2PerspVertInt d dLam dF p0 p1 p2 p3 dp hn d2n du = true) :
    let lam : Fin 3 → ℝ := ![(d.l0 : ℝ) / (dLam : ℝ), (d.l1 : ℝ) / (dLam : ℝ), (d.l2 : ℝ) / (dLam : ℝ)]
    let F : Fin 3 → Fin 3 → ℝ :=
      ![![(-(d.f01 + d.f02) : ℝ) / (dF : ℝ), (d.f01 : ℝ) / (dF : ℝ), (d.f02 : ℝ) / (dF : ℝ)],
        ![(d.f10 : ℝ) / (dF : ℝ), (-(d.f10 + d.f12) : ℝ) / (dF : ℝ), (d.f12 : ℝ) / (dF : ℝ)],
        ![(d.f20 : ℝ) / (dF : ℝ), (d.f21 : ℝ) / (dF : ℝ), (-(d.f20 + d.f21) : ℝ) / (dF : ℝ)]]
    let pv : Fin 4 → ℝ := ![(p0 : ℝ) / (dp : ℝ), (p1 : ℝ) / (dp : ℝ), (p2 : ℝ) / (dp : ℝ), (p3 : ℝ) / (dp : ℝ)]
    let uv : Fin 3 → ℝ := ![((hn + d2n : ℤ) : ℝ) / (du : ℝ), (d2n : ℝ) / (du : ℝ), 0]
    Simplex lam ∧
    (∀ i j : Fin 3, i ≠ j → F i j ≤ 0) ∧
    (∀ i : Fin 3, ∑ j : Fin 3, F i j = 0) ∧
    (3 / 32 : ℝ) ≤ dualPersp3 lam F uv pv := by
  unfold checkB2PerspVertInt at hchk
  split_ifs at hchk with hcond
  · simp only [decide_eq_true_eq] at hchk
    obtain ⟨hdLam, hdF, hdp, hdu, hl0, hl1, hl2, hlsum,
            hf01, hf02, hf10, hf12, hf20, hf21, hp3_0, hp3_5, hpsum⟩ := hcond
    have hdLamR : (0 : ℝ) < (dLam : ℝ) := by exact_mod_cast hdLam
    have hdFR : (0 : ℝ) < (dF : ℝ) := by exact_mod_cast hdF
    have hdpR : (0 : ℝ) < (dp : ℝ) := by exact_mod_cast hdp
    have hduR : (0 : ℝ) < (du : ℝ) := by exact_mod_cast hdu
    have hpsI : 0 < dp - p3 := by omega
    have hpsR : (0 : ℝ) < ((dp - p3 : ℤ) : ℝ) := by exact_mod_cast hpsI
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨fun i => by
        match i with
        | 0 => simp only [Matrix.cons_val_zero]; exact div_nonneg (by exact_mod_cast hl0) hdLamR.le
        | 1 => simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; exact div_nonneg (by exact_mod_cast hl1) hdLamR.le
        | 2 => simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; exact div_nonneg (by exact_mod_cast hl2) hdLamR.le,
        ?_⟩
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hlsR : (d.l0 : ℝ) + (d.l1 : ℝ) + (d.l2 : ℝ) = (dLam : ℝ) := by exact_mod_cast hlsum
      field_simp [hdLamR.ne']; linarith
    · intro i j hij
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => exact False.elim (hij rfl)
      | 0, 1 => simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf01) hdFR.le
      | 0, 2 => simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf02) hdFR.le
      | 1, 0 => simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf10) hdFR.le
      | 1, 2 => simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf12) hdFR.le
      | 2, 0 => simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf20) hdFR.le
      | 2, 1 => simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf21) hdFR.le
    · intro i
      match i with
      | 0 | 1 | 2 =>
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        ring
    · -- Core algebraic match between integer inequality `hchk` and `dualPersp3`
      let W0 : ℝ := 11 * (dLam : ℝ) + 56 * (d.l0 : ℝ)
      let W1 : ℝ := 11 * (dLam : ℝ) + 56 * (d.l1 : ℝ)
      let W2 : ℝ := 11 * (dLam : ℝ) + 56 * (d.l2 : ℝ)
      let pW : ℝ := W0 * W1 * W2
      let ps : ℝ := ((dp - p3 : ℤ) : ℝ)
      let f00 : ℝ := -((d.f01 : ℝ) + (d.f02 : ℝ))
      let f11 : ℝ := -((d.f10 : ℝ) + (d.f12 : ℝ))
      let f22 : ℝ := -((d.f20 : ℝ) + (d.f21 : ℝ))
      let fb0 : ℝ := (p0 : ℝ) * f00 + (p1 : ℝ) * (d.f10 : ℝ) + (p2 : ℝ) * (d.f20 : ℝ)
      let fb1 : ℝ := (p0 : ℝ) * (d.f01 : ℝ) + (p1 : ℝ) * f11 + (p2 : ℝ) * (d.f21 : ℝ)
      let fb2 : ℝ := (p0 : ℝ) * (d.f02 : ℝ) + (p1 : ℝ) * (d.f12 : ℝ) + (p2 : ℝ) * f22
      let c0 : ℝ := 2 * (dF : ℝ) * pW * f00 - 100 * (dLam : ℝ) * (f00 * f00 * (W1 * W2) + (d.f01 : ℝ) * (d.f01 : ℝ) * (W0 * W2) + (d.f02 : ℝ) * (d.f02 : ℝ) * (W0 * W1))
      let c1 : ℝ := 2 * (dF : ℝ) * pW * f11 - 100 * (dLam : ℝ) * ((d.f10 : ℝ) * (d.f10 : ℝ) * (W1 * W2) + f11 * f11 * (W0 * W2) + (d.f12 : ℝ) * (d.f12 : ℝ) * (W0 * W1))
      let c2 : ℝ := 2 * (dF : ℝ) * pW * f22 - 100 * (dLam : ℝ) * ((d.f20 : ℝ) * (d.f20 : ℝ) * (W1 * W2) + (d.f21 : ℝ) * (d.f21 : ℝ) * (W0 * W2) + f22 * f22 * (W0 * W1))
      let q0 : ℝ := 100 * pW - 11 * (100 * (dLam : ℝ)) * (W1 * W2)
      let q1 : ℝ := 100 * pW - 11 * (100 * (dLam : ℝ)) * (W0 * W2)
      let q2 : ℝ := 100 * pW - 11 * (100 * (dLam : ℝ)) * (W0 * W1)
      have hW0 : 0 < W0 := by
        have h : (0 : ℝ) ≤ (d.l0 : ℝ) := by exact_mod_cast hl0
        dsimp only [W0]; linarith
      have hW1 : 0 < W1 := by
        have h : (0 : ℝ) ≤ (d.l1 : ℝ) := by exact_mod_cast hl1
        dsimp only [W1]; linarith
      have hW2 : 0 < W2 := by
        have h : (0 : ℝ) ≤ (d.l2 : ℝ) := by exact_mod_cast hl2
        dsimp only [W2]; linarith
      have hpW : 0 < pW := by dsimp only [pW]; positivity
      have hps_pos : 0 < ps := hpsR
      have h1mp3 : (1 : ℝ) - (p3 : ℝ) / (dp : ℝ) = ps / (dp : ℝ) := by
        dsimp only [ps]; push_cast; field_simp [hdpR.ne']
      have hchkR :
          (3300 : ℝ) * pW * (dp : ℝ) * ps * (dF : ℝ) * (dF : ℝ) * (du : ℝ) ≤
          1617 * 11 * pW * ps * (dF : ℝ) * (dF : ℝ) * (du : ℝ) * (p3 : ℝ) +
          17600 * ps * (du : ℝ) * ((p0 : ℝ) * c0 + (p1 : ℝ) * c1 + (p2 : ℝ) * c2) -
          35200 * pW * ps * (dF : ℝ) * (fb0 * ((hn : ℝ) + (d2n : ℝ)) + fb1 * (d2n : ℝ)) -
          1600 * (du : ℝ) * (q0 * fb0 * fb0 + q1 * fb1 * fb1 + q2 * fb2 * fb2) := by
        dsimp only [W0, W1, W2, pW, ps, f00, f11, f22, fb0, fb1, fb2, c0, c1, c2, q0, q1, q2]
        exact_mod_cast hchk
      let DEN : ℝ := 35200 * pW * (dp : ℝ) * ps * (dF : ℝ) * (dF : ℝ) * (du : ℝ)
      have hDEN : 0 < DEN := by dsimp only [DEN]; positivity
      have hdiv := div_le_div_of_nonneg_right hchkR hDEN.le
      have hW0' : 11 / 100 + 14 / 25 * ((d.l0 : ℝ) / (dLam : ℝ)) = W0 / (100 * (dLam : ℝ)) := by
        dsimp only [W0]; field_simp [hdLamR.ne']; ring
      have hW1' : 11 / 100 + 14 / 25 * ((d.l1 : ℝ) / (dLam : ℝ)) = W1 / (100 * (dLam : ℝ)) := by
        dsimp only [W1]; field_simp [hdLamR.ne']; ring
      have hW2' : 11 / 100 + 14 / 25 * ((d.l2 : ℝ) / (dLam : ℝ)) = W2 / (100 * (dLam : ℝ)) := by
        dsimp only [W2]; field_simp [hdLamR.ne']; ring
      have ht0 : 1617 * 11 * pW * ps * (dF : ℝ) * (dF : ℝ) * (du : ℝ) * (p3 : ℝ) / DEN =
          (1617 / 3200 : ℝ) * ((p3 : ℝ) / (dp : ℝ)) := by
        dsimp only [DEN]; field_simp [hpW.ne', hdpR.ne', hps_pos.ne', hdFR.ne', hduR.ne']; ring
      have hc0_eq : c0 / (2 * (dF : ℝ) ^ 2 * pW) =
          f00 / (dF : ℝ) - (1 / 2 : ℝ) * ((f00 / (dF : ℝ)) ^ 2 / (W0 / (100 * (dLam : ℝ))) +
            ((d.f01 : ℝ) / (dF : ℝ)) ^ 2 / (W1 / (100 * (dLam : ℝ))) +
            ((d.f02 : ℝ) / (dF : ℝ)) ^ 2 / (W2 / (100 * (dLam : ℝ)))) := by
        dsimp only [c0, pW]; field_simp [hdLamR.ne', hdFR.ne', hW0.ne', hW1.ne', hW2.ne']
      have hc1_eq : c1 / (2 * (dF : ℝ) ^ 2 * pW) =
          f11 / (dF : ℝ) - (1 / 2 : ℝ) * (((d.f10 : ℝ) / (dF : ℝ)) ^ 2 / (W0 / (100 * (dLam : ℝ))) +
            (f11 / (dF : ℝ)) ^ 2 / (W1 / (100 * (dLam : ℝ))) +
            ((d.f12 : ℝ) / (dF : ℝ)) ^ 2 / (W2 / (100 * (dLam : ℝ)))) := by
        dsimp only [c1, pW]; field_simp [hdLamR.ne', hdFR.ne', hW0.ne', hW1.ne', hW2.ne']
      have hc2_eq : c2 / (2 * (dF : ℝ) ^ 2 * pW) =
          f22 / (dF : ℝ) - (1 / 2 : ℝ) * (((d.f20 : ℝ) / (dF : ℝ)) ^ 2 / (W0 / (100 * (dLam : ℝ))) +
            ((d.f21 : ℝ) / (dF : ℝ)) ^ 2 / (W1 / (100 * (dLam : ℝ))) +
            (f22 / (dF : ℝ)) ^ 2 / (W2 / (100 * (dLam : ℝ)))) := by
        dsimp only [c2, pW]; field_simp [hdLamR.ne', hdFR.ne', hW0.ne', hW1.ne', hW2.ne']
      have ht1 : 17600 * ps * (du : ℝ) * ((p0 : ℝ) * c0 + (p1 : ℝ) * c1 + (p2 : ℝ) * c2) / DEN =
          (p0 : ℝ) / (dp : ℝ) * (c0 / (2 * (dF : ℝ) ^ 2 * pW)) +
          (p1 : ℝ) / (dp : ℝ) * (c1 / (2 * (dF : ℝ) ^ 2 * pW)) +
          (p2 : ℝ) / (dp : ℝ) * (c2 / (2 * (dF : ℝ) ^ 2 * pW)) := by
        dsimp only [DEN]; field_simp [hpW.ne', hdpR.ne', hps_pos.ne', hdFR.ne', hduR.ne']; ring
      have ht2 : 35200 * pW * ps * (dF : ℝ) * (fb0 * ((hn : ℝ) + (d2n : ℝ)) + fb1 * (d2n : ℝ)) / DEN =
          (fb0 / ((dp : ℝ) * (dF : ℝ))) * (((hn : ℝ) + (d2n : ℝ)) / (du : ℝ)) +
          (fb1 / ((dp : ℝ) * (dF : ℝ))) * ((d2n : ℝ) / (du : ℝ)) := by
        dsimp only [DEN]; field_simp [hpW.ne', hdpR.ne', hps_pos.ne', hdFR.ne', hduR.ne']
      have hq0_eq : q0 / (22 * pW) = 50 / 11 - 1 / (2 * (W0 / (100 * (dLam : ℝ)))) := by
        dsimp only [q0, pW]; field_simp [hdLamR.ne', hW0.ne', hW1.ne', hW2.ne']; ring
      have hq1_eq : q1 / (22 * pW) = 50 / 11 - 1 / (2 * (W1 / (100 * (dLam : ℝ)))) := by
        dsimp only [q1, pW]; field_simp [hdLamR.ne', hW0.ne', hW1.ne', hW2.ne']; ring
      have hq2_eq : q2 / (22 * pW) = 50 / 11 - 1 / (2 * (W2 / (100 * (dLam : ℝ)))) := by
        dsimp only [q2, pW]; field_simp [hdLamR.ne', hW0.ne', hW1.ne', hW2.ne']; ring
      have ht3 : 1600 * (du : ℝ) * (q0 * fb0 * fb0 + q1 * fb1 * fb1 + q2 * fb2 * fb2) / DEN =
          (1 / (ps / (dp : ℝ))) *
            (q0 / (22 * pW) * (fb0 / ((dp : ℝ) * (dF : ℝ))) ^ 2 +
             q1 / (22 * pW) * (fb1 / ((dp : ℝ) * (dF : ℝ))) ^ 2 +
             q2 / (22 * pW) * (fb2 / ((dp : ℝ) * (dF : ℝ))) ^ 2) := by
        dsimp only [DEN]; field_simp [hpW.ne', hdpR.ne', hps_pos.ne', hdFR.ne', hduR.ne']; ring
      have hfb0_eq : (p0 : ℝ) / (dp : ℝ) * (f00 / (dF : ℝ)) + (p1 : ℝ) / (dp : ℝ) * ((d.f10 : ℝ) / (dF : ℝ)) +
          (p2 : ℝ) / (dp : ℝ) * ((d.f20 : ℝ) / (dF : ℝ)) = fb0 / ((dp : ℝ) * (dF : ℝ)) := by
        dsimp only [fb0]; field_simp [hdpR.ne', hdFR.ne']
      have hfb1_eq : (p0 : ℝ) / (dp : ℝ) * ((d.f01 : ℝ) / (dF : ℝ)) + (p1 : ℝ) / (dp : ℝ) * (f11 / (dF : ℝ)) +
          (p2 : ℝ) / (dp : ℝ) * ((d.f21 : ℝ) / (dF : ℝ)) = fb1 / ((dp : ℝ) * (dF : ℝ)) := by
        dsimp only [fb1]; field_simp [hdpR.ne', hdFR.ne']
      have hfb2_eq : (p0 : ℝ) / (dp : ℝ) * ((d.f02 : ℝ) / (dF : ℝ)) + (p1 : ℝ) / (dp : ℝ) * ((d.f12 : ℝ) / (dF : ℝ)) +
          (p2 : ℝ) / (dp : ℝ) * (f22 / (dF : ℝ)) = fb2 / ((dp : ℝ) * (dF : ℝ)) := by
        dsimp only [fb2]; field_simp [hdpR.ne', hdFR.ne']
      have hgoal_eq :
          (1617 * 11 * pW * ps * (dF : ℝ) * (dF : ℝ) * (du : ℝ) * (p3 : ℝ) +
           17600 * ps * (du : ℝ) * ((p0 : ℝ) * c0 + (p1 : ℝ) * c1 + (p2 : ℝ) * c2) -
           35200 * pW * ps * (dF : ℝ) * (fb0 * ((hn : ℝ) + (d2n : ℝ)) + fb1 * (d2n : ℝ)) -
           1600 * (du : ℝ) * (q0 * fb0 * fb0 + q1 * fb1 * fb1 + q2 * fb2 * fb2)) / DEN =
          dualPersp3 ![(d.l0 : ℝ) / (dLam : ℝ), (d.l1 : ℝ) / (dLam : ℝ), (d.l2 : ℝ) / (dLam : ℝ)]
            ![![(-(d.f01 + d.f02) : ℝ) / (dF : ℝ), (d.f01 : ℝ) / (dF : ℝ), (d.f02 : ℝ) / (dF : ℝ)],
              ![(d.f10 : ℝ) / (dF : ℝ), (-(d.f10 + d.f12) : ℝ) / (dF : ℝ), (d.f12 : ℝ) / (dF : ℝ)],
              ![(d.f20 : ℝ) / (dF : ℝ), (d.f21 : ℝ) / (dF : ℝ), (-(d.f20 + d.f21) : ℝ) / (dF : ℝ)]]
            ![((hn + d2n : ℤ) : ℝ) / (du : ℝ), (d2n : ℝ) / (du : ℝ), 0]
            ![(p0 : ℝ) / (dp : ℝ), (p1 : ℝ) / (dp : ℝ), (p2 : ℝ) / (dp : ℝ), (p3 : ℝ) / (dp : ℝ)] := by
        rw [sub_div, sub_div, add_div, ht0, ht1, ht2, ht3, hc0_eq, hc1_eq, hc2_eq, hq0_eq, hq1_eq, hq2_eq]
        unfold dualPersp3 dualC dualQ dualW
        simp only [Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, castSucc_two_3,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
        rw [h1mp3, hW0', hW1', hW2']
        push_cast
        rw [show -((d.f01 : ℝ) + (d.f02 : ℝ)) = f00 from rfl,
            show -((d.f10 : ℝ) + (d.f12 : ℝ)) = f11 from rfl,
            show -((d.f20 : ℝ) + (d.f21 : ℝ)) = f22 from rfl]
        rw [hfb0_eq, hfb1_eq, hfb2_eq]
      have hrhs_eq :
          (3300 : ℝ) * pW * (dp : ℝ) * ps * (dF : ℝ) * (dF : ℝ) * (du : ℝ) / DEN = 3 / 32 := by
        dsimp only [DEN]
        field_simp [hpW.ne', hdpR.ne', hps_pos.ne', hdFR.ne', hduR.ne']
        norm_num
      linarith

/-! ### Part 6: Re-export Pure-Integer 4-Arm Dual Evaluators (from `GaussianBAI.K4.IntDual`) -/

end K4

end GaussianBAI
end
