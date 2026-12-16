module

public import GaussianBAI.Defs
public import GaussianBAI.Theorem3_K3LowerBound
public import GaussianBAI.Certs.Thm4BernData
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Lemma 1 & Theorem 4: Generalized Asymmetric Doubly-Centered Bound and `K = 4` Static Bound

- **Lemma 1 (`asymmetric_doubly_centered_bound`)**: For arbitrary simplex weights
  `p, lam ∈ Δ_I`, any unit-gap matrix `M`, and any symmetric non-negative flux `w`
  dominating `p_i lam_j (Q - lam_i - p_j)` off-diagonal, we prove
  `∃ j, (‖H^(λ)‖_{p,λ}^2 - ‖D^(λ)‖_{p,λ}^2) / 2 ≤ halfVar p M j`.
- **Theorem 4 (`theorem4_k4_static_bound`)**: For all `p ∈ S_1(3/10) ⊂ Δ_4` and all
  unit-gap `4 × 4` matrices `M`, `∃ j, 2107 / 22500 ≤ halfVar p M j`.
-/

@[expose] public section
noncomputable section

namespace GaussianBAI

open Finset
open GaussianBAI.Base
open GaussianBAI.Bernstein
open GaussianBAI.Certs.Thm4

/-! ### Lemma 1: Generalized Asymmetric Doubly-Centered Bound -/

section Lemma1

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Inner product energy `Q(p, lam) = ∑_k p_k lam_k`. -/
def asymQ (p lam : I → ℝ) : ℝ := ∑ k, p k * lam k

/-- Asymmetric doubly-centered matrix `H^(λ)_{ij} = 1_{i=j} - λ_i - p_j + Q`. -/
def asymH (p lam : I → ℝ) (i j : I) : ℝ :=
  (if i = j then (1 : ℝ) else 0) - lam i - p j + asymQ p lam

/-- Flux correction numerator `d_{ij}` built from symmetric off-diagonal weights `w_{ij}`. -/
def asymFlux (w : I → I → ℝ) (i j : I) : ℝ :=
  if i = j then ∑ k, w i k else -w i j

/-- Normalized correction matrix `D^(λ)_{ij} = d_{ij} / (p_i λ_j)` (0 when `p_i λ_j = 0`). -/
def asymD (p lam : I → ℝ) (w : I → I → ℝ) (i j : I) : ℝ :=
  if p i * lam j = 0 then 0 else asymFlux w i j / (p i * lam j)

private lemma asymH_col_sum {p lam : I → ℝ} (hp : ∑ i, p i = 1) (j : I) :
    ∑ i, p i * asymH p lam i j = 0 := by
  simp only [asymH, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, ← sum_mul, hp, one_mul]
  unfold asymQ
  ring

private lemma asymH_row_sum {p lam : I → ℝ} (hlam : ∑ j, lam j = 1) (i : I) :
    ∑ j, lam j * asymH p lam i j = 0 := by
  simp only [asymH, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
    mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true, ← sum_mul, hlam, one_mul]
  unfold asymQ
  have hc : ∑ x, lam x * p x = ∑ x, p x * lam x :=
    sum_congr rfl fun x _ => mul_comm _ _
  linarith

private lemma asym_mul_D {p lam : I → ℝ} {w : I → I → ℝ}
    (hw_sym : ∀ i j, w i j = w j i)
    (hw_zero : ∀ i j, p i * lam j = 0 → w i j = 0)
    (i j : I) :
    p i * lam j * asymD p lam w i j = asymFlux w i j := by
  unfold asymD
  split_ifs with h0
  · rw [mul_zero]
    symm
    unfold asymFlux
    split_ifs with hij
    · subst hij
      apply sum_eq_zero
      intro k _
      rcases mul_eq_zero.mp h0 with hpi | hli
      · exact hw_zero i k (by simp [hpi])
      · rw [hw_sym i k]
        exact hw_zero k i (by simp [hli])
    · simp [hw_zero i j h0]
  · exact mul_div_cancel₀ _ h0

private lemma asym_centered_energy {p lam : I → ℝ}
    (hp : ∑ i, p i = 1) (hlam : ∑ j, lam j = 1) :
    (∑ i, ∑ j, p i * lam j * asymH p lam i j ^ 2) =
      asymQ p lam - (∑ i, p i * lam i ^ 2) - (∑ i, p i ^ 2 * lam i) + asymQ p lam ^ 2 := by
  have hvanish (u v : I → ℝ) :
      ∑ i, ∑ j, p i * lam j * asymH p lam i j * (u i + v j) = 0 := by
    simp_rw [mul_add, sum_add_distrib]
    have h1 : ∑ i, ∑ j, p i * lam j * asymH p lam i j * u i = 0 := by
      apply sum_eq_zero; intro i _
      have heq : ∑ j, p i * lam j * asymH p lam i j * u i =
          (p i * u i) * ∑ j, lam j * asymH p lam i j := by
        rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
      rw [heq, asymH_row_sum hlam i, mul_zero]
    have h2 : ∑ i, ∑ j, p i * lam j * asymH p lam i j * v j = 0 := by
      rw [sum_comm]
      apply sum_eq_zero; intro j _
      have heq : ∑ i, p i * lam j * asymH p lam i j * v j =
          (lam j * v j) * ∑ i, p i * asymH p lam i j := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
      rw [heq, asymH_col_sum hp j, mul_zero]
    rw [h1, h2, add_zero]
  have hterm (i j : I) :
      p i * lam j * asymH p lam i j ^ 2 =
        (if i = j then p i * lam i * (1 - lam i - p i + asymQ p lam) else 0) +
          p i * lam j * asymH p lam i j * (-lam i + (asymQ p lam - p j)) := by
    by_cases hij : i = j
    · subst hij; simp [asymH]; ring
    · simp [asymH, hij]; ring
  simp_rw [hterm, sum_add_distrib]
  rw [hvanish (fun i => -lam i) (fun j => asymQ p lam - p j), add_zero]
  simp only [sum_ite_eq, mem_univ, ite_true]
  have hf (i : I) :
      p i * lam i * (1 - lam i - p i + asymQ p lam) =
        p i * lam i - p i * lam i ^ 2 - p i ^ 2 * lam i + p i * lam i * asymQ p lam := by ring
  simp_rw [hf, sum_add_distrib, sum_sub_distrib, ← sum_mul]
  unfold asymQ
  ring

/-- **Lemma 1 (Generalized Asymmetric Doubly-Centered Bound):**
Under any simplex weights `p, lam ∈ Δ_I`, any unit-gap matrix `M`, and any symmetric
flux `w` satisfying `w i i = 0`, `w i j = 0` whenever `p i * lam j = 0`, and
`p i * lam j * (Q - lam i - p j) ≤ w i j` for `i ≠ j`, there exists a column `j` with
`(‖H^(λ)‖_{p,λ}^2 - ‖D^(λ)‖_{p,λ}^2) / 2 ≤ halfVar p M j`. -/
theorem asymmetric_doubly_centered_bound
    {p lam : I → ℝ} {M : I → I → ℝ} {w : I → I → ℝ}
    (hp : Simplex p) (hlam : Simplex lam) (hg : UnitGap M)
    (hw_diag : ∀ i, w i i = 0)
    (hw_sym : ∀ i j, w i j = w j i)
    (hw_zero : ∀ i j, p i * lam j = 0 → w i j = 0)
    (hw_dom : ∀ i j, i ≠ j → p i * lam j * (asymQ p lam - lam i - p j) ≤ w i j) :
    ∃ j : I,
      ((asymQ p lam - (∑ i, p i * lam i ^ 2) - (∑ i, p i ^ 2 * lam i) + asymQ p lam ^ 2) -
        ∑ i, ∑ j, p i * lam j * asymD p lam w i j ^ 2) / 2 ≤ halfVar p M j := by
  let F (i j : I) := asymH p lam i j + asymD p lam w i j
  have hF_row (i : I) : ∑ j, p i * lam j * F i j = 0 := by
    have h1 : ∑ j, p i * lam j * F i j =
        p i * (∑ j, lam j * asymH p lam i j) + ∑ j, asymFlux w i j := by
      simp_rw [F, mul_add, sum_add_distrib, asym_mul_D hw_sym hw_zero, mul_sum]
      congr 1; refine sum_congr rfl fun j _ => by ring
    rw [h1, asymH_row_sum hlam.2 i, mul_zero, zero_add]
    have hflux : ∑ j, asymFlux w i j = (∑ k, w i k) - ∑ j, w i j := by
      have ht (j : I) : asymFlux w i j = (if i = j then ∑ k, w i k else 0) -
          (if i = j then 0 else w i j) := by
        unfold asymFlux; split_ifs <;> ring
      simp_rw [ht, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · subst hij; exact (hw_diag i).symm
      · rfl
    linarith
  have hF_col (j : I) : ∑ i, p i * lam j * F i j = 0 := by
    have h1 : ∑ i, p i * lam j * F i j =
        lam j * (∑ i, p i * asymH p lam i j) + ∑ i, asymFlux w i j := by
      simp_rw [F, mul_add, sum_add_distrib, asym_mul_D hw_sym hw_zero, mul_sum]
      congr 1; refine sum_congr rfl fun i _ => by ring
    rw [h1, asymH_col_sum hp.2 j, mul_zero, zero_add]
    have hflux : ∑ i, asymFlux w i j = (∑ k, w j k) - ∑ i, w i j := by
      have ht (i : I) : asymFlux w i j = (if i = j then ∑ k, w i k else 0) -
          (if i = j then 0 else w i j) := by
        unfold asymFlux; split_ifs <;> ring
      simp_rw [ht, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      split_ifs with hij
      · subst hij; exact (hw_diag i).symm
      · rfl
    have hsym_sum : ∑ i, w i j = ∑ k, w j k := sum_congr rfl fun i _ => hw_sym i j
    linarith
  let u (i : I) := M i i - 1 + lam i - asymQ p lam
  let v (j : I) := p j - ∑ k, p k * M k j
  have hvanish : ∑ i, ∑ j, p i * lam j * F i j * (u i + v j) = 0 := by
    simp_rw [mul_add, sum_add_distrib]
    have h1 : ∑ i, ∑ j, p i * lam j * F i j * u i = 0 := by
      apply sum_eq_zero; intro i _
      rw [← sum_mul, hF_row i, zero_mul]
    have h2 : ∑ i, ∑ j, p i * lam j * F i j * v j = 0 := by
      rw [sum_comm]
      apply sum_eq_zero; intro j _
      rw [← sum_mul, hF_col j, zero_mul]
    rw [h1, h2, add_zero]
  have hmain : (∑ i, ∑ j, p i * lam j * (asymH p lam i j ^ 2 - asymD p lam w i j ^ 2)) ≤
      ∑ j, lam j * column p M j := by
    unfold column
    simp_rw [mul_sum]
    rw [sum_comm (f := fun j i => lam j * (p i * (M i j - ∑ k, p k * M k j) ^ 2))]
    have hstep :
        (∑ i, ∑ j, p i * lam j * (asymH p lam i j ^ 2 - asymD p lam w i j ^ 2)) =
        (∑ i, ∑ j, p i * lam j * (asymH p lam i j ^ 2 - asymD p lam w i j ^ 2)) +
          2 * (∑ i, ∑ j, p i * lam j * F i j * (u i + v j)) := by
      rw [hvanish, mul_zero, add_zero]
    rw [hstep]
    simp_rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    let y := M i j - ∑ k, p k * M k j
    have hsign : 0 ≤ (p i * lam j * F i j) * (y - asymH p lam i j - (u i + v j)) := by
      by_cases hij : i = j
      · subst hij
        have hzero : y - asymH p lam i i - (u i + v i) = 0 := by
          dsimp only [y, u, v]; simp [asymH]; ring
        rw [hzero, mul_zero]
      · apply mul_nonneg_of_nonpos_of_nonpos
        · have hF_val : p i * lam j * F i j =
              p i * lam j * (asymQ p lam - lam i - p j) - w i j := by
            dsimp only [F]
            rw [mul_add, asym_mul_D hw_sym hw_zero]
            simp only [asymH, asymFlux, hij, ite_false]
            ring
          linarith [hw_dom i j hij]
        · have hgap : y - asymH p lam i j - (u i + v j) = M i j - M i i + 1 := by
            dsimp only [y, u, v]; simp [asymH, hij]; ring
          linarith [hg i j hij]
    have hsq : 0 ≤ p i * lam j * (y - F i j) ^ 2 :=
      mul_nonneg (mul_nonneg (hp.1 i) (hlam.1 j)) (sq_nonneg _)
    have hid :
        lam j * (p i * y ^ 2) -
          (p i * lam j * (asymH p lam i j ^ 2 - asymD p lam w i j ^ 2) +
            2 * (p i * lam j * F i j * (u i + v j))) =
        p i * lam j * (y - F i j) ^ 2 +
          2 * ((p i * lam j * F i j) * (y - asymH p lam i j - (u i + v j))) := by
      dsimp only [F]; ring
    linarith
  have hsplit : (∑ i, ∑ j, p i * lam j * (asymH p lam i j ^ 2 - asymD p lam w i j ^ 2)) =
      (∑ i, ∑ j, p i * lam j * asymH p lam i j ^ 2) -
        (∑ i, ∑ j, p i * lam j * asymD p lam w i j ^ 2) := by
    simp_rw [mul_sub, sum_sub_distrib]
  rw [hsplit, asym_centered_energy hp.2 hlam.2] at hmain
  obtain ⟨j, hj⟩ := reach_weighted hlam hmain
  exact ⟨j, by unfold halfVar; linarith⟩

end Lemma1

/-! ### Theorem 4: Four-case proof on `S_1(3/10) ⊂ Δ_4` -/

namespace Theorem4

/-- **Case 1 (`max_i p_i ≤ 3/10`):**
By symmetric orthogonal decomposition around `1/4`, `halfVar ≥ 3/32 - (8/9) u^3 (1 - u) ≥ 2107/22500`. -/
private lemma case1 {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hp : Simplex p) (ho : Antitone p) (hg : UnitGap M) (hcap : p 0 ≤ 3 / 10) :
    ∃ j : Fin 4, (2107 : ℝ) / 22500 ≤ halfVar p M j := by
  have hp0 : 0 ≤ p 0 := hp.1 0
  have hp1 : 0 ≤ p 1 := hp.1 1
  have hp2 : 0 ≤ p 2 := hp.1 2
  have hp3 : 0 ≤ p 3 := hp.1 3
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.2
  have h01 : p 1 ≤ p 0 := ho (by decide)
  have h12 : p 2 ≤ p 1 := ho (by decide)
  have h23 : p 3 ≤ p 2 := ho (by decide)
  have hQ_eq : moment p = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
    simp [moment, Fin.sum_univ_four]
  have hC_eq : (∑ i : Fin 4, p i ^ 3) = p 0 ^ 3 + p 1 ^ 3 + p 2 ^ 3 + p 3 ^ 3 := by
    simp [Fin.sum_univ_four]
  have hQ_le : moment p ≤ 3 / 10 := by
    rw [hQ_eq]
    nlinarith
  have hnobad : ∀ i j : Fin 4, i ≠ j → moment p ≤ p i + p j := by
    have h23_ge : 2 / 5 ≤ p 2 + p 3 := by linarith
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  obtain ⟨j, hj⟩ := halfVar_ge_centered_of_no_bad hp.1 hp.2 hg hnobad
  refine ⟨j, le_trans ?_ hj⟩
  rw [hQ_eq, hC_eq]
  let u := p 0 - 1 / 4
  let y2 := p 1 - (1 / 4 - u / 3)
  let y3 := p 2 - (1 / 4 - u / 3)
  let y4 := p 3 - (1 / 4 - u / 3)
  let r2 := y2 ^ 2 + y3 ^ 2 + y4 ^ 2
  let s := (y3 - y4) ^ 2 / 2
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu1 : u ≤ 1 / 20 := by dsimp only [u]; linarith
  have hy_sum : y2 + y3 + y4 = 0 := by dsimp only [u, y2, y3, y4]; linarith
  have hy2_ge : 0 ≤ y2 := by dsimp only [u, y2, y3, y4]; linarith
  have hy2_le : y2 ≤ 4 / 3 * u := by dsimp only [u, y2]; linarith
  have hs0 : 0 ≤ s := by dsimp only [s]; positivity
  have hr2_0 : 0 ≤ r2 := by dsimp only [r2]; positivity
  have hmain_id :
      (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 -
        2 * (p 0 ^ 3 + p 1 ^ 3 + p 2 ^ 3 + p 3 ^ 3) +
        (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) ^ 2) / 2 -
      (3 / 32 - 8 / 9 * u ^ 3 * (1 - u)) =
      r2 ^ 2 / 2 + 4 / 3 * u ^ 2 * r2 +
        3 / 4 * y2 ^ 2 * (2 * u - y2) + (u + 3 / 2 * y2) * s := by
    have hp0_e : p 0 = 1 / 4 + u := by dsimp only [u]; ring
    have hp1_e : p 1 = 1 / 4 - u / 3 + y2 := by dsimp only [y2]; ring
    have hp2_e : p 2 = 1 / 4 - u / 3 + y3 := by dsimp only [y3]; ring
    have hp3_e : p 3 = 1 / 4 - u / 3 - y2 - y3 := by dsimp only [u, y2, y3]; linarith
    have hy4_e : y4 = -y2 - y3 := by linarith
    dsimp only [r2, s]
    rw [hp0_e, hp1_e, hp2_e, hp3_e, hy4_e]
    ring
  have hnonneg :
      0 ≤ r2 ^ 2 / 2 + 4 / 3 * u ^ 2 * r2 +
        3 / 4 * y2 ^ 2 * (2 * u - y2) + (u + 3 / 2 * y2) * s := by
    have h1 : 0 ≤ 2 * u - y2 := by linarith
    have h2 : 0 ≤ u + 3 / 2 * y2 := by linarith
    positivity
  have hpoly_u : (2107 : ℝ) / 22500 ≤ 3 / 32 - 8 / 9 * u ^ 3 * (1 - u) := by
    have hfac : (3 / 32 - 8 / 9 * u ^ 3 * (1 - u)) - 2107 / 22500 =
        (1 / 20 - u) * (19 / 9000 + 38 / 900 * u + 38 / 45 * u ^ 2 - 8 / 9 * u ^ 3) := by ring
    have hpos : 0 ≤ 19 / 9000 + 38 / 900 * u + 38 / 45 * u ^ 2 - 8 / 9 * u ^ 3 := by
      have : 8 / 9 * u ^ 3 ≤ 8 / 9 * (1 / 20) * u ^ 2 := by
        nlinarith only [hu0, hu1, sq_nonneg u]
      nlinarith only [hu0, sq_nonneg u, this]
    have hmul := mul_nonneg (show 0 ≤ 1 / 20 - u by linarith) hpos
    linarith
  linarith

/-- **Case 3 (`p 0 ≥ p 1 ≥ p 2 = 3/10 ≥ p 3 ≥ 0`):**
Homogenizing on the `(a, b, c)` simplex gives `Q ≤ 17/50`, `‖H‖^2/2 ≥ 97/1000`,
and `(1 - p 0) loss(p) / 2 ≤ 21/31250`, yielding `≥ 12041/125000 > 3/32 > 2107/22500`. -/
private lemma case3 {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hp : Simplex p) (ho : Antitone p) (hg : UnitGap M) (hp2_eq : p 2 = 3 / 10) :
    ∃ j : Fin 4, (2107 : ℝ) / 22500 ≤ halfVar p M j := by
  have hp0 : 0 ≤ p 0 := hp.1 0
  have hp1 : 0 ≤ p 1 := hp.1 1
  have hp3 : 0 ≤ p 3 := hp.1 3
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.2
  have h01 : p 1 ≤ p 0 := ho (by decide)
  have h12 : p 2 ≤ p 1 := ho (by decide)
  have h23 : p 3 ≤ p 2 := ho (by decide)
  let a := 20 * (p 1 - 3 / 10)
  let b := 10 * (p 0 - p 1)
  let c := 10 * p 3
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have hc : 0 ≤ c := by dsimp only [c]; linarith
  have habc : a + b + c = 1 := by dsimp only [a, b, c]; linarith
  have hp0_e : p 0 = 3 / 10 + a / 20 + b / 10 := by dsimp only [a, b]; ring
  have hp1_e : p 1 = 3 / 10 + a / 20 := by dsimp only [a]; ring
  have hp3_e : p 3 = c / 10 := by dsimp only [c]; ring
  have hQ_eq : moment p = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
    simp [moment, Fin.sum_univ_four]
  have hC_eq : (∑ i : Fin 4, p i ^ 3) = p 0 ^ 3 + p 1 ^ 3 + p 2 ^ 3 + p 3 ^ 3 := by
    simp [Fin.sum_univ_four]
  have hQ_le : moment p ≤ 17 / 50 := by
    rw [hQ_eq, hp0_e, hp1_e, hp2_eq, hp3_e]
    have hid : 200 * (17 / 50 - ((3 / 10 + a / 20 + b / 10) ^ 2 + (3 / 10 + a / 20) ^ 2 +
        (3 / 10) ^ 2 + (c / 10) ^ 2)) =
        a ^ 2 + 2 * a * b + 16 * a * c + 16 * b * c + 12 * c ^ 2 := by
      have hc_eq : c = 1 - a - b := by linarith
      rw [hc_eq]; ring
    have hpos : 0 ≤ a ^ 2 + 2 * a * b + 16 * a * c + 16 * b * c + 12 * c ^ 2 := by positivity
    linarith
  have hH_ge : (97 : ℝ) / 1000 ≤ (moment p - 2 * (∑ i, p i ^ 3) + moment p ^ 2) / 2 := by
    rw [hQ_eq, hC_eq, hp0_e, hp1_e, hp2_eq, hp3_e]
    have haux :
        let q := (3 / 10 + a / 20 + b / 10) ^ 2 + (3 / 10 + a / 20) ^ 2 + (3 / 10) ^ 2 + (c / 10) ^ 2
        let s3 := (3 / 10 + a / 20 + b / 10) ^ 3 + (3 / 10 + a / 20) ^ 3 + (3 / 10) ^ 3 + (c / 10) ^ 3
        160000 * ((q - 2 * s3 + q ^ 2) / 2 - 97 / 1000) =
        2218 * a ^ 4 + 8872 * a ^ 3 * b + 5400 * a ^ 3 * c + 13136 * a ^ 2 * b ^ 2 +
          16200 * a ^ 2 * b * c + 4448 * a ^ 2 * c ^ 2 + 8528 * a * b ^ 3 +
          15920 * a * b ^ 2 * c + 8896 * a * b * c ^ 2 + 1280 * a * c ^ 3 +
          2048 * b ^ 4 + 5120 * b ^ 3 * c + 4352 * b ^ 2 * c ^ 2 + 1280 * b * c ^ 3 +
          32 * c ^ 4 := by
      have hc_eq : c = 1 - a - b := by linarith
      dsimp only
      rw [hc_eq]
      ring
    dsimp only at haux
    have hpos : 0 ≤ 2218 * a ^ 4 + 8872 * a ^ 3 * b + 5400 * a ^ 3 * c +
        13136 * a ^ 2 * b ^ 2 + 16200 * a ^ 2 * b * c + 4448 * a ^ 2 * c ^ 2 +
        8528 * a * b ^ 3 + 15920 * a * b ^ 2 * c + 8896 * a * b * c ^ 2 +
        1280 * a * c ^ 3 + 2048 * b ^ 4 + 5120 * b ^ 3 * c +
        4352 * b ^ 2 * c ^ 2 + 1280 * b * c ^ 3 + 32 * c ^ 4 := by positivity
    linarith
  have hge310 : ∀ k : Fin 4, k ≠ 3 → 3 / 10 ≤ p k := by
    intro k hk
    match k with
    | 0 => linarith
    | 1 => linarith
    | 2 => linarith
    | 3 => exact False.elim (hk rfl)
  have hbad_zero : ∀ i j : Fin 4, i ≠ 3 → j ≠ 3 → bad p i j = 0 := by
    intro i j hi hj
    unfold bad
    split_ifs with hij
    · rfl
    · exact max_eq_right (by linarith [hge310 i hi, hge310 j hj])
  have hbad_ub : ∀ i j : Fin 4, 0 ≤ bad p i j ∧ bad p i j ≤ 1 / 25 := by
    intro i j
    unfold bad
    split_ifs with hij
    · constructor <;> norm_num
    · constructor
      · exact le_max_right _ _
      · apply max_le _ (by norm_num)
        by_cases hi3 : i = 3
        · have hj3 : j ≠ 3 := fun h => hij (hi3.trans h.symm)
          linarith [hp.1 i, hge310 j hj3]
        · linarith [hge310 i hi3, hp.1 j]
  have hloss_le : loss p ≤ 3 * (4 / 10) * (1 / 25) ^ 2 := by
    have hterm : ∀ i j : Fin 4, p j * bad p i j ^ 2 ≤
        if i = j then 0 else if i ≠ 3 ∧ j ≠ 3 then 0 else p j * (1 / 25 : ℝ) ^ 2 := by
      intro i j
      split_ifs with h1 h2
      · subst h1; simp [bad]
      · rw [hbad_zero i j h2.1 h2.2]; simp
      · have ⟨hb0, hb1⟩ := hbad_ub i j
        have hsq : bad p i j ^ 2 ≤ (1 / 25 : ℝ) ^ 2 := by nlinarith only [hb0, hb1]
        exact mul_le_mul_of_nonneg_left hsq (hp.1 j)
    have hle1 : loss p ≤ ∑ i : Fin 4, ∑ j : Fin 4,
        (if i = j then (0 : ℝ) else if i ≠ 3 ∧ j ≠ 3 then 0 else p j * (1 / 25 : ℝ) ^ 2) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j
    have hsum_val : (∑ i : Fin 4, ∑ j : Fin 4,
        (if i = j then (0 : ℝ) else if i ≠ 3 ∧ j ≠ 3 then 0 else p j * (1 / 25 : ℝ) ^ 2)) =
        (p 0 + p 1 + p 2 + 3 * p 3) * (1 / 25 : ℝ) ^ 2 := by
      simp [Fin.sum_univ_four]; ring
    rw [hsum_val] at hle1
    have hp3_le : p 3 ≤ 1 / 10 := by linarith
    have h410 : p 0 + p 1 + p 2 + 3 * p 3 ≤ 3 * (4 / 10) := by linarith
    nlinarith only [hle1, h410]
  have hproj := Base.projection_bound hp.1 hp.2 (k := 0) (fun i => ho (Fin.zero_le i)) hg
  have h1mp0 : 1 - p 0 ≤ 7 / 10 := by linarith
  have h1mp0_pos : 0 ≤ 1 - p 0 := by linarith
  have hloss_nonneg : 0 ≤ loss p :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hp.1 j) (sq_nonneg _)
  have hprod : (1 - p 0) * loss p ≤ 7 / 10 * (3 * (4 / 10) * (1 / 25) ^ 2) :=
    mul_le_mul h1mp0 hloss_le hloss_nonneg (by norm_num)
  have hfinal : (2107 : ℝ) / 22500 * 2 ≤ ∑ j, p j * column p M j := by
    linarith
  obtain ⟨j, hj⟩ := Base.reach hp.1 hp.2 hfinal
  exact ⟨j, by unfold halfVar; linarith⟩

/-- Shared upper bound on `p 1 * alpha * ∑_{i,j} p_i lam_j D_{ij}^2` for Case 4b (`p 1 = 3/10`). -/
private lemma case4b_D2_bound
    {p0 p2 p3 alpha l1 A B : ℝ}
    (hp0_pos : 0 < p0) (hp2_pos : 0 < p2) (hp3_ge : 0 ≤ p3)
    (halpha_pos : 0 < alpha) (hl1_pos : 0 < l1) :
    let p : Fin 4 → ℝ := ![p0, 3 / 10, p2, p3]
    let lam : Fin 4 → ℝ := ![l1, l1, alpha * p2, alpha * p3]
    let w : Fin 4 → Fin 4 → ℝ :=
      ![![0, 0, 0, 0],
        ![0, 0, 0, p3 * l1 * B],
        ![0, 0, 0, alpha * p2 * p3 * A],
        ![0, p3 * l1 * B, alpha * p2 * p3 * A, 0]]
    (3 / 10 : ℝ) * alpha * (∑ i : Fin 4, ∑ j : Fin 4, p i * lam j * asymD p lam w i j ^ 2) ≤
      alpha * p3 ^ 2 * l1 * B ^ 2 +
      (3 / 10 : ℝ) * alpha ^ 2 * p3 ^ 2 * A ^ 2 +
      (3 / 10 : ℝ) * (l1 * B + alpha * p2 * A) ^ 2 +
      p3 * l1 ^ 2 * B ^ 2 +
      (3 / 10 : ℝ) * alpha * p3 * l1 * B ^ 2 +
      2 * (3 / 10 : ℝ) * alpha ^ 2 * p2 * p3 * A ^ 2 := by
  dsimp only
  by_cases hp3_0 : p3 = 0
  · subst hp3_0
    have hD0 : ∀ i j : Fin 4,
        asymD ![p0, 3 / 10, p2, 0] ![l1, l1, alpha * p2, alpha * 0]
          ![![0, 0, 0, 0], ![0, 0, 0, 0 * l1 * B],
            ![0, 0, 0, alpha * p2 * 0 * A], ![0, 0 * l1 * B, alpha * p2 * 0 * A, 0]] i j = 0 := by
      intro i j
      unfold asymD asymFlux
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four]
    simp_rw [hD0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sum_const_zero, mul_zero]
    have hnonneg : 0 ≤ (3 / 10 : ℝ) * (l1 * B + alpha * p2 * A) ^ 2 := by positivity
    linarith
  · have hp3_pos : 0 < p3 := lt_of_le_of_ne hp3_ge (Ne.symm hp3_0)
    have hsum_eq :
        (3 / 10 : ℝ) * alpha *
          (∑ i : Fin 4, ∑ j : Fin 4,
            (![p0, 3 / 10, p2, p3] i) * (![l1, l1, alpha * p2, alpha * p3] j) *
              asymD ![p0, 3 / 10, p2, p3] ![l1, l1, alpha * p2, alpha * p3]
                ![![0, 0, 0, 0], ![0, 0, 0, p3 * l1 * B],
                  ![0, 0, 0, alpha * p2 * p3 * A], ![0, p3 * l1 * B, alpha * p2 * p3 * A, 0]] i j ^ 2) =
        alpha * p3 ^ 2 * l1 * B ^ 2 +
        (3 / 10 : ℝ) * alpha ^ 2 * p3 ^ 2 * A ^ 2 +
        (3 / 10 : ℝ) * (l1 * B + alpha * p2 * A) ^ 2 +
        p3 * l1 ^ 2 * B ^ 2 +
        (3 / 10 : ℝ) * alpha * p3 * l1 * B ^ 2 +
        2 * (3 / 10 : ℝ) * alpha ^ 2 * p2 * p3 * A ^ 2 := by
      have hne00 : p0 * l1 ≠ 0 := by positivity
      have hne02 : p0 * (alpha * p2) ≠ 0 := by positivity
      have hne03 : p0 * (alpha * p3) ≠ 0 := by positivity
      have hne11 : (3 / 10 : ℝ) * l1 ≠ 0 := by positivity
      have hne12 : (3 / 10 : ℝ) * (alpha * p2) ≠ 0 := by positivity
      have hne13 : (3 / 10 : ℝ) * (alpha * p3) ≠ 0 := by positivity
      have hne21 : p2 * l1 ≠ 0 := by positivity
      have hne22 : p2 * (alpha * p2) ≠ 0 := by positivity
      have hne23 : p2 * (alpha * p3) ≠ 0 := by positivity
      have hne31 : p3 * l1 ≠ 0 := by positivity
      have hne32 : p3 * (alpha * p2) ≠ 0 := by positivity
      have hne33 : p3 * (alpha * p3) ≠ 0 := by positivity
      simp only [Fin.sum_univ_four, asymD, asymFlux,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons,
        hne00, hne02, hne03, hne11, hne12, hne13, hne21, hne22, hne23, hne31, hne32, hne33,
        ite_false, ite_true, Fin.isValue]
      have h01 : (0 : Fin 4) ≠ 1 := by decide
      have h02 : (0 : Fin 4) ≠ 2 := by decide
      have h03 : (0 : Fin 4) ≠ 3 := by decide
      have h10 : (1 : Fin 4) ≠ 0 := by decide
      have h12 : (1 : Fin 4) ≠ 2 := by decide
      have h13 : (1 : Fin 4) ≠ 3 := by decide
      have h20 : (2 : Fin 4) ≠ 0 := by decide
      have h21 : (2 : Fin 4) ≠ 1 := by decide
      have h23 : (2 : Fin 4) ≠ 3 := by decide
      have h30 : (3 : Fin 4) ≠ 0 := by decide
      have h31 : (3 : Fin 4) ≠ 1 := by decide
      have h32 : (3 : Fin 4) ≠ 2 := by decide
      simp only [h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32, ite_false]
      field_simp
      ring
    linarith

set_option maxHeartbeats 600000 in
/-- **Case 4b, Subdomain I (`p 1 = 3/10`, `p 0 ∈ [3/10, 4/10]`):**
Verified via Lemma 1 + pure-kernel 2D Bernstein certificates (`Certs.Thm4`). -/
private lemma case4b_subI {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hp : Simplex p) (ho : Antitone p) (hg : UnitGap M)
    (hp1_eq : p 1 = 3 / 10) (hp0_lo : 3 / 10 ≤ p 0) (hp0_hi : p 0 ≤ 4 / 10) :
    ∃ j : Fin 4, (2107 : ℝ) / 22500 ≤ halfVar p M j := by
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.2
  have h12 : p 2 ≤ p 1 := ho (by decide)
  have h23 : p 3 ≤ p 2 := ho (by decide)
  let u := 10 * (p 0 - 3 / 10)
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith
  have hspan_pos : 0 < 3 / 10 - (4 / 10 - u / 10) / 2 := by linarith
  let v := (p 2 - (4 / 10 - u / 10) / 2) / (3 / 10 - (4 / 10 - u / 10) / 2)
  have hv0 : 0 ≤ v := div_nonneg (by dsimp only [u]; linarith) hspan_pos.le
  have hv1 : v ≤ 1 := (div_le_one hspan_pos).mpr (by dsimp only [u]; linarith)
  have hp0_e : p 0 = 3 / 10 + u / 10 := by dsimp only [u]; ring
  have hp2_e : p 2 = (4 / 10 - u / 10) / 2 + v * (3 / 10 - (4 / 10 - u / 10) / 2) := by
    dsimp only [v]; rw [div_mul_cancel₀ _ hspan_pos.ne']; ring
  have hp3_e : p 3 = 7 / 10 - p 0 - p 2 := by linarith
  let alpha := 29 / 20 - 3 / 2 * p 0
  let s := alpha * (7 / 10 - p 0)
  let l1 := (1 - s) / 2
  let lam : Fin 4 → ℝ := ![l1, l1, alpha * p 2, alpha * p 3]
  have halpha_pos : 0 < alpha := by dsimp only [alpha]; linarith
  have halpha_le : alpha ≤ 1 := by dsimp only [alpha]; linarith
  have hl1_pos : 0 < l1 := by dsimp only [l1, s, alpha]; nlinarith
  have hp0_pos : 0 < p 0 := by linarith
  have hp2_pos : 0 < p 2 := by rw [hp2_e]; nlinarith
  have hp3_ge : 0 ≤ p 3 := hp.1 3
  have hlam : Simplex lam := by
    refine ⟨?_, ?_⟩
    · intro i
      match i with
      | 0 => simp [lam]; exact hl1_pos.le
      | 1 => simp [lam]; exact hl1_pos.le
      | 2 => simp [lam]; exact mul_nonneg halpha_pos.le hp2_pos.le
      | 3 => simp [lam]; exact mul_nonneg halpha_pos.le hp3_ge
    · simp only [lam, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      dsimp only [l1, s]; rw [hp3_e]; ring
  let A := u / 40 + 3 / 50 * u * v
  let B := u * v / 25
  let w : Fin 4 → Fin 4 → ℝ :=
    ![![0, 0, 0, 0],
      ![0, 0, 0, p 3 * l1 * B],
      ![0, 0, 0, alpha * p 2 * p 3 * A],
      ![0, p 3 * l1 * B, alpha * p 2 * p 3 * A, 0]]
  have hQ_val : asymQ p lam = p 0 * l1 + 3 / 10 * l1 + alpha * p 2 ^ 2 + alpha * p 3 ^ 2 := by
    simp only [asymQ, lam, Fin.sum_univ_four, hp1_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hnonneg_negH (P : List (List ℤ)) (hc : 0 ≤ evalPoly2D P u v) (x : ℝ)
      (hmatch : 4000 * (-x) = evalPoly2D P u v) : x ≤ 0 := by linarith
  have hdom : ∀ i j : Fin 4, i ≠ j → p i * lam j * (asymQ p lam - lam i - p j) ≤ w i j := by
    intro i j hij
    have hp3_0 : 0 ≤ p 3 := hp.1 3
    have hA_ge : asymQ p lam - alpha * p 2 - p 3 ≤ A := by
      have hc := cert_A1_slack hu0 hu1 hv0 hv1
      have hm : 4000 * (A - (asymQ p lam - alpha * p 2 - p 3)) = evalPoly2D P_A1_slack u v := by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]
        dsimp only [A, l1, s, alpha, evalPoly2D, evalPoly1D, P_A1_slack]; ring
      linarith
    have hB_ge : asymQ p lam - alpha * p 3 - 3 / 10 ≤ B := by
      have hc := cert_B1_slack hu0 hu1 hv0 hv1
      have hm : 4000 * (B - (asymQ p lam - alpha * p 3 - 3 / 10)) = evalPoly2D P_B1_slack u v := by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]
        dsimp only [B, l1, s, alpha, evalPoly2D, evalPoly1D, P_B1_slack]; ring
      linarith
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact False.elim (hij rfl)
    | 0, 1 =>
      have hle : asymQ p lam - l1 - 3 / 10 ≤ 0 := hnonneg_negH P_negH_I_0_1 (cert_negH_I_0_1 hu0 hu1 hv0 hv1) _ (by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]; dsimp only [l1, s, alpha, evalPoly2D, evalPoly1D, P_negH_I_0_1]; ring)
      simp only [w, lam, hp1_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    | 0, 2 =>
      have hle : asymQ p lam - l1 - p 2 ≤ 0 := hnonneg_negH P_negH_I_0_2 (cert_negH_I_0_2 hu0 hu1 hv0 hv1) _ (by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]; dsimp only [l1, s, alpha, evalPoly2D, evalPoly1D, P_negH_I_0_2]; ring)
      simp only [w, lam, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    | 0, 3 =>
      have hle : asymQ p lam - l1 - p 3 ≤ 0 := hnonneg_negH P_negH_I_0_3 (cert_negH_I_0_3 hu0 hu1 hv0 hv1) _ (by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]; dsimp only [l1, s, alpha, evalPoly2D, evalPoly1D, P_negH_I_0_3]; ring)
      simp only [w, lam, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    | 1, 0 =>
      have hle : asymQ p lam - l1 - p 0 ≤ 0 := hnonneg_negH P_negH_I_1_0 (cert_negH_I_1_0 hu0 hu1 hv0 hv1) _ (by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]; dsimp only [l1, s, alpha, evalPoly2D, evalPoly1D, P_negH_I_1_0]; ring)
      simp only [w, lam, hp1_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    | 1, 2 =>
      have hle : asymQ p lam - l1 - p 2 ≤ 0 := hnonneg_negH P_negH_I_1_2 (cert_negH_I_1_2 hu0 hu1 hv0 hv1) _ (by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]; dsimp only [l1, s, alpha, evalPoly2D, evalPoly1D, P_negH_I_1_2]; ring)
      simp only [w, lam, hp1_eq, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    | 1, 3 =>
      have hle : asymQ p lam - l1 - p 3 ≤ 0 := hnonneg_negH P_negH_I_1_3 (cert_negH_I_1_3 hu0 hu1 hv0 hv1) _ (by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]; dsimp only [l1, s, alpha, evalPoly2D, evalPoly1D, P_negH_I_1_3]; ring)
      simp only [w, lam, hp1_eq, Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have hw_ge : 0 ≤ p 3 * l1 * B := mul_nonneg (mul_nonneg hp3_0 hl1_pos.le) (by dsimp only [B]; positivity)
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (mul_nonneg halpha_pos.le hp3_0)) hle) hw_ge
    | 2, 0 =>
      have hle : asymQ p lam - alpha * p 2 - p 0 ≤ 0 := hnonneg_negH P_negH_I_2_0 (cert_negH_I_2_0 hu0 hu1 hv0 hv1) _ (by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]; dsimp only [l1, s, alpha, evalPoly2D, evalPoly1D, P_negH_I_2_0]; ring)
      simp only [w, lam, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    | 2, 1 =>
      have hle : asymQ p lam - alpha * p 2 - 3 / 10 ≤ 0 := hnonneg_negH P_negH_I_2_1 (cert_negH_I_2_1 hu0 hu1 hv0 hv1) _ (by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]; dsimp only [l1, s, alpha, evalPoly2D, evalPoly1D, P_negH_I_2_1]; ring)
      simp only [w, lam, hp1_eq, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp2_pos.le hl1_pos.le) hle
    | 2, 3 =>
      simp only [w, lam, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have hmul := mul_le_mul_of_nonneg_left hA_ge (show 0 ≤ p 2 * (alpha * p 3) by positivity)
      linarith
    | 3, 0 =>
      have hle : asymQ p lam - alpha * p 3 - p 0 ≤ 0 := hnonneg_negH P_negH_I_3_0 (cert_negH_I_3_0 hu0 hu1 hv0 hv1) _ (by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]; dsimp only [l1, s, alpha, evalPoly2D, evalPoly1D, P_negH_I_3_0]; ring)
      simp only [w, lam, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp3_0 hl1_pos.le) hle
    | 3, 1 =>
      simp only [w, lam, hp1_eq, Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact mul_le_mul_of_nonneg_left hB_ge (mul_nonneg hp3_0 hl1_pos.le)
    | 3, 2 =>
      simp only [w, lam, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have hle : asymQ p lam - alpha * p 3 - p 2 ≤ A := by
        have hdiff : (asymQ p lam - alpha * p 2 - p 3) - (asymQ p lam - alpha * p 3 - p 2) =
            (1 - alpha) * (p 2 - p 3) := by ring
        have hnonneg : 0 ≤ (1 - alpha) * (p 2 - p 3) := mul_nonneg (by linarith) (by linarith)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ p 3 * (alpha * p 2) by positivity)
      linarith
  have hw_diag : ∀ i, w i i = 0 := by intro i; fin_cases i <;> simp [w]
  have hw_sym : ∀ i j, w i j = w j i := by intro i j; fin_cases i <;> fin_cases j <;> simp [w]
  have hw_zero : ∀ i j, p i * lam j = 0 → w i j = 0 := by
    intro i j h0
    match i, j with
    | 1, 3 =>
      simp only [lam, hp1_eq, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0
      have hp3_0 : p 3 = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · norm_num at h
        · rcases mul_eq_zero.mp h with ha | hp3
          · exact False.elim (halpha_pos.ne' ha)
          · exact hp3
      simp [w, hp3_0]
    | 3, 1 =>
      simp only [lam, Matrix.cons_val_one] at h0
      have hp3_0 : p 3 = 0 := by
        rcases mul_eq_zero.mp h0 with hp3 | hl
        · exact hp3
        · exact False.elim (hl1_pos.ne' hl)
      simp [w, hp3_0]
    | 2, 3 =>
      simp only [lam, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0
      have hp3_0 : p 3 = 0 := by
        rcases mul_eq_zero.mp h0 with hp2 | h
        · exact False.elim (hp2_pos.ne' hp2)
        · rcases mul_eq_zero.mp h with ha | hp3
          · exact False.elim (halpha_pos.ne' ha)
          · exact hp3
      simp [w, hp3_0]
    | 3, 2 =>
      simp only [lam, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0
      have hp3_0 : p 3 = 0 := by
        rcases mul_eq_zero.mp h0 with hp3 | h
        · exact hp3
        · rcases mul_eq_zero.mp h with ha | hp2
          · exact False.elim (halpha_pos.ne' ha)
          · exact False.elim (hp2_pos.ne' hp2)
      simp [w, hp3_0]
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 2, 0 | 3, 0 | 1, 1 | 1, 2 | 2, 1 | 2, 2 | 3, 3 =>
      simp [w]
  obtain ⟨j, hj⟩ := asymmetric_doubly_centered_bound hp hlam hg hw_diag hw_sym hw_zero hdom
  refine ⟨j, le_trans ?_ hj⟩
  have hp_vec : p = ![p 0, 3 / 10, p 2, p 3] := by
    ext i; fin_cases i <;> simp [hp1_eq]
  have hD2 := case4b_D2_bound (A := A) (B := B) hp0_pos hp2_pos (hp.1 3) halpha_pos hl1_pos
  rw [← hp_vec] at hD2
  have hmain := cert_main_I hu0 hu1 hv0 hv1
  have hmatch :
      48000000000 * ((3 / 10 : ℝ) * alpha *
        ((asymQ p lam - (∑ i, p i * lam i ^ 2) - (∑ i, p i ^ 2 * lam i) + asymQ p lam ^ 2) -
          2 * (2107 / 22500 : ℝ)) -
        (alpha * p 3 ^ 2 * l1 * B ^ 2 +
         (3 / 10 : ℝ) * alpha ^ 2 * p 3 ^ 2 * A ^ 2 +
         (3 / 10 : ℝ) * (l1 * B + alpha * p 2 * A) ^ 2 +
         p 3 * l1 ^ 2 * B ^ 2 +
         (3 / 10 : ℝ) * alpha * p 3 * l1 * B ^ 2 +
         2 * (3 / 10 : ℝ) * alpha ^ 2 * p 2 * p 3 * A ^ 2)) =
      evalPoly2D P_main_I u v := by
    simp only [Fin.sum_univ_four, lam, hp1_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hQ_val, hp3_e, hp0_e, hp2_e]
    dsimp only [A, B, l1, s, alpha, evalPoly2D, evalPoly1D, P_main_I]
    ring
  have hscale_pos : 0 < (3 / 10 : ℝ) * alpha := by positivity
  nlinarith only [hD2, hmain, hmatch, hscale_pos]

set_option maxHeartbeats 600000 in
/-- **Case 4b, Subdomain II (`p 1 = 3/10`, `p 0 ∈ [4/10, 1/2]`):**
Verified via Lemma 1 + pure-kernel 2D Bernstein certificates (`Certs.Thm4`). -/
private lemma case4b_subII {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hp : Simplex p) (ho : Antitone p) (hg : UnitGap M)
    (hp1_eq : p 1 = 3 / 10) (hp0_lo : 4 / 10 ≤ p 0) (hp0_hi : p 0 ≤ 1 / 2) :
    ∃ j : Fin 4, (2107 : ℝ) / 22500 ≤ halfVar p M j := by
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.2
  have h23 : p 3 ≤ p 2 := ho (by decide)
  let u := 10 * (p 0 - 4 / 10)
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith
  have hspan_pos : 0 < (3 / 10 - u / 10) / 2 := by linarith
  let v := (p 2 - (3 / 10 - u / 10) / 2) / ((3 / 10 - u / 10) / 2)
  have hv0 : 0 ≤ v := div_nonneg (by dsimp only [u]; linarith) hspan_pos.le
  have hv1 : v ≤ 1 := (div_le_one hspan_pos).mpr (by dsimp only [u]; linarith [hp.1 3])
  have hp0_e : p 0 = 4 / 10 + u / 10 := by dsimp only [u]; ring
  have hp2_e : p 2 = (3 / 10 - u / 10) / 2 + v * ((3 / 10 - u / 10) / 2) := by
    dsimp only [v]; rw [div_mul_cancel₀ _ hspan_pos.ne']; ring
  have hp3_e : p 3 = 7 / 10 - p 0 - p 2 := by linarith
  let alpha := 29 / 20 - 3 / 2 * p 0
  let s := alpha * (7 / 10 - p 0)
  let l1 := (1 - s) / 2
  let lam : Fin 4 → ℝ := ![l1, l1, alpha * p 2, alpha * p 3]
  have halpha_pos : 0 < alpha := by dsimp only [alpha]; linarith
  have halpha_le : alpha ≤ 1 := by dsimp only [alpha]; linarith
  have hl1_pos : 0 < l1 := by dsimp only [l1, s, alpha]; nlinarith
  have hp0_pos : 0 < p 0 := by linarith
  have hp2_pos : 0 < p 2 := by rw [hp2_e]; nlinarith
  have hp3_ge : 0 ≤ p 3 := hp.1 3
  have hlam : Simplex lam := by
    refine ⟨?_, ?_⟩
    · intro i
      match i with
      | 0 => simp [lam]; exact hl1_pos.le
      | 1 => simp [lam]; exact hl1_pos.le
      | 2 => simp [lam]; exact mul_nonneg halpha_pos.le hp2_pos.le
      | 3 => simp [lam]; exact mul_nonneg halpha_pos.le hp3_ge
    · simp only [lam, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      dsimp only [l1, s]; rw [hp3_e]; ring
  have hQ_val : asymQ p lam = p 0 * l1 + 3 / 10 * l1 + alpha * p 2 ^ 2 + alpha * p 3 ^ 2 := by
    simp only [asymQ, lam, Fin.sum_univ_four, hp1_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  let A := asymQ p lam - alpha * p 2 - p 3
  let B := (1 + u) * v / 25
  let w : Fin 4 → Fin 4 → ℝ :=
    ![![0, 0, 0, 0],
      ![0, 0, 0, p 3 * l1 * B],
      ![0, 0, 0, alpha * p 2 * p 3 * A],
      ![0, p 3 * l1 * B, alpha * p 2 * p 3 * A, 0]]
  have hnonneg_negH (P : List (List ℤ)) (hc : 0 ≤ evalPoly2D P u v) (x : ℝ)
      (hmatch : 4000 * (-x) = evalPoly2D P u v) : x ≤ 0 := by linarith
  have hdom : ∀ i j : Fin 4, i ≠ j → p i * lam j * (asymQ p lam - lam i - p j) ≤ w i j := by
    intro i j hij
    have hp3_0 : 0 ≤ p 3 := hp.1 3
    have hB_ge : asymQ p lam - alpha * p 3 - 3 / 10 ≤ B := by
      have hc := cert_B2_slack hu0 hu1 hv0 hv1
      have hm : 4000 * (B - (asymQ p lam - alpha * p 3 - 3 / 10)) = evalPoly2D P_B2_slack u v := by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]
        dsimp only [B, l1, s, alpha, evalPoly2D, evalPoly1D, P_B2_slack]; ring
      linarith
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact False.elim (hij rfl)
    | 0, 1 =>
      have hle : asymQ p lam - l1 - 3 / 10 ≤ 0 := hnonneg_negH P_negH_II_0_1 (cert_negH_II_0_1 hu0 hu1 hv0 hv1) _ (by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]; dsimp only [l1, s, alpha, evalPoly2D, evalPoly1D, P_negH_II_0_1]; ring)
      simp only [w, lam, hp1_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    | 0, 2 =>
      have hle : asymQ p lam - l1 - p 2 ≤ 0 := hnonneg_negH P_negH_II_0_2 (cert_negH_II_0_2 hu0 hu1 hv0 hv1) _ (by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]; dsimp only [l1, s, alpha, evalPoly2D, evalPoly1D, P_negH_II_0_2]; ring)
      simp only [w, lam, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    | 0, 3 =>
      have hle : asymQ p lam - l1 - p 3 ≤ 0 := hnonneg_negH P_negH_II_0_3 (cert_negH_II_0_3 hu0 hu1 hv0 hv1) _ (by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]; dsimp only [l1, s, alpha, evalPoly2D, evalPoly1D, P_negH_II_0_3]; ring)
      simp only [w, lam, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    | 1, 0 =>
      have hle : asymQ p lam - l1 - p 0 ≤ 0 := hnonneg_negH P_negH_II_1_0 (cert_negH_II_1_0 hu0 hu1 hv0 hv1) _ (by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]; dsimp only [l1, s, alpha, evalPoly2D, evalPoly1D, P_negH_II_1_0]; ring)
      simp only [w, lam, hp1_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    | 1, 2 =>
      have hle : asymQ p lam - l1 - p 2 ≤ 0 := hnonneg_negH P_negH_II_1_2 (cert_negH_II_1_2 hu0 hu1 hv0 hv1) _ (by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]; dsimp only [l1, s, alpha, evalPoly2D, evalPoly1D, P_negH_II_1_2]; ring)
      simp only [w, lam, hp1_eq, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    | 1, 3 =>
      have hle : asymQ p lam - l1 - p 3 ≤ 0 := hnonneg_negH P_negH_II_1_3 (cert_negH_II_1_3 hu0 hu1 hv0 hv1) _ (by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]; dsimp only [l1, s, alpha, evalPoly2D, evalPoly1D, P_negH_II_1_3]; ring)
      simp only [w, lam, hp1_eq, Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have hw_ge : 0 ≤ p 3 * l1 * B := mul_nonneg (mul_nonneg hp3_0 hl1_pos.le) (by dsimp only [B]; positivity)
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (mul_nonneg halpha_pos.le hp3_0)) hle) hw_ge
    | 2, 0 =>
      have hle : asymQ p lam - alpha * p 2 - p 0 ≤ 0 := hnonneg_negH P_negH_II_2_0 (cert_negH_II_2_0 hu0 hu1 hv0 hv1) _ (by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]; dsimp only [l1, s, alpha, evalPoly2D, evalPoly1D, P_negH_II_2_0]; ring)
      simp only [w, lam, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    | 2, 1 =>
      have hle : asymQ p lam - alpha * p 2 - 3 / 10 ≤ 0 := hnonneg_negH P_negH_II_2_1 (cert_negH_II_2_1 hu0 hu1 hv0 hv1) _ (by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]; dsimp only [l1, s, alpha, evalPoly2D, evalPoly1D, P_negH_II_2_1]; ring)
      simp only [w, lam, hp1_eq, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp2_pos.le hl1_pos.le) hle
    | 2, 3 =>
      simp only [w, lam, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      dsimp only [A]
      linarith [show p 2 * (alpha * p 3) * (asymQ p lam - alpha * p 2 - p 3) =
        alpha * p 2 * p 3 * (asymQ p lam - alpha * p 2 - p 3) by ring]
    | 3, 0 =>
      have hle : asymQ p lam - alpha * p 3 - p 0 ≤ 0 := hnonneg_negH P_negH_II_3_0 (cert_negH_II_3_0 hu0 hu1 hv0 hv1) _ (by
        rw [hQ_val, hp3_e, hp0_e, hp2_e]; dsimp only [l1, s, alpha, evalPoly2D, evalPoly1D, P_negH_II_3_0]; ring)
      simp only [w, lam, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp3_0 hl1_pos.le) hle
    | 3, 1 =>
      simp only [w, lam, hp1_eq, Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact mul_le_mul_of_nonneg_left hB_ge (mul_nonneg hp3_0 hl1_pos.le)
    | 3, 2 =>
      simp only [w, lam, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have hle : asymQ p lam - alpha * p 3 - p 2 ≤ A := by
        dsimp only [A]
        have hdiff : (asymQ p lam - alpha * p 2 - p 3) - (asymQ p lam - alpha * p 3 - p 2) =
            (1 - alpha) * (p 2 - p 3) := by ring
        have hnonneg : 0 ≤ (1 - alpha) * (p 2 - p 3) := mul_nonneg (by linarith) (by linarith)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ p 3 * (alpha * p 2) by positivity)
      linarith
  have hw_diag : ∀ i, w i i = 0 := by intro i; fin_cases i <;> simp [w]
  have hw_sym : ∀ i j, w i j = w j i := by intro i j; fin_cases i <;> fin_cases j <;> simp [w]
  have hw_zero : ∀ i j, p i * lam j = 0 → w i j = 0 := by
    intro i j h0
    match i, j with
    | 1, 3 =>
      simp only [lam, hp1_eq, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0
      have hp3_0 : p 3 = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · norm_num at h
        · rcases mul_eq_zero.mp h with ha | hp3
          · exact False.elim (halpha_pos.ne' ha)
          · exact hp3
      simp [w, hp3_0]
    | 3, 1 =>
      simp only [lam, Matrix.cons_val_one] at h0
      have hp3_0 : p 3 = 0 := by
        rcases mul_eq_zero.mp h0 with hp3 | hl
        · exact hp3
        · exact False.elim (hl1_pos.ne' hl)
      simp [w, hp3_0]
    | 2, 3 =>
      simp only [lam, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0
      have hp3_0 : p 3 = 0 := by
        rcases mul_eq_zero.mp h0 with hp2 | h
        · exact False.elim (hp2_pos.ne' hp2)
        · rcases mul_eq_zero.mp h with ha | hp3
          · exact False.elim (halpha_pos.ne' ha)
          · exact hp3
      simp [w, hp3_0]
    | 3, 2 =>
      simp only [lam, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0
      have hp3_0 : p 3 = 0 := by
        rcases mul_eq_zero.mp h0 with hp3 | h
        · exact hp3
        · rcases mul_eq_zero.mp h with ha | hp2
          · exact False.elim (halpha_pos.ne' ha)
          · exact False.elim (hp2_pos.ne' hp2)
      simp [w, hp3_0]
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 2, 0 | 3, 0 | 1, 1 | 1, 2 | 2, 1 | 2, 2 | 3, 3 =>
      simp [w]
  obtain ⟨j, hj⟩ := asymmetric_doubly_centered_bound hp hlam hg hw_diag hw_sym hw_zero hdom
  refine ⟨j, le_trans ?_ hj⟩
  have hp_vec : p = ![p 0, 3 / 10, p 2, p 3] := by
    ext i; fin_cases i <;> simp [hp1_eq]
  have hD2 := case4b_D2_bound (A := A) (B := B) hp0_pos hp2_pos (hp.1 3) halpha_pos hl1_pos
  rw [← hp_vec] at hD2
  have hmain := cert_main_II hu0 hu1 hv0 hv1
  have hmatch :
      19200000000000 * ((3 / 10 : ℝ) * alpha *
        ((asymQ p lam - (∑ i, p i * lam i ^ 2) - (∑ i, p i ^ 2 * lam i) + asymQ p lam ^ 2) -
          2 * (2107 / 22500 : ℝ)) -
        (alpha * p 3 ^ 2 * l1 * B ^ 2 +
         (3 / 10 : ℝ) * alpha ^ 2 * p 3 ^ 2 * A ^ 2 +
         (3 / 10 : ℝ) * (l1 * B + alpha * p 2 * A) ^ 2 +
         p 3 * l1 ^ 2 * B ^ 2 +
         (3 / 10 : ℝ) * alpha * p 3 * l1 * B ^ 2 +
         2 * (3 / 10 : ℝ) * alpha ^ 2 * p 2 * p 3 * A ^ 2)) =
      evalPoly2D P_main_II u v := by
    simp only [Fin.sum_univ_four, lam, hp1_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    dsimp only [A]
    rw [hQ_val, hp3_e, hp0_e, hp2_e]
    dsimp only [B, l1, s, alpha, evalPoly2D, evalPoly1D, P_main_II]
    ring
  have hscale_pos : 0 < (3 / 10 : ℝ) * alpha := by positivity
  nlinarith only [hD2, hmain, hmatch, hscale_pos]

/-- Ordered version of Theorem 4 (`p 0 ≥ p 1 ≥ p 2 ≥ p 3 ≥ 0`). -/
lemma theorem4_ordered {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hp : InS1Cut (3 / 10) p) (ho : Antitone p) (hg : UnitGap M) :
    ∃ j : Fin 4, (2107 : ℝ) / 22500 ≤ halfVar p M j := by
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.1.2
  have h01 : p 1 ≤ p 0 := ho (by decide)
  have h12 : p 2 ≤ p 1 := ho (by decide)
  have h23 : p 3 ≤ p 2 := ho (by decide)
  by_cases h1 : p 0 ≤ 3 / 10
  · exact case1 hp.1 ho hg h1
  · push Not at h1
    rcases hp.2 with hall | ⟨i, hi⟩
    · exact False.elim (h1.not_ge (hall 0))
    · match i with
      | 0 => linarith
      | 3 => linarith
      | 2 => exact case3 hp.1 ho hg hi
      | 1 =>
        by_cases h4a : 1 / 2 ≤ p 0
        · have hpos : 0 < p 0 + p 1 := by linarith
          obtain ⟨j, hj⟩ := halfVar_two_row_cauchy hp.1.1 hg (show (0 : Fin 4) ≠ 1 by decide) hpos
          refine ⟨j, le_trans ?_ hj⟩
          rw [hi]
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
        · push Not at h4a
          by_cases hI : p 0 ≤ 4 / 10
          · exact case4b_subI hp.1 ho hg hi h1.le hI
          · exact case4b_subII hp.1 ho hg hi (le_of_not_ge hI) h4a.le

/-- **Theorem 4**: On `S_1(3/10) ⊂ Δ_4`, every unit-gap `4 × 4` matrix has a column with
half-variance at least `2107 / 22500`. -/
theorem theorem4_k4_static_bound {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hp : InS1Cut (3 / 10) p) (hg : UnitGap M) :
    ∃ j : Fin 4, (2107 : ℝ) / 22500 ≤ halfVar p M j := by
  let e : Fin 4 ≃ Fin 4 := Tuple.sortDesc p
  have ho : Antitone (p ∘ e) := Tuple.antitone_sortDesc p
  have hp' : InS1Cut (3 / 10) (p ∘ e) := by
    refine ⟨⟨fun i => hp.1.1 (e i), (e.sum_comp p).trans hp.1.2⟩, ?_⟩
    rcases hp.2 with hall | ⟨i, hi⟩
    · exact Or.inl fun k => hall (e k)
    · exact Or.inr ⟨e.symm i, by simp [hi]⟩
  have hg' : UnitGap (fun i k => M (e i) (e k)) :=
    fun i k hik => hg _ _ (e.injective.ne hik)
  exact exists_halfVar_perm e (theorem4_ordered hp' ho hg')

end Theorem4

end GaussianBAI
