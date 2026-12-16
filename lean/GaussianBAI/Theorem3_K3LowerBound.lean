module

public import GaussianBAI.Defs
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Theorem 3: Exact Elementary Lower Bound for `K = 3` (`a = 5/12` yields `125/1152`)

For all `p ∈ S_1(5/12) ⊂ Δ_3` and every unit-gap `3 × 3` matrix `M`,
`max_j halfVar p M j ≥ 125 / 1152`, with equality attained at
`p = (5/12, 5/12, 1/6)` and `M_{ij} = r_i + 1_{i=j}` with `r = (0, 0, 1/4)`.

We also export the exact SOS algebraic identities for Cases A and B1, which are
reused directly in Theorems 6 and 9.
-/

@[expose] public section
noncomputable section

namespace GaussianBAI

open Finset
open GaussianBAI.Base

/-- Two-row Cauchy lower bound: for any `a ≠ b` and unit-gap `M`,
`max_{j ∈ {a, b}} halfVar p M j ≥ p a * p b / (2 * (p a + p b))`. -/
lemma halfVar_two_row_cauchy {I : Type} [Fintype I] [DecidableEq I]
    {p : I → ℝ} {M : I → I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hg : UnitGap M) {a b : I} (hab : a ≠ b) (hsum_pos : 0 < p a + p b) :
    ∃ j : I, p a * p b / (2 * (p a + p b)) ≤ halfVar p M j := by
  have h1 : 1 ≤ M a a - M a b := by linarith [hg a b hab]
  have h2 : 1 ≤ M b b - M b a := by linarith [hg b a hab.symm]
  have hsum : 2 ≤ (M a a - M b a) + (M b b - M a b) := by linarith
  by_cases hcmp : 1 ≤ M a a - M b a
  · refine ⟨a, ?_⟩
    have hsq : 1 ≤ (M a a - M b a) ^ 2 := by nlinarith
    have hc := column_ge_two_point (M := M) hp hab a
    have hmul : p a * p b ≤ p a * p b * (M a a - M b a) ^ 2 := by
      nlinarith [mul_nonneg (hp a) (hp b)]
    have hle : p a * p b ≤ (p a + p b) * column p M a := hmul.trans hc
    unfold halfVar
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · refine ⟨b, ?_⟩
    have h2' : 1 ≤ M b b - M a b := by linarith
    have hsq : 1 ≤ (M a b - M b b) ^ 2 := by nlinarith
    have hc := column_ge_two_point (M := M) hp hab b
    have hmul : p a * p b ≤ p a * p b * (M a b - M b b) ^ 2 := by
      nlinarith [mul_nonneg (hp a) (hp b)]
    have hle : p a * p b ≤ (p a + p b) * column p M b := hmul.trans hc
    unfold halfVar
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-- When `moment p ≤ p i + p j` for all `i ≠ j`, the diagonal correction vanishes (`adj = 0`)
and `max_j halfVar p M j ≥ (moment p - 2 ∑ p_i^3 + (moment p)^2) / 2`. -/
lemma halfVar_ge_centered_of_no_bad {I : Type} [Fintype I] [DecidableEq I]
    {p : I → ℝ} {M : I → I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hg : UnitGap M)
    (hnobad : ∀ i j, i ≠ j → moment p ≤ p i + p j) :
    ∃ j : I, (moment p - 2 * (∑ i, p i ^ 3) + (moment p) ^ 2) / 2 ≤ halfVar p M j := by
  have hbad0 : ∀ i j, bad p i j = 0 := by
    intro i j
    unfold bad
    split_ifs with hij
    · rfl
    · exact max_eq_right (by linarith [hnobad i j hij])
  have hadj0 : ∀ i j, adj p i j = 0 := by
    intro i j
    unfold adj
    split_ifs with hij
    · simp [hbad0]
    · simp [hbad0]
  have hdual := Base.dual hp hs hg
  have hce := Base.centered_energy hs
  have hsum : moment p - 2 * (∑ i, p i ^ 3) + (moment p) ^ 2 ≤ ∑ j, p j * column p M j := by
    rw [← hce]
    refine le_trans (le_of_eq ?_) hdual
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hadj0 i j]; ring
  obtain ⟨j, hj⟩ := Base.reach hp hs hsum
  exact ⟨j, by unfold halfVar; linarith⟩

/-- In dimension 3 on the simplex, `(Q - 2 ∑ p_i^3 + Q^2) / 2 = 2 e₂^2 - 3 e₃`. -/
lemma k3_centered_energy_eq (p0 p1 p2 : ℝ) (hsum : p0 + p1 + p2 = 1) :
    let Q := p0 ^ 2 + p1 ^ 2 + p2 ^ 2
    let e2 := p0 * p1 + p1 * p2 + p2 * p0
    let e3 := p0 * p1 * p2
    (Q - 2 * (p0 ^ 3 + p1 ^ 3 + p2 ^ 3) + Q ^ 2) / 2 = 2 * e2 ^ 2 - 3 * e3 := by
  dsimp only
  have hp2 : p2 = 1 - p0 - p1 := by linarith
  subst hp2
  ring

/-- Exact Case A identity (`p0 + p1 + p2 = 1`, `w = ((3*p0 - 1)/2)^2 - (p1 - (1 - p0)/2)^2`):
`(1/2)||H||_p^2 - 125/1152 = (12 p0 - 5)^2 ((12 p0 - 1)^2 - 6) / 1152 + p0 (5 - 12 p0) w + 2 w^2`. -/
lemma k3_caseA_identity (p0 p1 p2 : ℝ) (hsum : p0 + p1 + p2 = 1) :
    let Q := p0 ^ 2 + p1 ^ 2 + p2 ^ 2
    let w := ((3 * p0 - 1) / 2) ^ 2 - (p1 - (1 - p0) / 2) ^ 2
    (Q - 2 * (p0 ^ 3 + p1 ^ 3 + p2 ^ 3) + Q ^ 2) / 2 - 125 / 1152 =
      (12 * p0 - 5) ^ 2 * ((12 * p0 - 1) ^ 2 - 6) / 1152 + p0 * (5 - 12 * p0) * w + 2 * w ^ 2 := by
  dsimp only
  have hp2 : p2 = 1 - p0 - p1 := by linarith
  subst hp2
  ring

/-- Exact Case B1 identity (`p1 = 5/12`, `p0 + p1 + p2 = 1`):
`(1/2)||H||_p^2 - 125/1152 = (6 p0 - 1)^2 (12 p0 - 5)^2 / 2592`. -/
lemma k3_caseB1_identity (p0 p2 : ℝ) (hsum : p0 + 5 / 12 + p2 = 1) :
    let Q := p0 ^ 2 + (5 / 12 : ℝ) ^ 2 + p2 ^ 2
    (Q - 2 * (p0 ^ 3 + (5 / 12 : ℝ) ^ 3 + p2 ^ 3) + Q ^ 2) / 2 - 125 / 1152 =
      (6 * p0 - 1) ^ 2 * (12 * p0 - 5) ^ 2 / 2592 := by
  dsimp only
  have hp2 : p2 = 7 / 12 - p0 := by linarith
  subst hp2
  ring

/-- Helper: sorted `p : Fin 3 → ℝ` satisfies `∀ i ≠ j, moment p ≤ p i + p j` iff `moment p ≤ 1 - p 0`. -/
lemma k3_nobad_of_antitone {p : Fin 3 → ℝ} (hs : ∑ i, p i = 1) (ho : Antitone p)
    (hQ : moment p ≤ 1 - p 0) :
    ∀ i j : Fin 3, i ≠ j → moment p ≤ p i + p j := by
  have hsum : p 0 + p 1 + p 2 = 1 := by
    simpa [Fin.sum_univ_three] using hs
  have h01 : p 1 ≤ p 0 := ho (by decide)
  have h12 : p 2 ≤ p 1 := ho (by decide)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-- Ordered version of Theorem 3 (`p 0 ≥ p 1 ≥ p 2 ≥ 0`). -/
lemma theorem3_ordered {p : Fin 3 → ℝ} {M : Fin 3 → Fin 3 → ℝ}
    (hp : InS1Cut (5 / 12) p) (ho : Antitone p) (hg : UnitGap M) :
    ∃ j : Fin 3, (125 : ℝ) / 1152 ≤ halfVar p M j := by
  have hp0 : 0 ≤ p 0 := hp.1.1 0
  have hp1 : 0 ≤ p 1 := hp.1.1 1
  have hp2 : 0 ≤ p 2 := hp.1.1 2
  have hsum : p 0 + p 1 + p 2 = 1 := by simpa [Fin.sum_univ_three] using hp.1.2
  have h01 : p 1 ≤ p 0 := ho (by decide)
  have h12 : p 2 ≤ p 1 := ho (by decide)
  have hQ_eq : moment p = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    simp [moment, Fin.sum_univ_three]
  have hC_eq : (∑ i : Fin 3, p i ^ 3) = p 0 ^ 3 + p 1 ^ 3 + p 2 ^ 3 := by
    simp [Fin.sum_univ_three]
  by_cases hA : p 0 ≤ 5 / 12
  · -- Case A: p 0 ≤ 5/12
    have hp0_lo : 1 / 3 ≤ p 0 := by linarith
    let w := ((3 * p 0 - 1) / 2) ^ 2 - (p 1 - (1 - p 0) / 2) ^ 2
    have hw_nonneg : 0 ≤ w := by
      have h1 : 0 ≤ p 1 - (1 - p 0) / 2 := by linarith
      have h2 : p 1 - (1 - p 0) / 2 ≤ (3 * p 0 - 1) / 2 := by linarith
      dsimp only [w]
      nlinarith
    have hQ_le : moment p ≤ 1 - p 0 := by
      rw [hQ_eq]
      have hident : 1 - p 0 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) =
          3 * p 0 * (1 - 2 * p 0) + 2 * w := by
        dsimp only [w]
        have hp2_eq : p 2 = 1 - p 0 - p 1 := by linarith
        rw [hp2_eq]; ring
      nlinarith
    obtain ⟨j, hj⟩ := halfVar_ge_centered_of_no_bad hp.1.1 hp.1.2 hg
      (k3_nobad_of_antitone hp.1.2 ho hQ_le)
    refine ⟨j, le_trans ?_ hj⟩
    rw [hQ_eq, hC_eq]
    have hid := k3_caseA_identity (p 0) (p 1) (p 2) hsum
    dsimp only at hid
    have hfac : (3 : ℝ) ≤ (12 * p 0 - 1) ^ 2 - 6 := by nlinarith
    have hterm1 : 0 ≤ (12 * p 0 - 5) ^ 2 * ((12 * p 0 - 1) ^ 2 - 6) / 1152 := by
      have : 0 ≤ (12 * p 0 - 5) ^ 2 * ((12 * p 0 - 1) ^ 2 - 6) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    have hterm2 : 0 ≤ p 0 * (5 - 12 * p 0) * w := by
      have : 0 ≤ p 0 * (5 - 12 * p 0) := mul_nonneg hp0 (by linarith)
      exact mul_nonneg this hw_nonneg
    dsimp only [w] at hterm2 ⊢
    linarith [sq_nonneg (((3 * p 0 - 1) / 2) ^ 2 - (p 1 - (1 - p 0) / 2) ^ 2)]
  · -- Case B: p 0 > 5/12, hence some i has p i = 5/12; since p 2 ≤ 1/3 < 5/12, p 1 = 5/12.
    push Not at hA
    have hp1_eq : p 1 = 5 / 12 := by
      rcases hp.2 with hall | ⟨i, hi⟩
      · exact False.elim (hA.not_ge (hall 0))
      · match i with
        | 0 => linarith
        | 1 => exact hi
        | 2 => linarith
    by_cases hB1 : p 0 ≤ 125 / 276
    · -- Case B1: p 0 ∈ (5/12, 125/276]
      have hQ_le : moment p ≤ 1 - p 0 := by
        rw [hQ_eq]
        have hp2_eq : p 2 = 7 / 12 - p 0 := by linarith
        rw [hp1_eq, hp2_eq]
        have hident : 1 - p 0 - (p 0 ^ 2 + (5 / 12 : ℝ) ^ 2 + (7 / 12 - p 0) ^ 2) =
            (35 + 12 * p 0 - 144 * p 0 ^ 2) / 72 := by ring
        nlinarith
      obtain ⟨j, hj⟩ := halfVar_ge_centered_of_no_bad hp.1.1 hp.1.2 hg
        (k3_nobad_of_antitone hp.1.2 ho hQ_le)
      refine ⟨j, le_trans ?_ hj⟩
      rw [hQ_eq, hC_eq, hp1_eq]
      have hid := k3_caseB1_identity (p 0) (p 2) (by linarith)
      dsimp only at hid
      have hpos : 0 ≤ (6 * p 0 - 1) ^ 2 * (12 * p 0 - 5) ^ 2 / 2592 := by positivity
      linarith
    · -- Case B2: p 0 > 125/276 → 2-row Cauchy bound
      push Not at hB1
      have hpos : 0 < p 0 + p 1 := by linarith
      obtain ⟨j, hj⟩ := halfVar_two_row_cauchy hp.1.1 hg (show (0 : Fin 3) ≠ 1 by decide) hpos
      refine ⟨j, le_trans ?_ hj⟩
      rw [hp1_eq]
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith

/-- **Theorem 3**: On `S_1(5/12) ⊂ Δ_3`, every unit-gap `3 × 3` matrix has a column with
half-variance at least `125 / 1152`. -/
theorem theorem3_k3_lower_bound {p : Fin 3 → ℝ} {M : Fin 3 → Fin 3 → ℝ}
    (hp : InS1Cut (5 / 12) p) (hg : UnitGap M) :
    ∃ j : Fin 3, (125 : ℝ) / 1152 ≤ halfVar p M j := by
  let e : Fin 3 ≃ Fin 3 := Tuple.sortDesc p
  have ho : Antitone (p ∘ e) := Tuple.antitone_sortDesc p
  have hp' : InS1Cut (5 / 12) (p ∘ e) := by
    refine ⟨⟨fun i => hp.1.1 (e i), (e.sum_comp p).trans hp.1.2⟩, ?_⟩
    rcases hp.2 with hall | ⟨i, hi⟩
    · exact Or.inl fun k => hall (e k)
    · exact Or.inr ⟨e.symm i, by simp [hi]⟩
  have hg' : UnitGap (fun i k => M (e i) (e k)) :=
    fun i k hik => hg _ _ (e.injective.ne hik)
  exact exists_halfVar_perm e (theorem3_ordered hp' ho hg')

/-- Exact attainment of `125 / 1152` on `S_1(5/12)` at `p* = (5/12, 5/12, 1/6)` and `M*`. -/
theorem theorem3_attainment :
    let pStar : Fin 3 → ℝ := ![5/12, 5/12, 1/6]
    let MStar : Fin 3 → Fin 3 → ℝ :=
      ![![1, 0, 0],
        ![0, 1, 0],
        ![1/4, 1/4, 5/4]]
    InS1Cut (5 / 12) pStar ∧ UnitGap MStar ∧ ∀ j : Fin 3, halfVar pStar MStar j = 125 / 1152 := by
  dsimp only
  refine ⟨⟨⟨?_, ?_⟩, Or.inl ?_⟩, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three]
  · intro i; fin_cases i <;> norm_num
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  · intro j; fin_cases j <;> norm_num [halfVar, column, Fin.sum_univ_three]

end GaussianBAI
