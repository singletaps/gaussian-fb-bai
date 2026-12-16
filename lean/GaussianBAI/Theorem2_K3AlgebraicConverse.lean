module

public import GaussianBAI.Theorem1_K3RationalConverse

/-!
# Theorem 2: Sharp Algebraic 3-Instance Converse `E*(3) ≤ (13√13 - 46) / 8`

Setting `x = (√13 - 3) / 2` (the positive root of `x^2 + 3x - 1 = 0`),
`c = x - 1/2`, `a₁* = x / 2`, and `u = (1/2 - x) / (1 + x)`, we prove:
1. All three instances `M` are unit-gap.
2. Phase-2 per-arm KL under `μ₂ = u θ₁ + (1 - u) θ₂` is bounded by Phase-1 arm-0 KL
   for both `θ₁` and `θ₂` across all 3 arms.
3. For every budget `n ≥ 1` and every action sequence `A : ℕ → Fin 3`, at least two
   distinct instances incur total predictable KL at most `((13√13 - 46) / 8) * n + 1/8`.
4. `(13√13 - 46) / 8 < 7 / 64 < 1 / 9`.
-/

@[expose] public section
noncomputable section

namespace GaussianBAI

namespace Theorem2

/-- Positive root `x = (√13 - 3) / 2` of `x^2 + 3x - 1 = 0`. -/
def xStar : ℝ := (Real.sqrt 13 - 3) / 2

/-- Sharp 3-instance algebraic exponent `(13√13 - 46) / 8`. -/
def BSharp : ℝ := (13 * Real.sqrt 13 - 46) / 8

/-- Shift parameter `c = x* - 1/2`. -/
def cShift : ℝ := xStar - 1 / 2

/-- Optimal trigger threshold `a₁* = x* / 2`. -/
def a1Star : ℝ := xStar / 2

/-- Optimal Phase-2 mixing weight `u = (1/2 - x*) / (1 + x*)`. -/
def uMix : ℝ := (1 / 2 - xStar) / (1 + xStar)

lemma sqrt13_sq : Real.sqrt 13 ^ 2 = 13 :=
  Real.sq_sqrt (by norm_num)

lemma sqrt13_bounds : (36 / 10 : ℝ) < Real.sqrt 13 ∧ Real.sqrt 13 < 37 / 10 := by
  constructor
  · have h1 : (36 / 10 : ℝ) ^ 2 < 13 := by norm_num
    have h2 : Real.sqrt ((36 / 10 : ℝ) ^ 2) < Real.sqrt 13 :=
      Real.sqrt_lt_sqrt (by positivity) h1
    rwa [Real.sqrt_sq (by norm_num)] at h2
  · have h1 : (13 : ℝ) < (37 / 10 : ℝ) ^ 2 := by norm_num
    have h2 : Real.sqrt 13 < Real.sqrt ((37 / 10 : ℝ) ^ 2) :=
      Real.sqrt_lt_sqrt (by norm_num) h1
    rwa [Real.sqrt_sq (by norm_num)] at h2

lemma xStar_sq : xStar ^ 2 = 1 - 3 * xStar := by
  unfold xStar
  have h := sqrt13_sq
  nlinarith

lemma xStar_bounds : (3 / 10 : ℝ) < xStar ∧ xStar < 7 / 20 := by
  unfold xStar
  have ⟨hlo, hhi⟩ := sqrt13_bounds
  constructor <;> linarith

lemma one_add_xStar_pos : 0 < 1 + xStar := by
  have ⟨hlo, _⟩ := xStar_bounds
  linarith

/-- The three explicit unit-gap instances of Theorem 2. -/
def M : Fin 3 → Fin 3 → ℝ :=
  ![![cShift + 1, cShift, cShift],
    ![-1/2, 1/2, -1/2],
    ![-1/2, -1/2, 1/2]]

/-- Phase-1 Gaussian reference mean `(-x*, 0, 0)`. -/
def mu1 : Fin 3 → ℝ := ![-xStar, 0, 0]

/-- Phase-2 Gaussian reference mean `u θ₁ + (1 - u) θ₂`. -/
def mu2 : Fin 3 → ℝ := fun a => uMix * M 0 a + (1 - uMix) * M 1 a

theorem unitGap : UnitGap M := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [M] <;> linarith

lemma phase1_kl :
    klStep (M 0) mu1 0 = (2 * xStar + 1 / 2) ^ 2 / 2 ∧
    klStep (M 0) mu1 1 = (1 / 2 - xStar) ^ 2 / 2 ∧
    klStep (M 0) mu1 2 = (1 / 2 - xStar) ^ 2 / 2 ∧
    klStep (M 1) mu1 0 = (1 / 2 - xStar) ^ 2 / 2 ∧
    klStep (M 1) mu1 1 = 1 / 8 ∧
    klStep (M 1) mu1 2 = 1 / 8 ∧
    klStep (M 2) mu1 0 = (1 / 2 - xStar) ^ 2 / 2 ∧
    klStep (M 2) mu1 1 = 1 / 8 ∧
    klStep (M 2) mu1 2 = 1 / 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [klStep, M, mu1, cShift] <;> ring

lemma phase2_kl_le_0 : ∀ a : Fin 3, klStep (M 0) mu2 a ≤ (2 * xStar + 1 / 2) ^ 2 / 2 := by
  have hpos : 0 < 1 + xStar := one_add_xStar_pos
  have hne : 1 + xStar ≠ 0 := hpos.ne'
  have ⟨hxlo, hxhi⟩ := xStar_bounds
  have h1u : 1 - uMix = (2 * xStar + 1 / 2) / (1 + xStar) := by
    unfold uMix; field_simp; ring
  intro a
  match a with
  | 0 =>
    have hdiff : M 0 0 - mu2 0 = (1 - uMix) * (1 + xStar) := by
      simp [M, mu2, cShift]; ring
    rw [klStep, hdiff, h1u, div_mul_cancel₀ _ hne]
  | 1 =>
    have hdiff : M 0 1 - mu2 1 = (1 - uMix) * (xStar - 1) := by
      simp [M, mu2, cShift]; ring
    rw [klStep, hdiff, h1u]
    have hsq : ((2 * xStar + 1 / 2) / (1 + xStar) * (xStar - 1)) ^ 2 ≤
        (2 * xStar + 1 / 2) ^ 2 := by
      have hratio : ((xStar - 1) / (1 + xStar)) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (sq_pos_of_pos hpos)]
        nlinarith
      have heq : ((2 * xStar + 1 / 2) / (1 + xStar) * (xStar - 1)) ^ 2 =
          (2 * xStar + 1 / 2) ^ 2 * ((xStar - 1) / (1 + xStar)) ^ 2 := by ring
      rw [heq]
      nlinarith [sq_nonneg (2 * xStar + 1 / 2)]
    linarith
  | 2 =>
    have hdiff : M 0 2 - mu2 2 = (1 - uMix) * xStar := by
      simp [M, mu2, cShift]; ring
    rw [klStep, hdiff, h1u]
    have hsq : ((2 * xStar + 1 / 2) / (1 + xStar) * xStar) ^ 2 ≤
        (2 * xStar + 1 / 2) ^ 2 := by
      have hratio : (xStar / (1 + xStar)) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (sq_pos_of_pos hpos)]
        nlinarith
      have heq : ((2 * xStar + 1 / 2) / (1 + xStar) * xStar) ^ 2 =
          (2 * xStar + 1 / 2) ^ 2 * (xStar / (1 + xStar)) ^ 2 := by ring
      rw [heq]
      nlinarith [sq_nonneg (2 * xStar + 1 / 2)]
    linarith

lemma phase2_kl_le_1 : ∀ a : Fin 3, klStep (M 1) mu2 a ≤ (1 / 2 - xStar) ^ 2 / 2 := by
  have hpos : 0 < 1 + xStar := one_add_xStar_pos
  have hne : 1 + xStar ≠ 0 := hpos.ne'
  have ⟨hxlo, hxhi⟩ := xStar_bounds
  intro a
  match a with
  | 0 =>
    have hdiff : M 1 0 - mu2 0 = -uMix * (1 + xStar) := by
      simp [M, mu2, cShift]; ring
    rw [klStep, hdiff]
    unfold uMix
    have : -((1 / 2 - xStar) / (1 + xStar)) * (1 + xStar) = -(1 / 2 - xStar) := by
      field_simp
    rw [this]
    ring_nf
    exact le_rfl
  | 1 =>
    have hdiff : M 1 1 - mu2 1 = uMix * (1 - xStar) := by
      simp [M, mu2, cShift]; ring
    rw [klStep, hdiff]
    unfold uMix
    have hratio : ((1 - xStar) / (1 + xStar)) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (sq_pos_of_pos hpos)]
      nlinarith
    have heq : ((1 / 2 - xStar) / (1 + xStar) * (1 - xStar)) ^ 2 =
        (1 / 2 - xStar) ^ 2 * ((1 - xStar) / (1 + xStar)) ^ 2 := by ring
    rw [heq]
    nlinarith [sq_nonneg (1 / 2 - xStar)]
  | 2 =>
    have hdiff : M 1 2 - mu2 2 = -uMix * xStar := by
      simp [M, mu2, cShift]; ring
    rw [klStep, hdiff]
    unfold uMix
    have hratio : (xStar / (1 + xStar)) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (sq_pos_of_pos hpos)]
      nlinarith
    have heq : (-((1 / 2 - xStar) / (1 + xStar)) * xStar) ^ 2 =
        (1 / 2 - xStar) ^ 2 * (xStar / (1 + xStar)) ^ 2 := by ring
    rw [heq]
    nlinarith [sq_nonneg (1 / 2 - xStar)]

lemma eq_BSharp_branch1 :
    (1 / 2 - xStar) ^ 2 / 2 +
      ((2 * xStar + 1 / 2) ^ 2 / 2 - (1 / 2 - xStar) ^ 2 / 2) * a1Star = BSharp := by
  have hx2 := xStar_sq
  have h1 : (1 / 2 - xStar) ^ 2 / 2 +
      ((2 * xStar + 1 / 2) ^ 2 / 2 - (1 / 2 - xStar) ^ 2 / 2) * a1Star =
      (13 * xStar - 7 / 2) / 4 := by
    unfold a1Star
    have hx3 : xStar ^ 3 = 10 * xStar - 3 := by nlinarith
    nlinarith
  rw [h1]
  unfold xStar BSharp
  ring

lemma eq_BSharp_branch2 :
    (1 / 8 : ℝ) - ((1 / 8 : ℝ) - (1 / 2 - xStar) ^ 2 / 2) * a1Star = BSharp := by
  have hx2 := xStar_sq
  have h1 : (1 / 8 : ℝ) - ((1 / 8 : ℝ) - (1 / 2 - xStar) ^ 2 / 2) * a1Star =
      (13 * xStar - 7 / 2) / 4 := by
    unfold a1Star
    have hx3 : xStar ^ 3 = 10 * xStar - 3 := by nlinarith
    nlinarith
  rw [h1]
  unfold xStar BSharp
  ring

/-- Core Theorem 2 pathwise converse bound:
for every horizon `n ≥ 1` and every action trajectory `A`, there is a switching time `τ ≤ n`
and two distinct instances `u₁ ≠ u₂` whose total predictable KL cost is at most
`((13√13 - 46) / 8) * n + 1/8`. -/
theorem pathwise_converse (A : ℕ → Fin 3) {n : ℕ} (hn : 1 ≤ n) :
    ∃ τ : ℕ, τ ≤ n ∧
      ∃ u₁ u₂ : Fin 3, u₁ ≠ u₂ ∧
        twoPhaseKL (M u₁) mu1 mu2 n τ A ≤ BSharp * (n : ℝ) + 1 / 8 ∧
        twoPhaseKL (M u₂) mu1 mu2 n τ A ≤ BSharp * (n : ℝ) + 1 / 8 := by
  have hp1 := phase1_kl
  have ⟨hxlo, hxhi⟩ := xStar_bounds
  have ha1_lt : a1Star < 1 := by unfold a1Star; linarith
  have hslope1 : 0 ≤ (2 * xStar + 1 / 2) ^ 2 / 2 - (1 / 2 - xStar) ^ 2 / 2 := by nlinarith
  have hslope2 : 0 ≤ (1 / 8 : ℝ) - (1 / 2 - xStar) ^ 2 / 2 := by nlinarith
  have hslope2_le : (1 / 8 : ℝ) - (1 / 2 - xStar) ^ 2 / 2 ≤ 1 / 8 := by
    nlinarith [sq_nonneg (1 / 2 - xStar)]
  rcases stopping_time_dichotomy A hn ha1_lt with hno | ⟨τ, hτ, hlo, hhi⟩
  · refine ⟨n, le_rfl, 1, 2, by decide, ?_, ?_⟩
    · have h1 : twoPhaseKL (M 1) mu1 mu2 n n A =
          (1 / 2 - xStar) ^ 2 / 2 * (arm0Count A n : ℝ) +
            (1 / 8 : ℝ) * ((n : ℝ) - (arm0Count A n : ℝ)) := by
        unfold twoPhaseKL
        have hcongr : (∑ t ∈ Finset.range n, klStep (M 1) (if t < n then mu1 else mu2) (A t)) =
            ∑ t ∈ Finset.range n, klStep (M 1) mu1 (A t) :=
          Finset.sum_congr rfl fun t ht => by rw [Finset.mem_range] at ht; simp [ht]
        rw [hcongr]
        exact sum_klStep_phase1 hp1.2.2.2.1 hp1.2.2.2.2.1 hp1.2.2.2.2.2.1 A n
      have hb2 := eq_BSharp_branch2
      rw [h1]
      nlinarith
    · have h2 : twoPhaseKL (M 2) mu1 mu2 n n A =
          (1 / 2 - xStar) ^ 2 / 2 * (arm0Count A n : ℝ) +
            (1 / 8 : ℝ) * ((n : ℝ) - (arm0Count A n : ℝ)) := by
        unfold twoPhaseKL
        have hcongr : (∑ t ∈ Finset.range n, klStep (M 2) (if t < n then mu1 else mu2) (A t)) =
            ∑ t ∈ Finset.range n, klStep (M 2) mu1 (A t) :=
          Finset.sum_congr rfl fun t ht => by rw [Finset.mem_range] at ht; simp [ht]
        rw [hcongr]
        exact sum_klStep_phase1 hp1.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2 A n
      have hb2 := eq_BSharp_branch2
      rw [h2]
      nlinarith
  · refine ⟨τ, hτ, 0, 1, by decide, ?_, ?_⟩
    · have h0 := twoPhaseKL_le hp1.1 hp1.2.1 hp1.2.2.1 phase2_kl_le_0 A hτ
      have hb1 := eq_BSharp_branch1
      nlinarith
    · have h1 := twoPhaseKL_le hp1.2.2.2.1 hp1.2.2.2.2.1 hp1.2.2.2.2.2.1 phase2_kl_le_1 A hτ
      have hb2 := eq_BSharp_branch2
      nlinarith

/-- Exact strict ordering `(13√13 - 46) / 8 < 7 / 64 < 1 / 9`. -/
theorem BSharp_lt_7_64 : BSharp < 7 / 64 := by
  unfold BSharp
  have hsq : Real.sqrt 13 ^ 2 = 13 := sqrt13_sq
  have hpos : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg 13
  -- (13√13 - 46)/8 < 7/64  ↔  104 √13 < 375  ↔  140608 < 140625
  nlinarith

theorem BSharp_lt_benchmark3 : BSharp < benchmark 3 :=
  lt_trans BSharp_lt_7_64 Theorem1.rate_lt_benchmark3

end Theorem2

end GaussianBAI
