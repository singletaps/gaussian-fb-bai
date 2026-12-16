module

public import GaussianBAI.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Proposition 1: Static Symmetric Convex-Duality Obstruction for `K = 4`

Let `C₁ ⊂ Δ₄` be any nonempty closed (hence compact) convex set of probability
weights on `Fin 4` that is symmetric in the three non-optimal arms `{1, 2, 3}`
and satisfies the terminal error bound `sup_{p ∈ C₁} ⟨p, X⟩ ≥ X_{(2)}` for all `X ∈ ℝ⁴`
(in particular at `X = (1, 1, 0, 0)`, so `∃ r ∈ C₁, r 0 + r 1 = 1`).

We prove that in BOTH regimes (`sup_{p ∈ C₁} p 0 > 1/4` and `sup_{p ∈ C₁} p 0 ≤ 1/4`),
there exist an active weight vector `p ∈ C₁` and an explicit unit-gap shifted
matrix `M_{ij} = r_i + 1_{i = j}` such that EVERY column `j : Fin 4` satisfies
`halfVar p M j < 3 / 32`.
-/

@[expose] public section
noncomputable section

namespace GaussianBAI

namespace Prop1

open Finset

/-- Shifted unit-gap matrix `M_{ij} = r i + 1_{i = j}`. -/
def shifted4 (r : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  r i + if i = j then 1 else 0

lemma shifted4_unitGap (r : Fin 4 → ℝ) : UnitGap (shifted4 r) := by
  intro i j hij
  simp [shifted4, hij]

/-- **Proposition 1, Half 1 (`a > 1/4`):**
At `p = (a, (1-a)/3, (1-a)/3, (1-a)/3)` and `r = (-(4a-1)/(12a), 0, 0, 0)`,
all four columns have exact half-variance `3/32 - (4a - 1)^3 / (288 a) < 3/32`. -/
theorem half1_exact {a : ℝ} (ha_gt : 1 / 4 < a) (ha_le : a ≤ 1) :
    let p : Fin 4 → ℝ := ![a, (1 - a) / 3, (1 - a) / 3, (1 - a) / 3]
    let r : Fin 4 → ℝ := ![-(4 * a - 1) / (12 * a), 0, 0, 0]
    Simplex p ∧ UnitGap (shifted4 r) ∧
      (∀ j : Fin 4, halfVar p (shifted4 r) j = 3 / 32 - (4 * a - 1) ^ 3 / (288 * a)) ∧
      (∀ j : Fin 4, halfVar p (shifted4 r) j < 3 / 32) := by
  have ha_pos : 0 < a := by linarith
  have ha_ne : a ≠ 0 := ha_pos.ne'
  dsimp only
  have hval : ∀ j : Fin 4,
      halfVar ![a, (1 - a) / 3, (1 - a) / 3, (1 - a) / 3]
        (shifted4 ![-(4 * a - 1) / (12 * a), 0, 0, 0]) j =
        3 / 32 - (4 * a - 1) ^ 3 / (288 * a) := by
    intro j
    fin_cases j <;> dsimp only <;>
      simp only [halfVar, Base.column, shifted4, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
      norm_num <;> field_simp <;> ring
  refine ⟨⟨?_, ?_⟩, shifted4_unitGap _, hval, ?_⟩
  · intro i; fin_cases i <;> dsimp only <;> simp <;> linarith
  · simp [Fin.sum_univ_four]; ring
  · intro j
    rw [hval j]
    have hpos : 0 < (4 * a - 1) ^ 3 / (288 * a) :=
      div_pos (pow_pos (by linarith) 3) (by positivity)
    linarith

/-- **Proposition 1, Half 2 (`p₀ ∈ [0, 1/4]`, `p₁ = 5/8`, `p₂ = p₃ = (3/8 - p₀)/2`):**
At `r = (-7 p₀^2, -3/25 - p₀/2 - 16 p₀^2 / 5, 0, 0)`, exact degree-6 Bernstein expansion
proves `halfVar p M j ≤ 3/32 - 1812/1024000 < 3/32` for all `j : Fin 4`. -/
theorem half2_exact {p0 : ℝ} (hp0_lo : 0 ≤ p0) (hp0_hi : p0 ≤ 1 / 4) :
    let p : Fin 4 → ℝ := ![p0, 5 / 8, (3 / 8 - p0) / 2, (3 / 8 - p0) / 2]
    let r : Fin 4 → ℝ := ![-7 * p0 ^ 2, -3 / 25 - p0 / 2 - 16 / 5 * p0 ^ 2, 0, 0]
    Simplex p ∧ UnitGap (shifted4 r) ∧
      (∀ j : Fin 4, halfVar p (shifted4 r) j < 3 / 32) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, shifted4_unitGap _, ?_⟩
  · intro i; fin_cases i <;> dsimp only <;> simp <;> linarith
  · simp [Fin.sum_univ_four]; ring
  · intro j
    let u : ℝ := 4 * p0
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have hp0_eq : p0 = u / 4 := by dsimp only [u]; ring
    have hsum6 : (1 - u) ^ 6 + 6 * u * (1 - u) ^ 5 + 15 * u ^ 2 * (1 - u) ^ 4 +
        20 * u ^ 3 * (1 - u) ^ 3 + 15 * u ^ 4 * (1 - u) ^ 2 + 6 * u ^ 5 * (1 - u) + u ^ 6 = 1 := by
      have : ((1 - u) + u) ^ 6 = 1 := by ring
      linarith [show ((1 - u) + u) ^ 6 =
        (1 - u) ^ 6 + 6 * u * (1 - u) ^ 5 + 15 * u ^ 2 * (1 - u) ^ 4 +
        20 * u ^ 3 * (1 - u) ^ 3 + 15 * u ^ 4 * (1 - u) ^ 2 + 6 * u ^ 5 * (1 - u) + u ^ 6 by ring]
    fin_cases j <;> dsimp only <;>
      simp only [halfVar, Base.column, shifted4, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
      rw [hp0_eq] <;> norm_num
    · have hid : (1024000 : ℝ) * (3 / 32 -
          (u / 4 * (-7 * (u / 4) ^ 2 + 1 - (u / 4 * (-7 * (u / 4) ^ 2 + 1) +
            5 / 8 * (-3 / 25 - u / 4 / 2 - 16 / 5 * (u / 4) ^ 2))) ^ 2 +
          5 / 8 * (-3 / 25 - u / 4 / 2 - 16 / 5 * (u / 4) ^ 2 -
            (u / 4 * (-7 * (u / 4) ^ 2 + 1) +
            5 / 8 * (-3 / 25 - u / 4 / 2 - 16 / 5 * (u / 4) ^ 2))) ^ 2 +
          (3 / 8 - u / 4) / 2 * (0 - (u / 4 * (-7 * (u / 4) ^ 2 + 1) +
            5 / 8 * (-3 / 25 - u / 4 / 2 - 16 / 5 * (u / 4) ^ 2))) ^ 2 +
          (3 / 8 - u / 4) / 2 * (0 - (u / 4 * (-7 * (u / 4) ^ 2 + 1) +
            5 / 8 * (-3 / 25 - u / 4 / 2 - 16 / 5 * (u / 4) ^ 2))) ^ 2) / 2) =
          94272 * (1 - u) ^ 6 + 414832 * u * (1 - u) ^ 5 + 664445 * u ^ 2 * (1 - u) ^ 4 +
          477300 * u ^ 3 * (1 - u) ^ 3 + 155420 * u ^ 4 * (1 - u) ^ 2 +
          17692 * u ^ 5 * (1 - u) + 1812 * u ^ 6 := by ring
      have hge : (1812 : ℝ) ≤
          94272 * (1 - u) ^ 6 + 414832 * u * (1 - u) ^ 5 + 664445 * u ^ 2 * (1 - u) ^ 4 +
          477300 * u ^ 3 * (1 - u) ^ 3 + 155420 * u ^ 4 * (1 - u) ^ 2 +
          17692 * u ^ 5 * (1 - u) + 1812 * u ^ 6 := by
        have hrem : 0 ≤ (94272 - 1812) * (1 - u) ^ 6 + (414832 - 6 * 1812) * u * (1 - u) ^ 5 +
            (664445 - 15 * 1812) * u ^ 2 * (1 - u) ^ 4 + (477300 - 20 * 1812) * u ^ 3 * (1 - u) ^ 3 +
            (155420 - 15 * 1812) * u ^ 4 * (1 - u) ^ 2 + (17692 - 6 * 1812) * u ^ 5 * (1 - u) := by
          positivity
        linarith
      linarith
    · have hid : (1024000 : ℝ) * (3 / 32 -
          (u / 4 * (-7 * (u / 4) ^ 2 - (u / 4 * (-7 * (u / 4) ^ 2) +
            5 / 8 * (-3 / 25 - u / 4 / 2 - 16 / 5 * (u / 4) ^ 2 + 1))) ^ 2 +
          5 / 8 * (-3 / 25 - u / 4 / 2 - 16 / 5 * (u / 4) ^ 2 + 1 -
            (u / 4 * (-7 * (u / 4) ^ 2) +
            5 / 8 * (-3 / 25 - u / 4 / 2 - 16 / 5 * (u / 4) ^ 2 + 1))) ^ 2 +
          (3 / 8 - u / 4) / 2 * (0 - (u / 4 * (-7 * (u / 4) ^ 2) +
            5 / 8 * (-3 / 25 - u / 4 / 2 - 16 / 5 * (u / 4) ^ 2 + 1))) ^ 2 +
          (3 / 8 - u / 4) / 2 * (0 - (u / 4 * (-7 * (u / 4) ^ 2) +
            5 / 8 * (-3 / 25 - u / 4 / 2 - 16 / 5 * (u / 4) ^ 2 + 1))) ^ 2) / 2) =
          3072 * (1 - u) ^ 6 + 44832 * u * (1 - u) ^ 5 + 218445 * u ^ 2 * (1 - u) ^ 4 +
          419300 * u ^ 3 * (1 - u) ^ 3 + 353420 * u ^ 4 * (1 - u) ^ 2 +
          106492 * u ^ 5 * (1 - u) + 1812 * u ^ 6 := by ring
      have hge : (1812 : ℝ) ≤
          3072 * (1 - u) ^ 6 + 44832 * u * (1 - u) ^ 5 + 218445 * u ^ 2 * (1 - u) ^ 4 +
          419300 * u ^ 3 * (1 - u) ^ 3 + 353420 * u ^ 4 * (1 - u) ^ 2 +
          106492 * u ^ 5 * (1 - u) + 1812 * u ^ 6 := by
        have hrem : 0 ≤ (3072 - 1812) * (1 - u) ^ 6 + (44832 - 6 * 1812) * u * (1 - u) ^ 5 +
            (218445 - 15 * 1812) * u ^ 2 * (1 - u) ^ 4 + (419300 - 20 * 1812) * u ^ 3 * (1 - u) ^ 3 +
            (353420 - 15 * 1812) * u ^ 4 * (1 - u) ^ 2 + (106492 - 6 * 1812) * u ^ 5 * (1 - u) := by
          positivity
        linarith
      linarith
    · have hid : (1024000 : ℝ) * (3 / 32 -
          (u / 4 * (-7 * (u / 4) ^ 2 - (u / 4 * (-7 * (u / 4) ^ 2) +
            5 / 8 * (-3 / 25 - u / 4 / 2 - 16 / 5 * (u / 4) ^ 2) +
            (3 / 8 - u / 4) / 2)) ^ 2 +
          5 / 8 * (-3 / 25 - u / 4 / 2 - 16 / 5 * (u / 4) ^ 2 -
            (u / 4 * (-7 * (u / 4) ^ 2) +
            5 / 8 * (-3 / 25 - u / 4 / 2 - 16 / 5 * (u / 4) ^ 2) +
            (3 / 8 - u / 4) / 2)) ^ 2 +
          (3 / 8 - u / 4) / 2 * (1 - (u / 4 * (-7 * (u / 4) ^ 2) +
            5 / 8 * (-3 / 25 - u / 4 / 2 - 16 / 5 * (u / 4) ^ 2) +
            (3 / 8 - u / 4) / 2)) ^ 2 +
          (3 / 8 - u / 4) / 2 * (0 - (u / 4 * (-7 * (u / 4) ^ 2) +
            5 / 8 * (-3 / 25 - u / 4 / 2 - 16 / 5 * (u / 4) ^ 2) +
            (3 / 8 - u / 4) / 2)) ^ 2) / 2) =
          1872 * (1 - u) ^ 6 + 42232 * u * (1 - u) ^ 5 + 169445 * u ^ 2 * (1 - u) ^ 4 +
          290300 * u ^ 3 * (1 - u) ^ 3 + 266420 * u ^ 4 * (1 - u) ^ 2 +
          129292 * u ^ 5 * (1 - u) + 30212 * u ^ 6 := by ring
      have hge : (1872 : ℝ) ≤
          1872 * (1 - u) ^ 6 + 42232 * u * (1 - u) ^ 5 + 169445 * u ^ 2 * (1 - u) ^ 4 +
          290300 * u ^ 3 * (1 - u) ^ 3 + 266420 * u ^ 4 * (1 - u) ^ 2 +
          129292 * u ^ 5 * (1 - u) + 30212 * u ^ 6 := by
        have hrem : 0 ≤ (42232 - 6 * 1872) * u * (1 - u) ^ 5 +
            (169445 - 15 * 1872) * u ^ 2 * (1 - u) ^ 4 + (290300 - 20 * 1872) * u ^ 3 * (1 - u) ^ 3 +
            (266420 - 15 * 1872) * u ^ 4 * (1 - u) ^ 2 + (129292 - 6 * 1872) * u ^ 5 * (1 - u) +
            (30212 - 1872) * u ^ 6 := by
          positivity
        linarith
      linarith
    · have hid : (1024000 : ℝ) * (3 / 32 -
          (u / 4 * (-7 * (u / 4) ^ 2 - (u / 4 * (-7 * (u / 4) ^ 2) +
            5 / 8 * (-3 / 25 - u / 4 / 2 - 16 / 5 * (u / 4) ^ 2) +
            (3 / 8 - u / 4) / 2)) ^ 2 +
          5 / 8 * (-3 / 25 - u / 4 / 2 - 16 / 5 * (u / 4) ^ 2 -
            (u / 4 * (-7 * (u / 4) ^ 2) +
            5 / 8 * (-3 / 25 - u / 4 / 2 - 16 / 5 * (u / 4) ^ 2) +
            (3 / 8 - u / 4) / 2)) ^ 2 +
          (3 / 8 - u / 4) / 2 * (0 - (u / 4 * (-7 * (u / 4) ^ 2) +
            5 / 8 * (-3 / 25 - u / 4 / 2 - 16 / 5 * (u / 4) ^ 2) +
            (3 / 8 - u / 4) / 2)) ^ 2 +
          (3 / 8 - u / 4) / 2 * (1 - (u / 4 * (-7 * (u / 4) ^ 2) +
            5 / 8 * (-3 / 25 - u / 4 / 2 - 16 / 5 * (u / 4) ^ 2) +
            (3 / 8 - u / 4) / 2)) ^ 2) / 2) =
          1872 * (1 - u) ^ 6 + 42232 * u * (1 - u) ^ 5 + 169445 * u ^ 2 * (1 - u) ^ 4 +
          290300 * u ^ 3 * (1 - u) ^ 3 + 266420 * u ^ 4 * (1 - u) ^ 2 +
          129292 * u ^ 5 * (1 - u) + 30212 * u ^ 6 := by ring
      have hge : (1872 : ℝ) ≤
          1872 * (1 - u) ^ 6 + 42232 * u * (1 - u) ^ 5 + 169445 * u ^ 2 * (1 - u) ^ 4 +
          290300 * u ^ 3 * (1 - u) ^ 3 + 266420 * u ^ 4 * (1 - u) ^ 2 +
          129292 * u ^ 5 * (1 - u) + 30212 * u ^ 6 := by
        have hrem : 0 ≤ (42232 - 6 * 1872) * u * (1 - u) ^ 5 +
            (169445 - 15 * 1872) * u ^ 2 * (1 - u) ^ 4 + (290300 - 20 * 1872) * u ^ 3 * (1 - u) ^ 3 +
            (266420 - 15 * 1872) * u ^ 4 * (1 - u) ^ 2 + (129292 - 6 * 1872) * u ^ 5 * (1 - u) +
            (30212 - 1872) * u ^ 6 := by
          positivity
        linarith
      linarith

/-- Cyclic permutation of the three non-optimal arms `{1, 2, 3}` leaving arm `0` fixed. -/
def cyc3 (p : Fin 4 → ℝ) : Fin 4 → ℝ := ![p 0, p 2, p 3, p 1]

/-- **Proposition 1 (Full Static Symmetric Convex-Duality Obstruction for `K = 4`):**
For ANY convex set `C₁ ⊂ Δ₄` invariant under cyclic permutation of arms `{1, 2, 3}`
that attains the terminal bound on `X = (1, 1, 0, 0)` (i.e., `∃ r ∈ C₁, r 0 + r 1 = 1`),
there exist `p ∈ C₁` and a unit-gap shifted matrix `M` whose every column has
`halfVar p M j < 3 / 32`. -/
theorem proposition1_convex_obstruction
    (C₁ : Set (Fin 4 → ℝ))
    (hsimplex : ∀ p ∈ C₁, Simplex p)
    (hconv : Convex ℝ C₁)
    (hsym : ∀ p ∈ C₁, cyc3 p ∈ C₁)
    (hterm : ∃ r ∈ C₁, r 0 + r 1 = 1) :
    ∃ p ∈ C₁, ∃ r : Fin 4 → ℝ, UnitGap (shifted4 r) ∧
      ∀ j : Fin 4, halfVar p (shifted4 r) j < 3 / 32 := by
  have sym_avg : ∀ q ∈ C₁, ![q 0, (1 - q 0) / 3, (1 - q 0) / 3, (1 - q 0) / 3] ∈ C₁ := by
    intro q hq
    have hq1 : cyc3 q ∈ C₁ := hsym q hq
    have hq2 : cyc3 (cyc3 q) ∈ C₁ := hsym _ hq1
    have h12 : (1 / 2 : ℝ) • cyc3 q + (1 / 2 : ℝ) • cyc3 (cyc3 q) ∈ C₁ :=
      hconv hq1 hq2 (by norm_num) (by norm_num) (by norm_num)
    have hall : (1 / 3 : ℝ) • q + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • cyc3 q + (1 / 2 : ℝ) • cyc3 (cyc3 q)) ∈ C₁ :=
      hconv hq h12 (by norm_num) (by norm_num) (by norm_num)
    have hsum : q 0 + q 1 + q 2 + q 3 = 1 := by
      simpa [Fin.sum_univ_four] using (hsimplex q hq).2
    convert hall using 1
    ext i
    fin_cases i <;> simp [cyc3, Pi.add_apply, Pi.smul_apply] <;> linarith
  by_cases hgt : ∃ q ∈ C₁, 1 / 4 < q 0
  · obtain ⟨q, hq, hq_gt⟩ := hgt
    have hq_le : q 0 ≤ 1 := by
      have hs := hsimplex q hq
      have hsum : q 0 + q 1 + q 2 + q 3 = 1 := by simpa [Fin.sum_univ_four] using hs.2
      linarith [hs.1 1, hs.1 2, hs.1 3]
    have hp_mem := sym_avg q hq
    have ⟨_, hgap, _, hlt⟩ := half1_exact hq_gt hq_le
    exact ⟨![q 0, (1 - q 0) / 3, (1 - q 0) / 3, (1 - q 0) / 3], hp_mem,
      ![-(4 * q 0 - 1) / (12 * q 0), 0, 0, 0], hgap, hlt⟩
  · push Not at hgt
    obtain ⟨r, hr, hr01⟩ := hterm
    have hr_s := hsimplex r hr
    have hr_sum : r 0 + r 1 + r 2 + r 3 = 1 := by simpa [Fin.sum_univ_four] using hr_s.2
    have hr2 : r 2 = 0 := by linarith [hr_s.1 2, hr_s.1 3]
    have hr3 : r 3 = 0 := by linarith [hr_s.1 2, hr_s.1 3]
    have hr0_lo : 0 ≤ r 0 := hr_s.1 0
    have hr0_hi : r 0 ≤ 1 / 4 := hgt r hr
    have hr1_ge : 3 / 4 ≤ r 1 := by linarith
    let q : Fin 4 → ℝ := ![r 0, (1 - r 0) / 3, (1 - r 0) / 3, (1 - r 0) / 3]
    have hq_mem : q ∈ C₁ := sym_avg r hr
    have hq1_le : q 1 ≤ 1 / 3 := by dsimp only [q]; simp; linarith
    have hden_pos : 0 < r 1 - q 1 := by linarith
    let t : ℝ := (5 / 8 - q 1) / (r 1 - q 1)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden_pos.le
    have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    have hp_mem : (1 - t) • q + t • r ∈ C₁ :=
      hconv hq_mem hr (by linarith) ht0 (by ring)
    have hp_eq : (1 - t) • q + t • r =
        ![r 0, 5 / 8, (3 / 8 - r 0) / 2, (3 / 8 - r 0) / 2] := by
      have hq1_val : q 1 = (1 - r 0) / 3 := rfl
      have hden_ne : r 1 - q 1 ≠ 0 := hden_pos.ne'
      have ht_mul : t * (r 1 - q 1) = 5 / 8 - q 1 := div_mul_cancel₀ _ hden_ne
      have ht_val : (1 - t) * ((1 - r 0) / 3) = (3 / 8 - r 0) / 2 := by
        have h1 : r 1 - q 1 = (2 - 2 * r 0) / 3 := by linarith
        have h2 : 5 / 8 - q 1 = (7 + 8 * r 0) / 24 := by linarith
        have ht_expr : t = (7 + 8 * r 0) / (16 * (1 - r 0)) := by
          dsimp only [t]; rw [h1, h2]; field_simp; ring
        have h1mr0 : 1 - r 0 ≠ 0 := by linarith
        rw [ht_expr]; field_simp; ring
      ext i
      match i with
      | 0 =>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q, Matrix.cons_val_zero]
        ring
      | 1 =>
        simp [q]
        rw [hq1_val] at ht_mul
        linarith
      | 2 =>
        simp [q, hr2]; linarith
      | 3 =>
        simp [q, hr3]; linarith
    rw [hp_eq] at hp_mem
    have ⟨_, hgap, hlt⟩ := half2_exact hr0_lo hr0_hi
    exact ⟨_, hp_mem, ![-7 * r 0 ^ 2, -3 / 25 - r 0 / 2 - 16 / 5 * r 0 ^ 2, 0, 0], hgap, hlt⟩

end Prop1

end GaussianBAI
