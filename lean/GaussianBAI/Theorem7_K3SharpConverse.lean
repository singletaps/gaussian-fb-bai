module

public import GaussianBAI.Theorem2_K3AlgebraicConverse
public import GaussianBAI.Certs.K3ConverseData

/-!
# Theorem 7: Sharp Finite-Hard-Set Converse `E*(3) ≤ 543 / 5000 = 0.1086`

We formalize the complete deterministic converse architecture of Theorem 7:
1. **Safe set `DStar`** and **exact boundary exhaustiveness**: every boundary point `a ∈ ∂D*`
   (under `1 ↔ 2` symmetry, `a 1 ≥ a 2`) falls into one of 6 exhaustive faces:
   Terminal (`h = 0`), Face 3B, Face 3A (`s ∈ [1/2, 5]`), Face 2 Low (`u ∈ [0, 1/3]`),
   Face 2 High (`u ∈ [6/5, 5/4]`), or Face 2 Middle Wedge (`u ∈ [1/3, 6/5]`).
2. **All 5 analytic boundary faces** (`≤ 125 / 1152 < 543 / 5000`) with `‖ν‖_∞ ≤ 1`,
   using only the 3 base unit-gap instances `th0`.
3. **Face 2 Middle Wedge** (`≤ 543 / 5000`) proved in the pure Lean kernel via exact
   integer triangle-tree verification (`decide`, zero `native_decide`, zero custom axioms)
   over all 10 sectors and 164 leaves of `Certs.K3Converse`, with global amplitude
   `‖θ‖_∞ ≤ 1` and `‖ν‖_∞ ≤ 1`.
-/

@[expose] public section
noncomputable section

namespace GaussianBAI

namespace Theorem7

open Finset
open GaussianBAI.Certs.K3Converse

/-- Phase-1 Gaussian reference mean `μ = (-1/4, 0, 0)`. -/
def mu1 : Fin 3 → ℝ := ![-1 / 4, 0, 0]

/-- Three base unit-gap instances `θ₀^{(0)}, θ₀^{(1)}, θ₀^{(2)}`. -/
def th0 : Fin 3 → Fin 3 → ℝ :=
  ![![19 / 24, -5 / 24, -5 / 24],
    ![-11 / 24, 13 / 24, -11 / 24],
    ![-11 / 24, -11 / 24, 13 / 24]]

/-- Shifted unit-gap instance `θ_k + sh · 1`. -/
def shiftedTh0 (k : Fin 3) (sh : ℝ) : Fin 3 → ℝ :=
  fun j => th0 k j + sh

lemma th0_unitGap : UnitGap th0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [th0] <;> norm_num

lemma shiftedTh0_gap (k : Fin 3) (sh : ℝ) :
    ∀ j : Fin 3, j ≠ k → shiftedTh0 k sh j + 1 ≤ shiftedTh0 k sh k := by
  intro j hjk
  simp only [shiftedTh0]
  linarith [th0_unitGap k j hjk.symm]

lemma th0_bound (k j : Fin 3) : |th0 k j| ≤ 1 := by
  fin_cases k <;> fin_cases j <;> norm_num [th0]

/-- Two-stage predictable KL cost `L_θ(a, b; ν)` for normalized Phase-1 pulls `a`
and Phase-2 pulls `b` (with `∑ b_m = h(a)`). -/
def twoStageKL (θ a b ν : Fin 3 → ℝ) : ℝ :=
  (∑ j : Fin 3, a j * (θ j - mu1 j) ^ 2) / 2 +
  (∑ m : Fin 3, b m * (θ m - ν m) ^ 2) / 2

/-- Remaining budget proportion `h(a) = 1 - (a 0 + a 1 + a 2)`. -/
def remH (a : Fin 3 → ℝ) : ℝ := 1 - (a 0 + a 1 + a 2)

/-- Open forbidden wedge `F_+` (for `a 1 ≥ a 2`). -/
def InFPlus (a : Fin 3 → ℝ) : Prop :=
  a 0 - 1 / 6 > remH a / 4 ∧ a 1 - a 2 > 2 * (a 0 - 1 / 6)

/-- Open forbidden wedge `F_-` (symmetric under `1 ↔ 2`). -/
def InFMinus (a : Fin 3 → ℝ) : Prop :=
  a 0 - 1 / 6 > remH a / 4 ∧ a 2 - a 1 > 2 * (a 0 - 1 / 6)

/-- Closed safe set `D*`. -/
def InDStar (a : Fin 3 → ℝ) : Prop :=
  (∀ j, 0 ≤ a j) ∧ 0 ≤ remH a ∧
  5 * a 1 + 3 * a 2 ≤ 10 / 3 ∧ 3 * a 1 + 5 * a 2 ≤ 10 / 3 ∧
  ¬ InFPlus a ∧ ¬ InFMinus a

/-- Face 2 parameterization `a(d, h) = (1/6 + d - h, 5/12 + 3d/2, 5/12 - 5d/2)`. -/
def face2Pt (d h : ℝ) : Fin 3 → ℝ :=
  ![1 / 6 + d - h, 5 / 12 + 3 / 2 * d, 5 / 12 - 5 / 2 * d]

/-- **Boundary Exhaustiveness Theorem (`a 1 ≥ a 2`):**
Every point `a ∈ D*` with `a 1 ≥ a 2` that touches ANY defining boundary of `D*`
(`remH a = 0`, `5 a 1 + 3 a 2 = 10/3`, or `cl(F_+)`) lies in one of the 6 exact regions:
1. Terminal Face (`h = 0`),
2. Face 3B (`a 0 = 1/6 + h/4 + e, a 1 - a 2 = 2(h/4 + e)` with `e ≥ 0, h ≥ 0`),
3. Face 3A (`a 0 = 1/6 + h/4, a 1 - a 2 = s h` with `h > 0, s ∈ [1/2, 5]`),
4. Face 2 Low (`a = face2Pt (u h) h`, `h > 0, u ∈ [0, 1/3]`),
5. Face 2 High (`a = face2Pt (u h) h`, `h > 0, u ∈ [6/5, 5/4]`),
6. Face 2 Middle Wedge (`a = face2Pt d h`, `h > 0, h/3 ≤ d ≤ (6/5) h, d ≤ 1/6, h ≤ 1/6 + d`). -/
theorem boundary_exhaustiveness {a : Fin 3 → ℝ} (ha : InDStar a) (h12 : a 2 ≤ a 1)
    (hbdry : remH a = 0 ∨ 5 * a 1 + 3 * a 2 = 10 / 3 ∨
      (a 0 - 1 / 6 ≥ remH a / 4 ∧ a 1 - a 2 ≥ 2 * (a 0 - 1 / 6))) :
    remH a = 0 ∨
    (∃ e h : ℝ, 0 ≤ e ∧ 0 ≤ h ∧ a 0 = 1 / 6 + h / 4 + e ∧
      a 1 - a 2 = 2 * (h / 4 + e) ∧ remH a = h) ∨
    (∃ s h : ℝ, 0 < h ∧ 1 / 2 ≤ s ∧ s ≤ 5 ∧
      a 0 = 1 / 6 + h / 4 ∧ a 1 - a 2 = s * h ∧ remH a = h) ∨
    (∃ u h : ℝ, 0 < h ∧ 0 ≤ u ∧ u ≤ 1 / 3 ∧ a = face2Pt (u * h) h) ∨
    (∃ u h : ℝ, 0 < h ∧ 6 / 5 ≤ u ∧ u ≤ 5 / 4 ∧ a = face2Pt (u * h) h) ∨
    (∃ d h : ℝ, 0 < h ∧ h / 3 ≤ d ∧ d ≤ 6 / 5 * h ∧ d ≤ 1 / 6 ∧ h ≤ 1 / 6 + d ∧
      a = face2Pt d h) := by
  have ⟨hnn, hh0, h53, h35, hnotP, _⟩ := ha
  by_cases hh_zero : remH a = 0
  · exact Or.inl hh_zero
  have hh_pos : 0 < remH a := lt_of_le_of_ne hh0 (Ne.symm hh_zero)
  rcases hbdry with hterm | hf2 | hcl
  · exact Or.inl hterm
  · -- Face 2: 5 a 1 + 3 a 2 = 10/3 and a 1 ≥ a 2
    let h := remH a
    let d := (a 1 - a 2) / 4
    have hd0 : 0 ≤ d := by dsimp only [d]; linarith
    have ha_eq : a = face2Pt d h := by
      ext j
      match j with
      | 0 => simp only [face2Pt, Matrix.cons_val_zero]; dsimp only [d, h]; unfold remH; linarith
      | 1 => simp only [face2Pt, Matrix.cons_val_one, Matrix.cons_val_zero]; dsimp only [d, h]; linarith
      | 2 => simp only [face2Pt, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; dsimp only [d, h]; linarith
    have hd_le_16 : d ≤ 1 / 6 := by
      have h2 := hnn 2; rw [ha_eq] at h2; simp [face2Pt] at h2; linarith
    have hh_le : h ≤ 1 / 6 + d := by
      have h0 := hnn 0; rw [ha_eq] at h0; simp [face2Pt] at h0; linarith
    -- From ¬ InFPlus a: d ≤ (5/4) h!
    have hd_le_54 : d ≤ 5 / 4 * h := by
      by_contra hgt
      push Not at hgt
      apply hnotP
      constructor
      · have h0 : a 0 = 1 / 6 + d - h := by rw [ha_eq]; simp [face2Pt]
        linarith
      · have h0 : a 0 = 1 / 6 + d - h := by rw [ha_eq]; simp [face2Pt]
        have h1 : a 1 = 5 / 12 + 3 / 2 * d := by rw [ha_eq]; simp [face2Pt]
        have h2 : a 2 = 5 / 12 - 5 / 2 * d := by rw [ha_eq]; simp [face2Pt]
        linarith
    let u := d / h
    have hu0 : 0 ≤ u := div_nonneg hd0 hh_pos.le
    have hu_hi : u ≤ 5 / 4 := (div_le_iff₀ hh_pos).mpr hd_le_54
    have huh : u * h = d := div_mul_cancel₀ d hh_pos.ne'
    by_cases hlow : u ≤ 1 / 3
    · right; right; right; left
      exact ⟨u, h, hh_pos, hu0, hlow, by rw [huh]; exact ha_eq⟩
    · by_cases hhi : 6 / 5 ≤ u
      · right; right; right; right; left
        exact ⟨u, h, hh_pos, hhi, hu_hi, by rw [huh]; exact ha_eq⟩
      · push Not at hlow hhi
        right; right; right; right; right
        refine ⟨d, h, hh_pos, ?_, ?_, hd_le_16, hh_le, ha_eq⟩
        · have := mul_le_mul_of_nonneg_right hlow.le hh_pos.le; linarith
        · have := mul_le_mul_of_nonneg_right hhi.le hh_pos.le; linarith
  · -- Closure of F_+: a 0 - 1/6 ≥ h/4 and a 1 - a 2 ≥ 2(a 0 - 1/6), but ¬ InFPlus a!
    -- Therefore EITHER a 0 - 1/6 = h/4 (Face 3A) OR a 1 - a 2 = 2(a 0 - 1/6) (Face 3B)!
    have hor : a 0 - 1 / 6 = remH a / 4 ∨ a 1 - a 2 = 2 * (a 0 - 1 / 6) := by
      by_contra hneither
      push Not at hneither
      apply hnotP
      exact ⟨lt_of_le_of_ne hcl.1 (Ne.symm hneither.1),
             lt_of_le_of_ne hcl.2 (Ne.symm hneither.2)⟩
    rcases hor with h3a | h3b
    · -- Face 3A
      right; right; left
      let s := (a 1 - a 2) / remH a
      have hsh : s * remH a = a 1 - a 2 := div_mul_cancel₀ _ hh_pos.ne'
      have hs_lo : 1 / 2 ≤ s := by
        rw [le_div_iff₀ hh_pos]; linarith [hcl.2]
      have hs_hi : s ≤ 5 := by
        rw [div_le_iff₀ hh_pos]
        have hsum : a 0 + a 1 + a 2 = 1 - remH a := by unfold remH; ring
        linarith
      exact ⟨s, remH a, hh_pos, hs_lo, hs_hi, by linarith, hsh.symm, rfl⟩
    · -- Face 3B
      right; left
      exact ⟨a 0 - 1 / 6 - remH a / 4, remH a, by linarith [hcl.1], hh0, by ring,
        by linarith, rfl⟩

/-- Linearity helper: if every basis Phase-2 pull `b = h · e_m` gives `twoStageKL ≤ B`,
then EVERY `b ∈ h Δ_3` (`b_m ≥ 0, ∑ b_m = h`) gives `twoStageKL ≤ B`. -/
lemma twoStageKL_of_basis {θ a b ν : Fin 3 → ℝ} {h B : ℝ}
    (hb0 : ∀ m, 0 ≤ b m) (hbsum : b 0 + b 1 + b 2 = h) (hh : 0 ≤ h)
    (hbasis : ∀ m : Fin 3,
      (∑ j : Fin 3, a j * (θ j - mu1 j) ^ 2) / 2 + h * (θ m - ν m) ^ 2 / 2 ≤ B) :
    twoStageKL θ a b ν ≤ B := by
  by_cases hh0 : h = 0
  · have hb_zero : ∀ m : Fin 3, b m = 0 := by
      intro m
      match m with
      | 0 => linarith [hb0 0, hb0 1, hb0 2]
      | 1 => linarith [hb0 0, hb0 1, hb0 2]
      | 2 => linarith [hb0 0, hb0 1, hb0 2]
    unfold twoStageKL
    simp only [Fin.sum_univ_three, hb_zero, zero_mul, add_zero, zero_div]
    have h0 := hbasis 0
    simp only [Fin.sum_univ_three, hh0, zero_mul, zero_div, add_zero] at h0
    exact h0
  · have hh_pos : 0 < h := lt_of_le_of_ne hh (Ne.symm hh0)
    have h0 := mul_le_mul_of_nonneg_left (hbasis 0) (hb0 0)
    have h1 := mul_le_mul_of_nonneg_left (hbasis 1) (hb0 1)
    have h2 := mul_le_mul_of_nonneg_left (hbasis 2) (hb0 2)
    have hsum_le :
        h * twoStageKL θ a b ν ≤ h * B := by
      unfold twoStageKL
      simp only [Fin.sum_univ_three] at h0 h1 h2 ⊢
      have hid :
          b 0 * ((a 0 * (θ 0 - mu1 0) ^ 2 + a 1 * (θ 1 - mu1 1) ^ 2 + a 2 * (θ 2 - mu1 2) ^ 2) / 2 +
            h * (θ 0 - ν 0) ^ 2 / 2) +
          b 1 * ((a 0 * (θ 0 - mu1 0) ^ 2 + a 1 * (θ 1 - mu1 1) ^ 2 + a 2 * (θ 2 - mu1 2) ^ 2) / 2 +
            h * (θ 1 - ν 1) ^ 2 / 2) +
          b 2 * ((a 0 * (θ 0 - mu1 0) ^ 2 + a 1 * (θ 1 - mu1 1) ^ 2 + a 2 * (θ 2 - mu1 2) ^ 2) / 2 +
            h * (θ 2 - ν 2) ^ 2 / 2) =
          h * ((a 0 * (θ 0 - mu1 0) ^ 2 + a 1 * (θ 1 - mu1 1) ^ 2 + a 2 * (θ 2 - mu1 2) ^ 2) / 2 +
            (b 0 * (θ 0 - ν 0) ^ 2 + b 1 * (θ 1 - ν 1) ^ 2 + b 2 * (θ 2 - ν 2) ^ 2) / 2) := by
        rw [← hbsum]; ring
      have hB : b 0 * B + b 1 * B + b 2 * B = h * B := by rw [← hbsum]; ring
      linarith only [h0, h1, h2, hid, hB]
    exact le_of_mul_le_mul_left hsum_le hh_pos

/-! ### Part `[B1]`: All 5 Analytic Boundary Faces (`≤ 125 / 1152 < 543 / 5000`) -/

/-- Analytic Face 0 (Terminal Face, `h = 0`): `th0 1` and `th0 2` both have KL `≤ 125/1152`. -/
theorem analytic_terminal {a b : Fin 3 → ℝ} (ha : InDStar a) (hh0 : remH a = 0)
    (hb0 : ∀ m, 0 ≤ b m) (hbsum : b 0 + b 1 + b 2 = 0) :
    twoStageKL (th0 1) a b ![0, 0, 0] ≤ 125 / 1152 ∧
    twoStageKL (th0 2) a b ![0, 0, 0] ≤ 125 / 1152 := by
  have ha0_eq : a 0 = 1 - a 1 - a 2 := by unfold remH at hh0; linarith
  have h53 : 0 ≤ 10 / 3 - 5 * a 1 - 3 * a 2 := by linarith [ha.2.2.1]
  have h35 : 0 ≤ 10 / 3 - 3 * a 1 - 5 * a 2 := by linarith [ha.2.2.2.1]
  constructor
  · apply twoStageKL_of_basis hb0 hbsum le_rfl
    intro m
    simp only [Fin.sum_univ_three, th0, mu1, ha0_eq, zero_mul, zero_div, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hid : (125 : ℝ) / 1152 -
        ((1 - a 1 - a 2) * (-11 / 24 - -1 / 4) ^ 2 + a 1 * (13 / 24 - 0) ^ 2 +
          a 2 * (-11 / 24 - 0) ^ 2) / 2 =
        3 / 128 * (10 / 3 - 5 * a 1 - 3 * a 2) + 1 / 384 * (10 / 3 - 3 * a 1 - 5 * a 2) := by ring
    linarith
  · apply twoStageKL_of_basis hb0 hbsum le_rfl
    intro m
    simp only [Fin.sum_univ_three, th0, mu1, ha0_eq, zero_mul, zero_div, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hid : (125 : ℝ) / 1152 -
        ((1 - a 1 - a 2) * (-11 / 24 - -1 / 4) ^ 2 + a 1 * (-11 / 24 - 0) ^ 2 +
          a 2 * (13 / 24 - 0) ^ 2) / 2 =
        1 / 384 * (10 / 3 - 5 * a 1 - 3 * a 2) + 3 / 128 * (10 / 3 - 3 * a 1 - 5 * a 2) := by ring
    linarith

/-- Analytic Face 3B: `ν = (-11/24, 1/24, 1/24)` gives `th0 1, th0 2 ≤ 125/1152`. -/
theorem analytic_face3B {a b : Fin 3 → ℝ} {e h : ℝ}
    (he : 0 ≤ e) (hh : 0 ≤ h)
    (ha0 : a 0 = 1 / 6 + h / 4 + e) (ha12 : a 1 - a 2 = 2 * (h / 4 + e)) (hrem : remH a = h)
    (hb0 : ∀ m, 0 ≤ b m) (hbsum : b 0 + b 1 + b 2 = h) :
    let ν : Fin 3 → ℝ := ![-11 / 24, 1 / 24, 1 / 24]
    (∀ j, |ν j| ≤ 1) ∧ twoStageKL (th0 1) a b ν ≤ 125 / 1152 ∧ twoStageKL (th0 2) a b ν ≤ 125 / 1152 := by
  dsimp only
  have ha1 : a 1 = (5 / 6 - 3 / 4 * h + e) / 2 := by unfold remH at hrem; linarith
  have ha2 : a 2 = (5 / 6 - 7 / 4 * h - 3 * e) / 2 := by unfold remH at hrem; linarith
  refine ⟨fun j => by fin_cases j <;> norm_num, ?_, ?_⟩
  · apply twoStageKL_of_basis hb0 hbsum hh
    intro m; match m with
    | 0 | 1 | 2 =>
      simp only [Fin.sum_univ_three, th0, mu1, ha0, ha1, ha2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linarith
  · apply twoStageKL_of_basis hb0 hbsum hh
    intro m; match m with
    | 0 | 1 | 2 =>
      simp only [Fin.sum_univ_three, th0, mu1, ha0, ha1, ha2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linarith

/-- Analytic Face 3A (`s ∈ [1/2, 5]`): `ν(s) = (-11/24, 1/24 + s/24, 1/24 - s/24)` gives `th0 1, th0 2 ≤ 125/1152`. -/
theorem analytic_face3A {a b : Fin 3 → ℝ} {s h : ℝ}
    (hh : 0 < h) (hs_lo : 1 / 2 ≤ s) (hs_hi : s ≤ 5)
    (ha0 : a 0 = 1 / 6 + h / 4) (ha12 : a 1 - a 2 = s * h) (hrem : remH a = h)
    (hb0 : ∀ m, 0 ≤ b m) (hbsum : b 0 + b 1 + b 2 = h) :
    let ν : Fin 3 → ℝ := ![-11 / 24, 1 / 24 + s / 24, 1 / 24 - s / 24]
    (∀ j, |ν j| ≤ 1) ∧ twoStageKL (th0 1) a b ν ≤ 125 / 1152 ∧ twoStageKL (th0 2) a b ν ≤ 125 / 1152 := by
  dsimp only
  have ha1 : a 1 = (5 / 6 - 5 / 4 * h + s * h) / 2 := by unfold remH at hrem; linarith
  have ha2 : a 2 = (5 / 6 - 5 / 4 * h - s * h) / 2 := by unfold remH at hrem; linarith
  refine ⟨fun j => by
    match j with
    | 0 => norm_num
    | 1 => simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [abs_le]; constructor <;> linarith
    | 2 => simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; rw [abs_le]; constructor <;> linarith, ?_, ?_⟩
  · apply twoStageKL_of_basis hb0 hbsum hh.le
    intro m; match m with
    | 0 =>
      simp only [Fin.sum_univ_three, th0, mu1, ha0, ha1, ha2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      nlinarith
    | 1 =>
      simp only [Fin.sum_univ_three, th0, mu1, ha0, ha1, ha2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hid : ((1 / 6 + h / 4) * (-11 / 24 - -1 / 4) ^ 2 +
          (5 / 6 - 5 / 4 * h + s * h) / 2 * (13 / 24 - 0) ^ 2 +
          (5 / 6 - 5 / 4 * h - s * h) / 2 * (-11 / 24 - 0) ^ 2) / 2 +
          h * (13 / 24 - (1 / 24 + s / 24)) ^ 2 / 2 - 125 / 1152 =
          h * (s ^ 2 - 31) / 1152 := by ring
      have hneg : s ^ 2 - 31 ≤ 0 := by nlinarith
      have hmul := mul_nonpos_of_nonneg_of_nonpos hh.le hneg
      linarith
    | 2 =>
      simp only [Fin.sum_univ_three, th0, mu1, ha0, ha1, ha2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hid : ((1 / 6 + h / 4) * (-11 / 24 - -1 / 4) ^ 2 +
          (5 / 6 - 5 / 4 * h + s * h) / 2 * (13 / 24 - 0) ^ 2 +
          (5 / 6 - 5 / 4 * h - s * h) / 2 * (-11 / 24 - 0) ^ 2) / 2 +
          h * (-11 / 24 - (1 / 24 - s / 24)) ^ 2 / 2 - 125 / 1152 =
          h * (s ^ 2 - 31) / 1152 := by ring
      have hneg : s ^ 2 - 31 ≤ 0 := by nlinarith
      have hmul := mul_nonpos_of_nonneg_of_nonpos hh.le hneg
      linarith
  · apply twoStageKL_of_basis hb0 hbsum hh.le
    intro m; match m with
    | 0 =>
      simp only [Fin.sum_univ_three, th0, mu1, ha0, ha1, ha2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      nlinarith
    | 1 =>
      simp only [Fin.sum_univ_three, th0, mu1, ha0, ha1, ha2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hid : ((1 / 6 + h / 4) * (-11 / 24 - -1 / 4) ^ 2 +
          (5 / 6 - 5 / 4 * h + s * h) / 2 * (-11 / 24 - 0) ^ 2 +
          (5 / 6 - 5 / 4 * h - s * h) / 2 * (13 / 24 - 0) ^ 2) / 2 +
          h * (-11 / 24 - (1 / 24 + s / 24)) ^ 2 / 2 - 125 / 1152 =
          h * (s ^ 2 - 31) / 1152 := by ring
      have hneg : s ^ 2 - 31 ≤ 0 := by nlinarith
      have hmul := mul_nonpos_of_nonneg_of_nonpos hh.le hneg
      linarith
    | 2 =>
      simp only [Fin.sum_univ_three, th0, mu1, ha0, ha1, ha2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hid : ((1 / 6 + h / 4) * (-11 / 24 - -1 / 4) ^ 2 +
          (5 / 6 - 5 / 4 * h + s * h) / 2 * (-11 / 24 - 0) ^ 2 +
          (5 / 6 - 5 / 4 * h - s * h) / 2 * (13 / 24 - 0) ^ 2) / 2 +
          h * (13 / 24 - (1 / 24 - s / 24)) ^ 2 / 2 - 125 / 1152 =
          h * (s ^ 2 - 31) / 1152 := by ring
      have hneg : s ^ 2 - 31 ≤ 0 := by nlinarith
      have hmul := mul_nonpos_of_nonneg_of_nonpos hh.le hneg
      linarith

/-- Analytic Face 2 Low Wedge (`u ∈ [0, 1/3]`): `ν(u) = (-1/4 + 3u/5, -9/20, 9/20)` gives `th0 0, th0 2 ≤ 125/1152`. -/
theorem analytic_face2_low {b : Fin 3 → ℝ} {u h : ℝ}
    (hh : 0 < h) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3)
    (hb0 : ∀ m, 0 ≤ b m) (hbsum : b 0 + b 1 + b 2 = h) :
    let ν : Fin 3 → ℝ := ![-1 / 4 + 3 / 5 * u, -9 / 20, 9 / 20]
    (∀ j, |ν j| ≤ 1) ∧
    twoStageKL (th0 0) (face2Pt (u * h) h) b ν ≤ 125 / 1152 ∧
    twoStageKL (th0 2) (face2Pt (u * h) h) b ν ≤ 125 / 1152 := by
  dsimp only
  refine ⟨fun j => by
    match j with
    | 0 => simp only [Matrix.cons_val_zero]; rw [abs_le]; constructor <;> linarith
    | 1 => norm_num
    | 2 => norm_num, ?_, ?_⟩
  · apply twoStageKL_of_basis hb0 hbsum hh.le
    intro m; match m with
    | 0 =>
      simp only [Fin.sum_univ_three, th0, mu1, face2Pt,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hid : ((1 / 6 + u * h - h) * (19 / 24 - -1 / 4) ^ 2 +
          (5 / 12 + 3 / 2 * (u * h)) * (-5 / 24 - 0) ^ 2 +
          (5 / 12 - 5 / 2 * (u * h)) * (-5 / 24 - 0) ^ 2) / 2 +
          h * (19 / 24 - (-1 / 4 + 3 / 5 * u)) ^ 2 / 2 - 125 / 1152 =
          h * (5184 * u ^ 2 - 3000 * u) / 28800 := by ring
      have hneg : 5184 * u ^ 2 - 3000 * u ≤ 0 := by nlinarith
      have hmul := mul_nonpos_of_nonneg_of_nonpos hh.le hneg
      linarith
    | 1 =>
      simp only [Fin.sum_univ_three, th0, mu1, face2Pt,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hid : ((1 / 6 + u * h - h) * (19 / 24 - -1 / 4) ^ 2 +
          (5 / 12 + 3 / 2 * (u * h)) * (-5 / 24 - 0) ^ 2 +
          (5 / 12 - 5 / 2 * (u * h)) * (-5 / 24 - 0) ^ 2) / 2 +
          h * (-5 / 24 - -9 / 20) ^ 2 / 2 - 125 / 1152 =
          h * (15000 * u - 14784) / 28800 := by ring
      nlinarith
    | 2 =>
      simp only [Fin.sum_univ_three, th0, mu1, face2Pt,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hid : ((1 / 6 + u * h - h) * (19 / 24 - -1 / 4) ^ 2 +
          (5 / 12 + 3 / 2 * (u * h)) * (-5 / 24 - 0) ^ 2 +
          (5 / 12 - 5 / 2 * (u * h)) * (-5 / 24 - 0) ^ 2) / 2 +
          h * (-5 / 24 - 9 / 20) ^ 2 / 2 - 125 / 1152 =
          h * (15000 * u - 9384) / 28800 := by ring
      nlinarith
  · apply twoStageKL_of_basis hb0 hbsum hh.le
    intro m; match m with
    | 0 =>
      simp only [Fin.sum_univ_three, th0, mu1, face2Pt,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hid : ((1 / 6 + u * h - h) * (-11 / 24 - -1 / 4) ^ 2 +
          (5 / 12 + 3 / 2 * (u * h)) * (-11 / 24 - 0) ^ 2 +
          (5 / 12 - 5 / 2 * (u * h)) * (13 / 24 - 0) ^ 2) / 2 +
          h * (-11 / 24 - (-1 / 4 + 3 / 5 * u)) ^ 2 / 2 - 125 / 1152 =
          h * (5184 * u ^ 2 - 1800 * u) / 28800 := by ring
      have hneg : 5184 * u ^ 2 - 1800 * u ≤ 0 := by nlinarith
      have hmul := mul_nonpos_of_nonneg_of_nonpos hh.le hneg
      linarith
    | 1 =>
      simp only [Fin.sum_univ_three, th0, mu1, face2Pt,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hid : ((1 / 6 + u * h - h) * (-11 / 24 - -1 / 4) ^ 2 +
          (5 / 12 + 3 / 2 * (u * h)) * (-11 / 24 - 0) ^ 2 +
          (5 / 12 - 5 / 2 * (u * h)) * (13 / 24 - 0) ^ 2) / 2 +
          h * (-11 / 24 - -9 / 20) ^ 2 / 2 - 125 / 1152 =
          h * (-5400 * u - 624) / 28800 := by ring
      nlinarith
    | 2 =>
      simp only [Fin.sum_univ_three, th0, mu1, face2Pt,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hid : ((1 / 6 + u * h - h) * (-11 / 24 - -1 / 4) ^ 2 +
          (5 / 12 + 3 / 2 * (u * h)) * (-11 / 24 - 0) ^ 2 +
          (5 / 12 - 5 / 2 * (u * h)) * (13 / 24 - 0) ^ 2) / 2 +
          h * (13 / 24 - 9 / 20) ^ 2 / 2 - 125 / 1152 =
          h * (-5400 * u - 504) / 28800 := by ring
      nlinarith

/-- Analytic Face 2 High Wedge (`u ∈ [6/5, 5/4]`): `ν(u) = (-11/24, 1/24 + u/6, 1/24 - u/6)` gives `th0 1, th0 2 ≤ 125/1152`. -/
theorem analytic_face2_high {b : Fin 3 → ℝ} {u h : ℝ}
    (hh : 0 < h) (hu_lo : 6 / 5 ≤ u) (hu_hi : u ≤ 5 / 4)
    (hb0 : ∀ m, 0 ≤ b m) (hbsum : b 0 + b 1 + b 2 = h) :
    let ν : Fin 3 → ℝ := ![-11 / 24, 1 / 24 + u / 6, 1 / 24 - u / 6]
    (∀ j, |ν j| ≤ 1) ∧
    twoStageKL (th0 1) (face2Pt (u * h) h) b ν ≤ 125 / 1152 ∧
    twoStageKL (th0 2) (face2Pt (u * h) h) b ν ≤ 125 / 1152 := by
  dsimp only
  refine ⟨fun j => by
    match j with
    | 0 => norm_num
    | 1 => simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [abs_le]; constructor <;> linarith
    | 2 => simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; rw [abs_le]; constructor <;> linarith, ?_, ?_⟩
  · apply twoStageKL_of_basis hb0 hbsum hh.le
    intro m; match m with
    | 0 =>
      simp only [Fin.sum_univ_three, th0, mu1, face2Pt,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hid : ((1 / 6 + u * h - h) * (-11 / 24 - -1 / 4) ^ 2 +
          (5 / 12 + 3 / 2 * (u * h)) * (13 / 24 - 0) ^ 2 +
          (5 / 12 - 5 / 2 * (u * h)) * (-11 / 24 - 0) ^ 2) / 2 +
          h * (-11 / 24 - -11 / 24) ^ 2 / 2 - 125 / 1152 =
          h * (-24 * u - 25) / 1152 := by ring
      nlinarith
    | 1 =>
      simp only [Fin.sum_univ_three, th0, mu1, face2Pt,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hid : ((1 / 6 + u * h - h) * (-11 / 24 - -1 / 4) ^ 2 +
          (5 / 12 + 3 / 2 * (u * h)) * (13 / 24 - 0) ^ 2 +
          (5 / 12 - 5 / 2 * (u * h)) * (-11 / 24 - 0) ^ 2) / 2 +
          h * (13 / 24 - (1 / 24 + u / 6)) ^ 2 / 2 - 125 / 1152 =
          h * (16 * u ^ 2 - 120 * u + 119) / 1152 := by ring
      have hneg : 16 * u ^ 2 - 120 * u + 119 ≤ 0 := by nlinarith
      have hmul := mul_nonpos_of_nonneg_of_nonpos hh.le hneg
      linarith
    | 2 =>
      simp only [Fin.sum_univ_three, th0, mu1, face2Pt,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hid : ((1 / 6 + u * h - h) * (-11 / 24 - -1 / 4) ^ 2 +
          (5 / 12 + 3 / 2 * (u * h)) * (13 / 24 - 0) ^ 2 +
          (5 / 12 - 5 / 2 * (u * h)) * (-11 / 24 - 0) ^ 2) / 2 +
          h * (-11 / 24 - (1 / 24 - u / 6)) ^ 2 / 2 - 125 / 1152 =
          h * (16 * u ^ 2 - 120 * u + 119) / 1152 := by ring
      have hneg : 16 * u ^ 2 - 120 * u + 119 ≤ 0 := by nlinarith
      have hmul := mul_nonpos_of_nonneg_of_nonpos hh.le hneg
      linarith
  · apply twoStageKL_of_basis hb0 hbsum hh.le
    intro m; match m with
    | 0 =>
      simp only [Fin.sum_univ_three, th0, mu1, face2Pt,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hid : ((1 / 6 + u * h - h) * (-11 / 24 - -1 / 4) ^ 2 +
          (5 / 12 + 3 / 2 * (u * h)) * (-11 / 24 - 0) ^ 2 +
          (5 / 12 - 5 / 2 * (u * h)) * (13 / 24 - 0) ^ 2) / 2 +
          h * (-11 / 24 - -11 / 24) ^ 2 / 2 - 125 / 1152 =
          h * (-216 * u - 25) / 1152 := by ring
      nlinarith
    | 1 =>
      simp only [Fin.sum_univ_three, th0, mu1, face2Pt,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hid : ((1 / 6 + u * h - h) * (-11 / 24 - -1 / 4) ^ 2 +
          (5 / 12 + 3 / 2 * (u * h)) * (-11 / 24 - 0) ^ 2 +
          (5 / 12 - 5 / 2 * (u * h)) * (13 / 24 - 0) ^ 2) / 2 +
          h * (-11 / 24 - (1 / 24 + u / 6)) ^ 2 / 2 - 125 / 1152 =
          h * (16 * u ^ 2 - 120 * u + 119) / 1152 := by ring
      have hneg : 16 * u ^ 2 - 120 * u + 119 ≤ 0 := by nlinarith
      have hmul := mul_nonpos_of_nonneg_of_nonpos hh.le hneg
      linarith
    | 2 =>
      simp only [Fin.sum_univ_three, th0, mu1, face2Pt,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hid : ((1 / 6 + u * h - h) * (-11 / 24 - -1 / 4) ^ 2 +
          (5 / 12 + 3 / 2 * (u * h)) * (-11 / 24 - 0) ^ 2 +
          (5 / 12 - 5 / 2 * (u * h)) * (13 / 24 - 0) ^ 2) / 2 +
          h * (13 / 24 - (1 / 24 - u / 6)) ^ 2 / 2 - 125 / 1152 =
          h * (16 * u ^ 2 - 120 * u + 119) / 1152 := by ring
      have hneg : 16 * u ^ 2 - 120 * u + 119 ≤ 0 := by nlinarith
      have hmul := mul_nonpos_of_nonneg_of_nonpos hh.le hneg
      linarith

/-! ### Part `[B2]`: Pure-Kernel Integer Verifier for the 164-Leaf Middle Wedge Certificate -/

/-- Exact integer triangle `((d0, h0), (d1, h1), (d2, h2), den)` representing vertices
`(d_r / den, h_r / den)` with a common positive denominator `den`. -/
structure IntTri where
  d0 : ℤ
  h0 : ℤ
  d1 : ℤ
  h1 : ℤ
  d2 : ℤ
  h2 : ℤ
  den : ℤ
  deriving Repr, DecidableEq

/-- Real point `(d, h)` lies in the convex hull of `T : IntTri`. -/
def InIntTri (T : IntTri) (d h : ℝ) : Prop :=
  0 < (T.den : ℝ) ∧
  ∃ l0 l1 l2 : ℝ, 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ l0 + l1 + l2 = 1 ∧
    d = (l0 * (T.d0 : ℝ) + l1 * (T.d1 : ℝ) + l2 * (T.d2 : ℝ)) / (T.den : ℝ) ∧
    h = (l0 * (T.h0 : ℝ) + l1 * (T.h1 : ℝ) + l2 * (T.h2 : ℝ)) / (T.den : ℝ)

/-- Midpoint bisection of edge `(bi, bj)` in pure integers (doubles `den`, zero GCDs). -/
def bisectLeft (T : IntTri) (bi bj : Fin 3) : IntTri :=
  let d : Fin 3 → ℤ := ![T.d0, T.d1, T.d2]
  let h : Fin 3 → ℤ := ![T.h0, T.h1, T.h2]
  let dm := d bi + d bj
  let hm := h bi + h bj
  let nd (k : Fin 3) := if k = bj then dm else 2 * d k
  let nh (k : Fin 3) := if k = bj then hm else 2 * h k
  ⟨nd 0, nh 0, nd 1, nh 1, nd 2, nh 2, 2 * T.den⟩

def bisectRight (T : IntTri) (bi bj : Fin 3) : IntTri :=
  let d : Fin 3 → ℤ := ![T.d0, T.d1, T.d2]
  let h : Fin 3 → ℤ := ![T.h0, T.h1, T.h2]
  let dm := d bi + d bj
  let hm := h bi + h bj
  let nd (k : Fin 3) := if k = bi then dm else 2 * d k
  let nh (k : Fin 3) := if k = bi then hm else 2 * h k
  ⟨nd 0, nh 0, nd 1, nh 1, nd 2, nh 2, 2 * T.den⟩

/-- Pure integer evaluation of `2 * 12 * den * 15000^2 * L_{th0_k + sh/5000}(face2Pt(dn/den, hn/den), (hn/den) e_m; nu/5000)`. -/
def leafLInt (k : Fin 3) (sh nu0 nu1 nu2 dn hn den : ℤ) (m : Fin 3) : ℤ :=
  let th : Fin 3 → ℤ :=
    match k with
    | 0 => ![11875 + 3 * sh, -3125 + 3 * sh, -3125 + 3 * sh]
    | 1 => ![-6875 + 3 * sh, 8125 + 3 * sh, -6875 + 3 * sh]
    | 2 => ![-6875 + 3 * sh, -6875 + 3 * sh, 8125 + 3 * sh]
  let mu : Fin 3 → ℤ := ![-3750, 0, 0]
  let nu : Fin 3 → ℤ := ![3 * nu0, 3 * nu1, 3 * nu2]
  let a0 := 2 * den + 12 * dn - 12 * hn
  let a1 := 5 * den + 18 * dn
  let a2 := 5 * den - 30 * dn
  let p1 := a0 * (th 0 - mu 0) ^ 2 + a1 * (th 1 - mu 1) ^ 2 + a2 * (th 2 - mu 2) ^ 2
  let p2 := 12 * hn * (th m - nu m) ^ 2
  p1 + p2

/-- Pure integer vertex check: checks `t_{ij} L_i + (1 - t_{ij}) L_j ≤ 543/5000` across all
3 pairs `(0,1), (0,2), (1,2)` and all 3 basis pulls `m ∈ {0, 1, 2}`. -/
def checkVertexInt (nu0 nu1 nu2 sh0 sh1 sh2 t01 t02 t12 dn hn den : ℤ) : Bool :=
  let rhs : ℤ := 543 * (2 * 12 * den * 15000 * 15000)
  let okPair (ki kj : Fin 3) (shi shj tp : ℤ) : Bool :=
    [0, 1, 2].all fun m =>
      let li := leafLInt ki shi nu0 nu1 nu2 dn hn den m
      let lj := leafLInt kj shj nu0 nu1 nu2 dn hn den m
      decide (tp * li + (5000 - tp) * lj ≤ rhs)
  okPair 0 1 sh0 sh1 t01 && okPair 0 2 sh0 sh2 t02 && okPair 1 2 sh1 sh2 t12

/-- Shift numerators (denominator 5000). Labels `1` and `2` share `otherCodes` so `1 ↔ 2`
symmetry preserves the 185-instance adversarial menu (`25 + 80 + 80 = 185`). -/
def firstCodes : List ℤ :=
  [-400, -300, -225, -200, -150, -125, -100, -75, -50, -45, -40, -30, -25, -15,
    -10, -5, 0, 5, 15, 19, 25, 30, 40, 44, 75]

def otherCodes : List ℤ :=
  [-1750, -1675, -1000, -900, -850, -800, -725, -650, -500, -475, -450, -400, -375, -325,
    -300, -275, -250, -225, -200, -175, -150, -125, -110, -106, -105, -100, -95, -85,
    -84, -80, -75, -65, -60, -54, -50, -35, -30, -25, 0, 25, 30, 35,
    50, 60, 72, 75, 80, 82, 85, 89, 90, 95, 100, 115, 125, 135,
    150, 175, 200, 225, 250, 275, 300, 325, 350, 375, 400, 475, 550, 600,
    625, 650, 700, 775, 800, 875, 900, 975, 1800, 1875]

def shiftCodes (k : Fin 3) : List ℤ := if k = 0 then firstCodes else otherCodes

/-- Cardinality and deduplication of the finite 185-instance adversarial menu. -/
theorem shift_menu_size :
    firstCodes.Nodup ∧ otherCodes.Nodup ∧ firstCodes.length = 25 ∧
    otherCodes.length = 80 ∧ firstCodes.length + 2 * otherCodes.length = 185 := by
  decide

/-- Causal cover at exit point `a` with remaining budget `h`:
the reference mean `ν` and the 3 candidate shifts `sh` (drawn from the fixed 185-code menu)
are chosen BEFORE observing the Phase-2 allocation `b ∈ h Δ_3`. Only the two winning labels
`i ≠ j` may depend on `b`. -/
def CausalCover (a : Fin 3 → ℝ) (h : ℝ) : Prop :=
  ∃ ν sh : Fin 3 → ℝ, (∀ j, |ν j| ≤ 1) ∧
    (∀ k, ∃ z ∈ shiftCodes k, sh k = (z : ℝ) / 5000) ∧
    (∀ k j, |shiftedTh0 k (sh k) j| ≤ 1) ∧
    ∀ b : Fin 3 → ℝ, (∀ m, 0 ≤ b m) → b 0 + b 1 + b 2 = h →
      ∃ i j : Fin 3, i ≠ j ∧
        twoStageKL (shiftedTh0 i (sh i)) a b ν ≤ 543 / 5000 ∧
        twoStageKL (shiftedTh0 j (sh j)) a b ν ≤ 543 / 5000

/-- Pure integer leaf check: verifies bounds `|nu_j| ≤ 5000`, `|th_k[j]| ≤ 15000`, `0 ≤ t ≤ 5000`,
menu membership in `firstCodes`/`otherCodes`, and `checkVertexInt` at all 3 triangle vertices. -/
def checkLeafInt (T : IntTri) (nu0 nu1 nu2 sh0 sh1 sh2 t01 t02 t12 : ℤ) : Bool :=
  decide (0 < T.den) &&
  decide (-5000 ≤ nu0 ∧ nu0 ≤ 5000) &&
  decide (-5000 ≤ nu1 ∧ nu1 ≤ 5000) &&
  decide (-5000 ≤ nu2 ∧ nu2 ≤ 5000) &&
  decide (0 ≤ t01 ∧ t01 ≤ 5000) &&
  decide (0 ≤ t02 ∧ t02 ≤ 5000) &&
  decide (0 ≤ t12 ∧ t12 ≤ 5000) &&
  decide (-3125 ≤ 3 * sh0 ∧ 3 * sh0 ≤ 3125) &&
  decide (-6875 ≤ 3 * sh1 ∧ 3 * sh1 ≤ 6875) &&
  decide (-6875 ≤ 3 * sh2 ∧ 3 * sh2 ≤ 6875) &&
  checkVertexInt nu0 nu1 nu2 sh0 sh1 sh2 t01 t02 t12 T.d0 T.h0 T.den &&
  checkVertexInt nu0 nu1 nu2 sh0 sh1 sh2 t01 t02 t12 T.d1 T.h1 T.den &&
  checkVertexInt nu0 nu1 nu2 sh0 sh1 sh2 t01 t02 t12 T.d2 T.h2 T.den &&
  decide (sh0 ∈ firstCodes) && decide (sh1 ∈ otherCodes) && decide (sh2 ∈ otherCodes)

/-- Pure integer recursive tree checker for `ConvTree`. -/
def checkConvTree : ConvTree → IntTri → Bool
  | .split bi bj l r, T =>
      decide (bi ≠ bj) &&
      checkConvTree l (bisectLeft T bi bj) &&
      checkConvTree r (bisectRight T bi bj)
  | .leaf nu0 nu1 nu2 sh0 sh1 sh2 t01 t02 t12, T =>
      checkLeafInt T nu0 nu1 nu2 sh0 sh1 sh2 t01 t02 t12

/-- Bisection coverage lemma: every point in `T` lies in `bisectLeft T bi bj` or `bisectRight T bi bj`. -/
lemma bisect_cover {T : IntTri} {bi bj : Fin 3} (hne : bi ≠ bj) {d h : ℝ} (hIn : InIntTri T d h) :
    InIntTri (bisectLeft T bi bj) d h ∨ InIntTri (bisectRight T bi bj) d h := by
  obtain ⟨hden, l0, l1, l2, hl0, hl1, hl2, hlsum, hd, hh⟩ := hIn
  have hden2 : 0 < ((2 * T.den : ℤ) : ℝ) := by push_cast; linarith
  have hden_ne : (T.den : ℝ) ≠ 0 := hden.ne'
  -- Handle the 6 ordered pairs (bi, bj) cleanly by case analysis
  match bi, bj with
  | 0, 0 | 1, 1 | 2, 2 => exact False.elim (hne rfl)
  | 0, 1 =>
    by_cases hcmp : l0 ≤ l1
    · right
      refine ⟨hden2, 2 * l0, l1 - l0, l2, by linarith, by linarith, hl2, by linarith, ?_, ?_⟩
      · rw [hd]; simp [bisectRight]; field_simp; ring
      · rw [hh]; simp [bisectRight]; field_simp; ring
    · left
      refine ⟨hden2, l0 - l1, 2 * l1, l2, by linarith, by linarith, hl2, by linarith, ?_, ?_⟩
      · rw [hd]; simp [bisectLeft]; field_simp; ring
      · rw [hh]; simp [bisectLeft]; field_simp; ring
  | 1, 0 =>
    by_cases hcmp : l1 ≤ l0
    · right
      refine ⟨hden2, l0 - l1, 2 * l1, l2, by linarith, by linarith, hl2, by linarith, ?_, ?_⟩
      · rw [hd]; simp [bisectRight]; field_simp; ring
      · rw [hh]; simp [bisectRight]; field_simp; ring
    · left
      refine ⟨hden2, 2 * l0, l1 - l0, l2, by linarith, by linarith, hl2, by linarith, ?_, ?_⟩
      · rw [hd]; simp [bisectLeft]; field_simp; ring
      · rw [hh]; simp [bisectLeft]; field_simp; ring
  | 0, 2 =>
    by_cases hcmp : l0 ≤ l2
    · right
      refine ⟨hden2, 2 * l0, l1, l2 - l0, by linarith, hl1, by linarith, by linarith, ?_, ?_⟩
      · rw [hd]; simp [bisectRight]; field_simp; ring
      · rw [hh]; simp [bisectRight]; field_simp; ring
    · left
      refine ⟨hden2, l0 - l2, l1, 2 * l2, by linarith, hl1, by linarith, by linarith, ?_, ?_⟩
      · rw [hd]; simp [bisectLeft]; field_simp; ring
      · rw [hh]; simp [bisectLeft]; field_simp; ring
  | 2, 0 =>
    by_cases hcmp : l2 ≤ l0
    · right
      refine ⟨hden2, l0 - l2, l1, 2 * l2, by linarith, hl1, by linarith, by linarith, ?_, ?_⟩
      · rw [hd]; simp [bisectRight]; field_simp; ring
      · rw [hh]; simp [bisectRight]; field_simp; ring
    · left
      refine ⟨hden2, 2 * l0, l1, l2 - l0, by linarith, hl1, by linarith, by linarith, ?_, ?_⟩
      · rw [hd]; simp [bisectLeft]; field_simp; ring
      · rw [hh]; simp [bisectLeft]; field_simp; ring
  | 1, 2 =>
    by_cases hcmp : l1 ≤ l2
    · right
      refine ⟨hden2, l0, 2 * l1, l2 - l1, hl0, by linarith, by linarith, by linarith, ?_, ?_⟩
      · rw [hd]; simp [bisectRight]; field_simp; ring
      · rw [hh]; simp [bisectRight]; field_simp; ring
    · left
      refine ⟨hden2, l0, l1 - l2, 2 * l2, hl0, by linarith, by linarith, by linarith, ?_, ?_⟩
      · rw [hd]; simp [bisectLeft]; field_simp; ring
      · rw [hh]; simp [bisectLeft]; field_simp; ring
  | 2, 1 =>
    by_cases hcmp : l2 ≤ l1
    · right
      refine ⟨hden2, l0, l1 - l2, 2 * l2, hl0, by linarith, by linarith, by linarith, ?_, ?_⟩
      · rw [hd]; simp [bisectRight]; field_simp; ring
      · rw [hh]; simp [bisectRight]; field_simp; ring
    · left
      refine ⟨hden2, l0, 2 * l1, l2 - l1, hl0, by linarith, by linarith, by linarith, ?_, ?_⟩
      · rw [hd]; simp [bisectLeft]; field_simp; ring
      · rw [hh]; simp [bisectLeft]; field_simp; ring

/-- Exact identity matching `leafLInt` to real `twoStageKL` at a rational vertex `(dn/den, hn/den)`. -/
lemma leafLInt_eq_real (k : Fin 3) (sh nu0 nu1 nu2 dn hn den : ℤ) (hden : (0 : ℝ) < (den : ℝ)) (m : Fin 3) :
    let θ := shiftedTh0 k ((sh : ℝ) / 5000)
    let ν : Fin 3 → ℝ := ![(nu0 : ℝ) / 5000, (nu1 : ℝ) / 5000, (nu2 : ℝ) / 5000]
    let d := (dn : ℝ) / (den : ℝ)
    let h := (hn : ℝ) / (den : ℝ)
    (leafLInt k sh nu0 nu1 nu2 dn hn den m : ℝ) / (2 * 12 * (den : ℝ) * 15000 * 15000) =
      (∑ j : Fin 3, face2Pt d h j * (θ j - mu1 j) ^ 2) / 2 + h * (θ m - ν m) ^ 2 / 2 := by
  have hden_ne : (den : ℝ) ≠ 0 := hden.ne'
  dsimp only
  match k, m with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp only [leafLInt, shiftedTh0, th0, mu1, face2Pt, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast
    field_simp
    ring

/-- Causal soundness of `checkConvTree`: if `checkConvTree tr T = true`, then for EVERY `(d, h)`
in `T` with `h ≥ 0`, `CausalCover (face2Pt d h) h` holds — i.e., `ν` and the 3 menu shifts `sh`
are fixed BEFORE choosing `b ∈ h Δ_3`. -/
theorem checkConvTree_sound (tr : ConvTree) :
    ∀ (T : IntTri), checkConvTree tr T = true →
      ∀ {d h : ℝ}, InIntTri T d h → 0 ≤ h →
        CausalCover (face2Pt d h) h := by
  induction tr with
  | split bi bj l r ihl ihr =>
    intro T hchk d h hIn hh
    simp only [checkConvTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases bisect_cover hchk.1.1 hIn with hL | hR
    · exact ihl _ hchk.1.2 hL hh
    · exact ihr _ hchk.2 hR hh
  | leaf nu0 nu1 nu2 sh0 sh1 sh2 t01 t02 t12 =>
    intro T hchk d h hIn hh
    simp only [checkConvTree, checkLeafInt, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hden_pos_i, hnu0⟩, hnu1⟩, hnu2⟩, ht01⟩, ht02⟩, ht12⟩, hsh0⟩, hsh1⟩, hsh2⟩,
      hv0⟩, hv1⟩, hv2⟩, hmem0⟩, hmem1⟩, hmem2⟩ := hchk
    obtain ⟨hden, l0, l1, l2, hl0, hl1, hl2, hlsum, hd_eq, hh_eq⟩ := hIn
    let ν : Fin 3 → ℝ := ![(nu0 : ℝ) / 5000, (nu1 : ℝ) / 5000, (nu2 : ℝ) / 5000]
    let sh : Fin 3 → ℝ := ![(sh0 : ℝ) / 5000, (sh1 : ℝ) / 5000, (sh2 : ℝ) / 5000]
    have hν_bd : ∀ j : Fin 3, |ν j| ≤ 1 := by
      intro j
      match j with
      | 0 =>
        simp only [ν, Matrix.cons_val_zero]; rw [abs_le]
        have hlo : (-5000 : ℝ) ≤ (nu0 : ℝ) := by exact_mod_cast hnu0.1
        have hhi : (nu0 : ℝ) ≤ 5000 := by exact_mod_cast hnu0.2
        constructor <;> linarith
      | 1 =>
        simp only [ν, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [abs_le]
        have hlo : (-5000 : ℝ) ≤ (nu1 : ℝ) := by exact_mod_cast hnu1.1
        have hhi : (nu1 : ℝ) ≤ 5000 := by exact_mod_cast hnu1.2
        constructor <;> linarith
      | 2 =>
        simp only [ν, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; rw [abs_le]
        have hlo : (-5000 : ℝ) ≤ (nu2 : ℝ) := by exact_mod_cast hnu2.1
        have hhi : (nu2 : ℝ) ≤ 5000 := by exact_mod_cast hnu2.2
        constructor <;> linarith
    have hsh_mem : ∀ k : Fin 3, ∃ z ∈ shiftCodes k, sh k = (z : ℝ) / 5000 := by
      intro k
      match k with
      | 0 => exact ⟨sh0, hmem0, rfl⟩
      | 1 => exact ⟨sh1, hmem1, rfl⟩
      | 2 => exact ⟨sh2, hmem2, rfl⟩
    have hth_bd : ∀ k j : Fin 3, |shiftedTh0 k (sh k) j| ≤ 1 := by
      intro k j
      have hs0a : (-3125 : ℝ) ≤ 3 * (sh0 : ℝ) := by exact_mod_cast hsh0.1
      have hs0b : 3 * (sh0 : ℝ) ≤ 3125 := by exact_mod_cast hsh0.2
      have hs1a : (-6875 : ℝ) ≤ 3 * (sh1 : ℝ) := by exact_mod_cast hsh1.1
      have hs1b : 3 * (sh1 : ℝ) ≤ 6875 := by exact_mod_cast hsh1.2
      have hs2a : (-6875 : ℝ) ≤ 3 * (sh2 : ℝ) := by exact_mod_cast hsh2.1
      have hs2b : 3 * (sh2 : ℝ) ≤ 6875 := by exact_mod_cast hsh2.2
      match k, j with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
        simp only [shiftedTh0, th0, sh, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [abs_le]; constructor <;> linarith
    refine ⟨ν, sh, hν_bd, hsh_mem, hth_bd, ?_⟩
    intro b hb0 hbsum
    -- Helper: extract real pairwise weighted KL bound at (d, h, b) from the 3 vertex checks
    have hpair : ∀ (ki kj : Fin 3) (shi shj tp : ℤ),
        (0 ≤ tp ∧ tp ≤ 5000) →
        (sh ki = (shi : ℝ) / 5000) → (sh kj = (shj : ℝ) / 5000) →
        (∀ m : Fin 3,
          tp * leafLInt ki shi nu0 nu1 nu2 T.d0 T.h0 T.den m +
            (5000 - tp) * leafLInt kj shj nu0 nu1 nu2 T.d0 T.h0 T.den m ≤
            543 * (2 * 12 * T.den * 15000 * 15000)) →
        (∀ m : Fin 3,
          tp * leafLInt ki shi nu0 nu1 nu2 T.d1 T.h1 T.den m +
            (5000 - tp) * leafLInt kj shj nu0 nu1 nu2 T.d1 T.h1 T.den m ≤
            543 * (2 * 12 * T.den * 15000 * 15000)) →
        (∀ m : Fin 3,
          tp * leafLInt ki shi nu0 nu1 nu2 T.d2 T.h2 T.den m +
            (5000 - tp) * leafLInt kj shj nu0 nu1 nu2 T.d2 T.h2 T.den m ≤
            543 * (2 * 12 * T.den * 15000 * 15000)) →
        ((tp : ℝ) / 5000) * twoStageKL (shiftedTh0 ki (sh ki)) (face2Pt d h) b ν +
          (1 - (tp : ℝ) / 5000) * twoStageKL (shiftedTh0 kj (sh kj)) (face2Pt d h) b ν ≤
          543 / 5000 := by
      intro ki kj shi shj tp htp hshi hshj hM0 hM1 hM2
      -- First prove each vertex bound in ℝ for each basis pull m
      have hvert : ∀ (dn hn : ℤ),
          (∀ m : Fin 3,
            tp * leafLInt ki shi nu0 nu1 nu2 dn hn T.den m +
              (5000 - tp) * leafLInt kj shj nu0 nu1 nu2 dn hn T.den m ≤
              543 * (2 * 12 * T.den * 15000 * 15000)) →
          ∀ m : Fin 3,
            ((tp : ℝ) / 5000) * ((∑ j : Fin 3, face2Pt ((dn : ℝ) / (T.den : ℝ)) ((hn : ℝ) / (T.den : ℝ)) j *
              (shiftedTh0 ki (sh ki) j - mu1 j) ^ 2) / 2 +
              ((hn : ℝ) / (T.den : ℝ)) * (shiftedTh0 ki (sh ki) m - ν m) ^ 2 / 2) +
            (1 - (tp : ℝ) / 5000) * ((∑ j : Fin 3, face2Pt ((dn : ℝ) / (T.den : ℝ)) ((hn : ℝ) / (T.den : ℝ)) j *
              (shiftedTh0 kj (sh kj) j - mu1 j) ^ 2) / 2 +
              ((hn : ℝ) / (T.den : ℝ)) * (shiftedTh0 kj (sh kj) m - ν m) ^ 2 / 2) ≤ 543 / 5000 := by
        intro dn hn hM m
        rw [hshi, hshj]
        rw [← leafLInt_eq_real ki shi nu0 nu1 nu2 dn hn T.den hden m]
        rw [← leafLInt_eq_real kj shj nu0 nu1 nu2 dn hn T.den hden m]
        have hMr : (tp : ℝ) * (leafLInt ki shi nu0 nu1 nu2 dn hn T.den m : ℝ) +
            (5000 - (tp : ℝ)) * (leafLInt kj shj nu0 nu1 nu2 dn hn T.den m : ℝ) ≤
            543 * (2 * 12 * (T.den : ℝ) * 15000 * 15000) := by
          exact_mod_cast hM m
        have hposD : 0 < 5000 * (2 * 12 * (T.den : ℝ) * 15000 * 15000) := by positivity
        have hdiv := div_le_div_of_nonneg_right hMr hposD.le
        have hlhs :
            ((tp : ℝ) * (leafLInt ki shi nu0 nu1 nu2 dn hn T.den m : ℝ) +
              (5000 - (tp : ℝ)) * (leafLInt kj shj nu0 nu1 nu2 dn hn T.den m : ℝ)) /
              (5000 * (2 * 12 * (T.den : ℝ) * 15000 * 15000)) =
            ((tp : ℝ) / 5000) * ((leafLInt ki shi nu0 nu1 nu2 dn hn T.den m : ℝ) /
              (2 * 12 * (T.den : ℝ) * 15000 * 15000)) +
            (1 - (tp : ℝ) / 5000) * ((leafLInt kj shj nu0 nu1 nu2 dn hn T.den m : ℝ) /
              (2 * 12 * (T.den : ℝ) * 15000 * 15000)) := by
          field_simp
        have hrhs :
            (543 * (2 * 12 * (T.den : ℝ) * 15000 * 15000)) /
              (5000 * (2 * 12 * (T.den : ℝ) * 15000 * 15000)) = 543 / 5000 := by
          field_simp
        linarith
      -- Combine the 3 vertices via convex weights l0, l1, l2 (affine in (d, h)!)
      have hbasis_comb : ∀ m : Fin 3,
          ((tp : ℝ) / 5000) * ((∑ j : Fin 3, face2Pt d h j * (shiftedTh0 ki (sh ki) j - mu1 j) ^ 2) / 2 +
            h * (shiftedTh0 ki (sh ki) m - ν m) ^ 2 / 2) +
          (1 - (tp : ℝ) / 5000) * ((∑ j : Fin 3, face2Pt d h j * (shiftedTh0 kj (sh kj) j - mu1 j) ^ 2) / 2 +
            h * (shiftedTh0 kj (sh kj) m - ν m) ^ 2 / 2) ≤ 543 / 5000 := by
        intro m
        have hw0 := mul_le_mul_of_nonneg_left (hvert T.d0 T.h0 hM0 m) hl0
        have hw1 := mul_le_mul_of_nonneg_left (hvert T.d1 T.h1 hM1 m) hl1
        have hw2 := mul_le_mul_of_nonneg_left (hvert T.d2 T.h2 hM2 m) hl2
        have haff : ∀ (θ : Fin 3 → ℝ),
            (∑ j : Fin 3, face2Pt d h j * (θ j - mu1 j) ^ 2) / 2 + h * (θ m - ν m) ^ 2 / 2 =
            l0 * ((∑ j : Fin 3, face2Pt ((T.d0 : ℝ) / (T.den : ℝ)) ((T.h0 : ℝ) / (T.den : ℝ)) j * (θ j - mu1 j) ^ 2) / 2 +
              ((T.h0 : ℝ) / (T.den : ℝ)) * (θ m - ν m) ^ 2 / 2) +
            l1 * ((∑ j : Fin 3, face2Pt ((T.d1 : ℝ) / (T.den : ℝ)) ((T.h1 : ℝ) / (T.den : ℝ)) j * (θ j - mu1 j) ^ 2) / 2 +
              ((T.h1 : ℝ) / (T.den : ℝ)) * (θ m - ν m) ^ 2 / 2) +
            l2 * ((∑ j : Fin 3, face2Pt ((T.d2 : ℝ) / (T.den : ℝ)) ((T.h2 : ℝ) / (T.den : ℝ)) j * (θ j - mu1 j) ^ 2) / 2 +
              ((T.h2 : ℝ) / (T.den : ℝ)) * (θ m - ν m) ^ 2 / 2) := by
          intro θ
          have hface : ∀ j : Fin 3, face2Pt d h j =
              l0 * face2Pt ((T.d0 : ℝ) / (T.den : ℝ)) ((T.h0 : ℝ) / (T.den : ℝ)) j +
              l1 * face2Pt ((T.d1 : ℝ) / (T.den : ℝ)) ((T.h1 : ℝ) / (T.den : ℝ)) j +
              l2 * face2Pt ((T.d2 : ℝ) / (T.den : ℝ)) ((T.h2 : ℝ) / (T.den : ℝ)) j := by
            intro j
            match j with
            | 0 =>
              simp only [face2Pt, Matrix.cons_val_zero]
              rw [hd_eq, hh_eq]; linear_combination (1 / 6 : ℝ) * hlsum.symm
            | 1 =>
              simp only [face2Pt, Matrix.cons_val_one, Matrix.cons_val_zero]
              rw [hd_eq]; linear_combination (5 / 12 : ℝ) * hlsum.symm
            | 2 =>
              simp only [face2Pt, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
              rw [hd_eq]; linear_combination (5 / 12 : ℝ) * hlsum.symm
          simp only [Fin.sum_univ_three]
          rw [hface 0, hface 1, hface 2, hh_eq]
          ring
        rw [haff (shiftedTh0 ki (sh ki)), haff (shiftedTh0 kj (sh kj))]
        linarith
      -- Finally combine over b ∈ h Δ_3
      by_cases hh0 : h = 0
      · have hb_zero : ∀ m : Fin 3, b m = 0 := by
          intro m; match m with
          | 0 => linarith [hb0 0, hb0 1, hb0 2]
          | 1 => linarith [hb0 0, hb0 1, hb0 2]
          | 2 => linarith [hb0 0, hb0 1, hb0 2]
        have h0 := hbasis_comb 0
        unfold twoStageKL
        simp only [Fin.sum_univ_three, hb_zero, hh0, zero_mul, add_zero, zero_div] at h0 ⊢
        exact h0
      · have hh_pos : 0 < h := lt_of_le_of_ne hh (Ne.symm hh0)
        have h0 := mul_le_mul_of_nonneg_left (hbasis_comb 0) (hb0 0)
        have h1 := mul_le_mul_of_nonneg_left (hbasis_comb 1) (hb0 1)
        have h2 := mul_le_mul_of_nonneg_left (hbasis_comb 2) (hb0 2)
        have hcomb :
            h * (((tp : ℝ) / 5000) * twoStageKL (shiftedTh0 ki (sh ki)) (face2Pt d h) b ν +
              (1 - (tp : ℝ) / 5000) * twoStageKL (shiftedTh0 kj (sh kj)) (face2Pt d h) b ν) ≤
            h * (543 / 5000) := by
          unfold twoStageKL
          simp only [Fin.sum_univ_three] at h0 h1 h2 ⊢
          have hid :
              b 0 * (((tp : ℝ) / 5000) * ((face2Pt d h 0 * (shiftedTh0 ki (sh ki) 0 - mu1 0) ^ 2 +
                face2Pt d h 1 * (shiftedTh0 ki (sh ki) 1 - mu1 1) ^ 2 +
                face2Pt d h 2 * (shiftedTh0 ki (sh ki) 2 - mu1 2) ^ 2) / 2 +
                h * (shiftedTh0 ki (sh ki) 0 - ν 0) ^ 2 / 2) +
                (1 - (tp : ℝ) / 5000) * ((face2Pt d h 0 * (shiftedTh0 kj (sh kj) 0 - mu1 0) ^ 2 +
                face2Pt d h 1 * (shiftedTh0 kj (sh kj) 1 - mu1 1) ^ 2 +
                face2Pt d h 2 * (shiftedTh0 kj (sh kj) 2 - mu1 2) ^ 2) / 2 +
                h * (shiftedTh0 kj (sh kj) 0 - ν 0) ^ 2 / 2)) +
              b 1 * (((tp : ℝ) / 5000) * ((face2Pt d h 0 * (shiftedTh0 ki (sh ki) 0 - mu1 0) ^ 2 +
                face2Pt d h 1 * (shiftedTh0 ki (sh ki) 1 - mu1 1) ^ 2 +
                face2Pt d h 2 * (shiftedTh0 ki (sh ki) 2 - mu1 2) ^ 2) / 2 +
                h * (shiftedTh0 ki (sh ki) 1 - ν 1) ^ 2 / 2) +
                (1 - (tp : ℝ) / 5000) * ((face2Pt d h 0 * (shiftedTh0 kj (sh kj) 0 - mu1 0) ^ 2 +
                face2Pt d h 1 * (shiftedTh0 kj (sh kj) 1 - mu1 1) ^ 2 +
                face2Pt d h 2 * (shiftedTh0 kj (sh kj) 2 - mu1 2) ^ 2) / 2 +
                h * (shiftedTh0 kj (sh kj) 1 - ν 1) ^ 2 / 2)) +
              b 2 * (((tp : ℝ) / 5000) * ((face2Pt d h 0 * (shiftedTh0 ki (sh ki) 0 - mu1 0) ^ 2 +
                face2Pt d h 1 * (shiftedTh0 ki (sh ki) 1 - mu1 1) ^ 2 +
                face2Pt d h 2 * (shiftedTh0 ki (sh ki) 2 - mu1 2) ^ 2) / 2 +
                h * (shiftedTh0 ki (sh ki) 2 - ν 2) ^ 2 / 2) +
                (1 - (tp : ℝ) / 5000) * ((face2Pt d h 0 * (shiftedTh0 kj (sh kj) 0 - mu1 0) ^ 2 +
                face2Pt d h 1 * (shiftedTh0 kj (sh kj) 1 - mu1 1) ^ 2 +
                face2Pt d h 2 * (shiftedTh0 kj (sh kj) 2 - mu1 2) ^ 2) / 2 +
                h * (shiftedTh0 kj (sh kj) 2 - ν 2) ^ 2 / 2)) =
              h * (((tp : ℝ) / 5000) * ((face2Pt d h 0 * (shiftedTh0 ki (sh ki) 0 - mu1 0) ^ 2 +
                face2Pt d h 1 * (shiftedTh0 ki (sh ki) 1 - mu1 1) ^ 2 +
                face2Pt d h 2 * (shiftedTh0 ki (sh ki) 2 - mu1 2) ^ 2) / 2 +
                (b 0 * (shiftedTh0 ki (sh ki) 0 - ν 0) ^ 2 +
                b 1 * (shiftedTh0 ki (sh ki) 1 - ν 1) ^ 2 +
                b 2 * (shiftedTh0 ki (sh ki) 2 - ν 2) ^ 2) / 2) +
                (1 - (tp : ℝ) / 5000) * ((face2Pt d h 0 * (shiftedTh0 kj (sh kj) 0 - mu1 0) ^ 2 +
                face2Pt d h 1 * (shiftedTh0 kj (sh kj) 1 - mu1 1) ^ 2 +
                face2Pt d h 2 * (shiftedTh0 kj (sh kj) 2 - mu1 2) ^ 2) / 2 +
                (b 0 * (shiftedTh0 kj (sh kj) 0 - ν 0) ^ 2 +
                b 1 * (shiftedTh0 kj (sh kj) 1 - ν 1) ^ 2 +
                b 2 * (shiftedTh0 kj (sh kj) 2 - ν 2) ^ 2) / 2)) := by
            rw [← hbsum]; ring
          have hB : b 0 * (543 / 5000 : ℝ) + b 1 * (543 / 5000) + b 2 * (543 / 5000) = h * (543 / 5000) := by
            rw [← hbsum]; ring
          linarith only [h0, h1, h2, hid, hB]
        exact le_of_mul_le_mul_left hcomb hh_pos
    -- Unpack the 3 vertex checks for all 3 pairs (0,1), (0,2), (1,2)
    have unpackV : ∀ {dn hn : ℤ},
        checkVertexInt nu0 nu1 nu2 sh0 sh1 sh2 t01 t02 t12 dn hn T.den = true →
        (∀ m : Fin 3, t01 * leafLInt 0 sh0 nu0 nu1 nu2 dn hn T.den m +
          (5000 - t01) * leafLInt 1 sh1 nu0 nu1 nu2 dn hn T.den m ≤ 543 * (2 * 12 * T.den * 15000 * 15000)) ∧
        (∀ m : Fin 3, t02 * leafLInt 0 sh0 nu0 nu1 nu2 dn hn T.den m +
          (5000 - t02) * leafLInt 2 sh2 nu0 nu1 nu2 dn hn T.den m ≤ 543 * (2 * 12 * T.den * 15000 * 15000)) ∧
        (∀ m : Fin 3, t12 * leafLInt 1 sh1 nu0 nu1 nu2 dn hn T.den m +
          (5000 - t12) * leafLInt 2 sh2 nu0 nu1 nu2 dn hn T.den m ≤ 543 * (2 * 12 * T.den * 15000 * 15000)) := by
      intro dn hn hcv
      simp only [checkVertexInt, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
        decide_eq_true_eq] at hcv
      refine ⟨fun m => by match m with | 0 => exact hcv.1.1.1 | 1 => exact hcv.1.1.2.1 | 2 => exact hcv.1.1.2.2,
              fun m => by match m with | 0 => exact hcv.1.2.1 | 1 => exact hcv.1.2.2.1 | 2 => exact hcv.1.2.2.2,
              fun m => by match m with | 0 => exact hcv.2.1 | 1 => exact hcv.2.2.1 | 2 => exact hcv.2.2.2⟩
    have u0 := unpackV hv0
    have u1 := unpackV hv1
    have u2 := unpackV hv2
    have hp01 := hpair 0 1 sh0 sh1 t01 ht01 rfl rfl u0.1 u1.1 u2.1
    have hp02 := hpair 0 2 sh0 sh2 t02 ht02 rfl rfl u0.2.1 u1.2.1 u2.2.1
    have hp12 := hpair 1 2 sh1 sh2 t12 ht12 rfl rfl u0.2.2 u1.2.2 u2.2.2
    -- From the 3 pairwise convex combinations ≤ 543/5000, at least TWO of L_0, L_1, L_2 are ≤ 543/5000!
    let L0 := twoStageKL (shiftedTh0 0 (sh 0)) (face2Pt d h) b ν
    let L1 := twoStageKL (shiftedTh0 1 (sh 1)) (face2Pt d h) b ν
    let L2 := twoStageKL (shiftedTh0 2 (sh 2)) (face2Pt d h) b ν
    have ht01_r : 0 ≤ (t01 : ℝ) / 5000 ∧ (t01 : ℝ) / 5000 ≤ 1 :=
      ⟨by have h : (0 : ℝ) ≤ (t01 : ℝ) := by exact_mod_cast ht01.1
          linarith,
       by have h : (t01 : ℝ) ≤ 5000 := by exact_mod_cast ht01.2
          linarith⟩
    have ht02_r : 0 ≤ (t02 : ℝ) / 5000 ∧ (t02 : ℝ) / 5000 ≤ 1 :=
      ⟨by have h : (0 : ℝ) ≤ (t02 : ℝ) := by exact_mod_cast ht02.1
          linarith,
       by have h : (t02 : ℝ) ≤ 5000 := by exact_mod_cast ht02.2
          linarith⟩
    have ht12_r : 0 ≤ (t12 : ℝ) / 5000 ∧ (t12 : ℝ) / 5000 ≤ 1 :=
      ⟨by have h : (0 : ℝ) ≤ (t12 : ℝ) := by exact_mod_cast ht12.1
          linarith,
       by have h : (t12 : ℝ) ≤ 5000 := by exact_mod_cast ht12.2
          linarith⟩
    have hconv_lt : ∀ {t a b c : ℝ}, 0 ≤ t → t ≤ 1 → c < a → c < b → c < t * a + (1 - t) * b := by
      intro t a b c ht0 ht1 ha hb
      by_cases ht : t = 0
      · subst ht; linarith
      · have h1 : 0 < t * (a - c) := mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht)) (by linarith)
        have h2 : 0 ≤ (1 - t) * (b - c) := mul_nonneg (by linarith) (by linarith)
        linarith
    by_cases hL0 : L0 ≤ 543 / 5000
    · by_cases hL1 : L1 ≤ 543 / 5000
      · exact ⟨0, 1, by decide, hL0, hL1⟩
      · push Not at hL1
        have hL2 : L2 ≤ 543 / 5000 := by
          by_contra hgt; push Not at hgt
          change ((t12 : ℝ) / 5000) * L1 + (1 - (t12 : ℝ) / 5000) * L2 ≤ 543 / 5000 at hp12
          exact (hconv_lt ht12_r.1 ht12_r.2 hL1 hgt).not_ge hp12
        exact ⟨0, 2, by decide, hL0, hL2⟩
    · push Not at hL0
      have hL1 : L1 ≤ 543 / 5000 := by
        by_contra hgt; push Not at hgt
        change ((t01 : ℝ) / 5000) * L0 + (1 - (t01 : ℝ) / 5000) * L1 ≤ 543 / 5000 at hp01
        exact (hconv_lt ht01_r.1 ht01_r.2 hL0 hgt).not_ge hp01
      have hL2 : L2 ≤ 543 / 5000 := by
        by_contra hgt; push Not at hgt
        change ((t02 : ℝ) / 5000) * L0 + (1 - (t02 : ℝ) / 5000) * L2 ≤ 543 / 5000 at hp02
        exact (hconv_lt ht02_r.1 ht02_r.2 hL0 hgt).not_ge hp02
      exact ⟨1, 2, by decide, hL1, hL2⟩

/-- Helper: build an `IntTri` from three rational `(d, h)` pairs. -/
def mkIntTri (p0 p1 p2 : (ℤ × ℤ) × (ℤ × ℤ)) : IntTri :=
  let ((d0n, d0d), (h0n, h0d)) := p0
  let ((d1n, d1d), (h1n, h1d)) := p1
  let ((d2n, d2d), (h2n, h2d)) := p2
  let D := d0d * h0d * d1d * h1d * d2d * h2d
  ⟨d0n * (D / d0d), h0n * (D / h0d),
   d1n * (D / d1d), h1n * (D / h1d),
   d2n * (D / d2d), h2n * (D / h2d), D⟩

lemma inIntTri_mkIntTri {p0 p1 p2 : (ℤ × ℤ) × (ℤ × ℤ)}
    (hd0 : 0 < p0.1.2) (hh0 : 0 < p0.2.2)
    (hd1 : 0 < p1.1.2) (hh1 : 0 < p1.2.2)
    (hd2 : 0 < p2.1.2) (hh2 : 0 < p2.2.2)
    {d h l0 l1 l2 : ℝ} (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hlsum : l0 + l1 + l2 = 1)
    (hd : d = l0 * ((p0.1.1 : ℝ) / (p0.1.2 : ℝ)) + l1 * ((p1.1.1 : ℝ) / (p1.1.2 : ℝ)) +
      l2 * ((p2.1.1 : ℝ) / (p2.1.2 : ℝ)))
    (hh : h = l0 * ((p0.2.1 : ℝ) / (p0.2.2 : ℝ)) + l1 * ((p1.2.1 : ℝ) / (p1.2.2 : ℝ)) +
      l2 * ((p2.2.1 : ℝ) / (p2.2.2 : ℝ))) :
    InIntTri (mkIntTri p0 p1 p2) d h := by
  rcases p0 with ⟨⟨d0n, d0d⟩, ⟨h0n, h0d⟩⟩
  rcases p1 with ⟨⟨d1n, d1d⟩, ⟨h1n, h1d⟩⟩
  rcases p2 with ⟨⟨d2n, d2d⟩, ⟨h2n, h2d⟩⟩
  dsimp only at hd0 hh0 hd1 hh1 hd2 hh2 hd hh
  have hd0r : (0 : ℝ) < (d0d : ℝ) := by exact_mod_cast hd0
  have hh0r : (0 : ℝ) < (h0d : ℝ) := by exact_mod_cast hh0
  have hd1r : (0 : ℝ) < (d1d : ℝ) := by exact_mod_cast hd1
  have hh1r : (0 : ℝ) < (h1d : ℝ) := by exact_mod_cast hh1
  have hd2r : (0 : ℝ) < (d2d : ℝ) := by exact_mod_cast hd2
  have hh2r : (0 : ℝ) < (h2d : ℝ) := by exact_mod_cast hh2
  let D : ℤ := d0d * h0d * d1d * h1d * d2d * h2d
  have hDr : (0 : ℝ) < (D : ℝ) := by dsimp only [D]; push_cast; positivity
  have hdiv : ∀ (x y : ℤ), y ∣ D → (0 : ℝ) < (y : ℝ) →
      ((x * (D / y) : ℤ) : ℝ) / (D : ℝ) = (x : ℝ) / (y : ℝ) := by
    intro x y ⟨k, hk⟩ hy
    have hyz : y ≠ 0 := by exact_mod_cast hy.ne'
    rw [hk, Int.mul_ediv_cancel_left k hyz]
    push_cast
    have hkr : (k : ℝ) ≠ 0 := by
      intro h0; have : (D : ℝ) = 0 := by rw [hk]; push_cast; rw [h0, mul_zero]
      exact hDr.ne' this
    field_simp [hy.ne', hkr]
  refine ⟨hDr, l0, l1, l2, hl0, hl1, hl2, hlsum, ?_, ?_⟩
  · simp only [mkIntTri]
    rw [add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc]
    rw [hdiv d0n d0d ⟨h0d * d1d * h1d * d2d * h2d, by dsimp only [D]; ring⟩ hd0r,
        hdiv d1n d1d ⟨d0d * h0d * h1d * d2d * h2d, by dsimp only [D]; ring⟩ hd1r,
        hdiv d2n d2d ⟨d0d * h0d * d1d * h1d * h2d, by dsimp only [D]; ring⟩ hd2r]
    exact hd
  · simp only [mkIntTri]
    rw [add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc]
    rw [hdiv h0n h0d ⟨d0d * d1d * h1d * d2d * h2d, by dsimp only [D]; ring⟩ hh0r,
        hdiv h1n h1d ⟨d0d * h0d * d1d * d2d * h2d, by dsimp only [D]; ring⟩ hh1r,
        hdiv h2n h2d ⟨d0d * h0d * d1d * h1d * d2d, by dsimp only [D]; ring⟩ hh2r]
    exact hh

/-- Build the 11 exact integer root triangles tiling a single sector `[u1, u2]`. -/
def sectorRootTris (u1 u2 : ℤ × ℤ) : List IntTri :=
  let (un1, ud1) := u1
  let (un2, ud2) := u2
  let pt (un ud hn hd : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) := ((un * hn, ud * hd), (hn, hd))
  let rayEnd (un ud : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) :=
    if 2 * un ≤ ud then
      ((un, 6 * (ud - un)), (ud, 6 * (ud - un)))
    else
      ((1, 6), (ud, 6 * un))
  let O : (ℤ × ℤ) × (ℤ × ℤ) := ((0, 1), (0, 1))
  let r0 := (1, 500)
  let r1 := (1, 150)
  let r2 := (1, 50)
  let r3 := (1, 20)
  let r4 := (1, 8)
  let quadTris (ha hb : ℤ × ℤ) : List IntTri :=
    let A1 := pt un1 ud1 ha.1 ha.2
    let A2 := pt un2 ud2 ha.1 ha.2
    let B1 := pt un1 ud1 hb.1 hb.2
    let B2 := pt un2 ud2 hb.1 hb.2
    [mkIntTri A1 A2 B2, mkIntTri A1 B2 B1]
  let A1 := pt un1 ud1 r4.1 r4.2
  let A2 := pt un2 ud2 r4.1 r4.2
  let P1 := rayEnd un1 ud1
  let P2 := rayEnd un2 ud2
  [mkIntTri O (pt un1 ud1 r0.1 r0.2) (pt un2 ud2 r0.1 r0.2)] ++
  quadTris r0 r1 ++ quadTris r1 r2 ++ quadTris r2 r3 ++ quadTris r3 r4 ++
  [mkIntTri A1 A2 P2, mkIntTri A1 P2 P1]

/-- Check all 11 trees of a single sector `[u1, u2]`. -/
def checkSector (u1 u2 : ℤ × ℤ) (trees : List ConvTree) : Bool :=
  let tris := sectorRootTris u1 u2
  decide (trees.length = tris.length) &&
  (List.zip trees tris).all fun (tr, T) => checkConvTree tr T

/-- Pure-kernel verification of ALL 10 sectors (164 exact rational leaves) covering the
entire Face 2 middle wedge `u ∈ [1/3, 6/5]`! Zero `native_decide`, zero custom axioms! -/
theorem cert_sector0 : checkSector (1, 3) (5, 12) sector0Trees = true := by decide
theorem cert_sector1 : checkSector (5, 12) (1, 2) sector1Trees = true := by decide
theorem cert_sector2 : checkSector (1, 2) (7, 12) sector2Trees = true := by decide
theorem cert_sector3 : checkSector (7, 12) (2, 3) sector3Trees = true := by decide
theorem cert_sector4 : checkSector (2, 3) (3, 4) sector4Trees = true := by decide
theorem cert_sector5 : checkSector (3, 4) (5, 6) sector5Trees = true := by decide
theorem cert_sector6 : checkSector (5, 6) (11, 12) sector6Trees = true := by decide
theorem cert_sector7 : checkSector (11, 12) (1, 1) sector7Trees = true := by decide
theorem cert_sector8 : checkSector (1, 1) (11, 10) sector8Trees = true := by decide
theorem cert_sector9 : checkSector (11, 10) (6, 5) sector9Trees = true := by decide

/-- Convex-quadrilateral diagonal cover lemma:
if `(d, h)` is a convex combination of `A1 = (r1*ha, ha)`, `A2 = (r2*ha, ha)`,
`P2 = (r2*hP2, hP2)`, `P1 = (r1*hP1, hP1)` with `0 < ha < hP1` and `0 < ha < hP2`,
then `(d, h)` is a convex combination of EITHER `(A1, A2, P2)` OR `(A1, P2, P1)`. -/
lemma quad_diag_cover {r1 r2 ha hP1 hP2 d h w0 w1 w2 w3 : ℝ}
    (hha : 0 < ha) (h1 : ha < hP1) (h2 : ha < hP2)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hwsum : w0 + w1 + w2 + w3 = 1)
    (hd : d = w0 * (r1 * ha) + w1 * (r2 * ha) + w2 * (r2 * hP2) + w3 * (r1 * hP1))
    (hh : h = w0 * ha + w1 * ha + w2 * hP2 + w3 * hP1) :
    (∃ l0 l1 l2 : ℝ, 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ l0 + l1 + l2 = 1 ∧
      d = l0 * (r1 * ha) + l1 * (r2 * ha) + l2 * (r2 * hP2) ∧
      h = l0 * ha + l1 * ha + l2 * hP2) ∨
    (∃ l0 l1 l2 : ℝ, 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ l0 + l1 + l2 = 1 ∧
      d = l0 * (r1 * ha) + l1 * (r2 * hP2) + l2 * (r1 * hP1) ∧
      h = l0 * ha + l1 * hP2 + l2 * hP1) := by
  have hden : 0 < hP1 * hP2 - ha ^ 2 := by nlinarith
  let c := hP1 * (hP2 - ha) / (hP1 * hP2 - ha ^ 2)
  let dp := hP2 * (hP1 - ha) / (hP1 * hP2 - ha ^ 2)
  have hc0 : 0 < c := div_pos (by nlinarith) hden
  have hc1 : c < 1 := (div_lt_one hden).mpr (by nlinarith)
  have hdp0 : 0 < dp := div_pos (by nlinarith) hden
  have hdp1 : dp < 1 := (div_lt_one hden).mpr (by nlinarith)
  have h1mdp : 0 < 1 - dp := by linarith
  have hc_mul : c * (hP1 * hP2 - ha ^ 2) = hP1 * (hP2 - ha) := div_mul_cancel₀ _ hden.ne'
  have hdp_mul : dp * (hP1 * hP2 - ha ^ 2) = hP2 * (hP1 - ha) := div_mul_cancel₀ _ hden.ne'
  have hdiag_d : dp * (r2 * ha) + (1 - dp) * (r1 * hP1) = c * (r1 * ha) + (1 - c) * (r2 * hP2) := by
    apply mul_right_cancel₀ hden.ne'
    linear_combination (r2 * ha - r1 * hP1) * hdp_mul - (r1 * ha - r2 * hP2) * hc_mul
  have hdiag_h : dp * ha + (1 - dp) * hP1 = c * ha + (1 - c) * hP2 := by
    apply mul_right_cancel₀ hden.ne'
    linear_combination (ha - hP1) * hdp_mul - (ha - hP2) * hc_mul
  by_cases hcmp : w1 * (1 - dp) ≤ w3 * dp
  · right
    let α := w1 / dp
    have hα0 : 0 ≤ α := div_nonneg hw1 hdp0.le
    have hα_mul : α * dp = w1 := div_mul_cancel₀ w1 hdp0.ne'
    have hα_le : α * (1 - dp) ≤ w3 := by
      rw [show α * (1 - dp) = w1 * (1 - dp) / dp by dsimp only [α]; ring]
      exact (div_le_iff₀ hdp0).mpr hcmp
    refine ⟨w0 + α * c, w2 + α * (1 - c), w3 - α * (1 - dp),
      by nlinarith, by nlinarith, by linarith, by linarith, ?_, ?_⟩
    · linear_combination hd + α * hdiag_d - (r2 * ha) * hα_mul
    · linear_combination hh + α * hdiag_h - ha * hα_mul
  · left
    push Not at hcmp
    let β := w3 / (1 - dp)
    have hβ0 : 0 ≤ β := div_nonneg hw3 h1mdp.le
    have hβ_mul : β * (1 - dp) = w3 := div_mul_cancel₀ w3 h1mdp.ne'
    have hβ_le : β * dp ≤ w1 := by
      rw [show β * dp = w3 * dp / (1 - dp) by dsimp only [β]; ring]
      exact (div_le_iff₀ h1mdp).mpr hcmp.le
    refine ⟨w0 + β * c, w1 - β * dp, w2 + β * (1 - c),
      by nlinarith, by linarith, by nlinarith, by linarith, ?_, ?_⟩
    · linear_combination hd + β * hdiag_d - (r1 * hP1) * hβ_mul
    · linear_combination hh + β * hdiag_h - hP1 * hβ_mul

set_option maxHeartbeats 600000 in
/-- Tiling geometry theorem: for any sector `[u1, u2]` with `1/8 < h_max(u1)` and `1/8 < h_max(u2)`
whose rays both lie on the same side of `1/2`, every `(d, h)` in the sector (`h > 0`,
`u1 h ≤ d ≤ u2 h`, `d ≤ 1/6`, `h ≤ 1/6 + d`) lies in at least one of the 11 root triangles
`sectorRootTris u1 u2`. -/
lemma sector_tiling_cover {u1 u2 : ℤ × ℤ}
    (hun1 : 0 < u1.1) (hud1 : 0 < u1.2) (hun2 : 0 < u2.1) (hud2 : 0 < u2.2)
    (hu_ord : (u1.1 : ℝ) / (u1.2 : ℝ) < (u2.1 : ℝ) / (u2.2 : ℝ))
    (hsplit : (2 * u2.1 ≤ u2.2 ∧ 2 * u1.1 ≤ u1.2) ∨ (u1.2 ≤ 2 * u1.1 ∧ u2.2 < 2 * u2.1))
    (houter : (u2.1 : ℝ) / (u2.2 : ℝ) ≤ 6 / 5)
    {d h : ℝ} (hh : 0 < h)
    (hlo : (u1.1 : ℝ) / (u1.2 : ℝ) * h ≤ d) (hhi : d ≤ (u2.1 : ℝ) / (u2.2 : ℝ) * h)
    (hd16 : d ≤ 1 / 6) (hh16 : h ≤ 1 / 6 + d) :
    ∃ T ∈ sectorRootTris u1 u2, InIntTri T d h := by
  let r1 : ℝ := (u1.1 : ℝ) / (u1.2 : ℝ)
  let r2 : ℝ := (u2.1 : ℝ) / (u2.2 : ℝ)
  have hud1r : (0 : ℝ) < (u1.2 : ℝ) := by exact_mod_cast hud1
  have hud2r : (0 : ℝ) < (u2.2 : ℝ) := by exact_mod_cast hud2
  have hr1_pos : 0 < r1 := div_pos (by exact_mod_cast hun1) hud1r
  have hr2_pos : 0 < r2 := div_pos (by exact_mod_cast hun2) hud2r
  have hr_pos : 0 < r2 - r1 := sub_pos.mpr hu_ord
  let u := d / h
  have hu_ge : r1 ≤ u := (le_div_iff₀ hh).mpr hlo
  have hu_le : u ≤ r2 := (div_le_iff₀ hh).mpr hhi
  let s := (u - r1) / (r2 - r1)
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hr_pos.le
  have hs1 : s ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
  have hu_comb : u = (1 - s) * r1 + s * r2 := by dsimp only [s]; field_simp; ring
  have hd_eq : d = u * h := (div_mul_cancel₀ d hh.ne').symm
  -- Helper for any horizontal band [ha, hb]
  have hband : ∀ (ha hb : ℤ × ℤ), 0 < ha.1 → 0 < ha.2 → 0 < hb.1 → 0 < hb.2 →
      (ha.1 : ℝ) / (ha.2 : ℝ) ≤ h → h ≤ (hb.1 : ℝ) / (hb.2 : ℝ) →
      (ha.1 : ℝ) / (ha.2 : ℝ) < (hb.1 : ℝ) / (hb.2 : ℝ) →
      let A1 : (ℤ × ℤ) × (ℤ × ℤ) := ((u1.1 * ha.1, u1.2 * ha.2), ha)
      let A2 : (ℤ × ℤ) × (ℤ × ℤ) := ((u2.1 * ha.1, u2.2 * ha.2), ha)
      let B1 : (ℤ × ℤ) × (ℤ × ℤ) := ((u1.1 * hb.1, u1.2 * hb.2), hb)
      let B2 : (ℤ × ℤ) × (ℤ × ℤ) := ((u2.1 * hb.1, u2.2 * hb.2), hb)
      InIntTri (mkIntTri A1 A2 B2) d h ∨ InIntTri (mkIntTri A1 B2 B1) d h := by
    intro ha hb ha1 ha2 hb1 hb2 hha hhb hab
    dsimp only
    let ra : ℝ := (ha.1 : ℝ) / (ha.2 : ℝ)
    let rb : ℝ := (hb.1 : ℝ) / (hb.2 : ℝ)
    have hra_pos : 0 < ra := div_pos (by exact_mod_cast ha1) (by exact_mod_cast ha2)
    have hrb_pos : 0 < rb := div_pos (by exact_mod_cast hb1) (by exact_mod_cast hb2)
    have hrab : 0 < rb - ra := sub_pos.mpr hab
    let t := (h - ra) / (rb - ra)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hrab.le
    have ht1 : t ≤ 1 := (div_le_one hrab).mpr (by linarith)
    have hh_comb : h = (1 - t) * ra + t * rb := by dsimp only [t]; field_simp; ring
    have hq := quad_diag_cover (r1 := r1) (r2 := r2) (ha := ra) (hP1 := rb) (hP2 := rb)
      (d := d) (h := h)
      (w0 := (1 - t) * (1 - s)) (w1 := (1 - t) * s) (w2 := t * s) (w3 := t * (1 - s))
      hra_pos hab hab
      (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) hs0)
      (mul_nonneg ht0 hs0) (mul_nonneg ht0 (by linarith))
      (by ring)
      (by rw [hd_eq, hu_comb, hh_comb]; ring)
      (by rw [hh_comb]; ring)
    have hmul_div : ∀ (a b c e : ℤ), ((a * c : ℤ) : ℝ) / ((b * e : ℤ) : ℝ) =
        ((a : ℝ) / (b : ℝ)) * ((c : ℝ) / (e : ℝ)) := fun a b c e => by
      push_cast; rw [mul_div_mul_comm]
    rcases hq with ⟨l0, l1, l2, hl0, hl1, hl2, hls, hd', hh'⟩ |
                   ⟨l0, l1, l2, hl0, hl1, hl2, hls, hd', hh'⟩
    · left
      exact inIntTri_mkIntTri (mul_pos hud1 ha2) ha2 (mul_pos hud2 ha2) ha2
        (mul_pos hud2 hb2) hb2 hl0 hl1 hl2 hls
        (by simp only [hmul_div]; exact hd') hh'
    · right
      exact inIntTri_mkIntTri (mul_pos hud1 ha2) ha2 (mul_pos hud2 hb2) hb2
        (mul_pos hud1 hb2) hb2 hl0 hl1 hl2 hls
        (by simp only [hmul_div]; exact hd') hh'
  -- Dispatch by h-ring
  by_cases h0 : h ≤ 1 / 500
  · refine ⟨mkIntTri ((0, 1), (0, 1)) ((u1.1 * 1, u1.2 * 500), (1, 500))
      ((u2.1 * 1, u2.2 * 500), (1, 500)), ?_, ?_⟩
    · simp [sectorRootTris]
    · let t := 500 * h
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith
      have ht1 : t ≤ 1 := by dsimp only [t]; linarith
      refine inIntTri_mkIntTri (by norm_num) (by norm_num)
        (by positivity) (by norm_num) (by positivity) (by norm_num)
        (l0 := 1 - t) (l1 := (1 - s) * t) (l2 := s * t)
        (by linarith) (mul_nonneg (by linarith) ht0) (mul_nonneg hs0 ht0) (by ring) ?_ ?_
      · push_cast
        have h1 : (u1.1 : ℝ) / ((u1.2 : ℝ) * 500) = r1 / 500 := by dsimp only [r1]; ring
        have h2 : (u2.1 : ℝ) / ((u2.2 : ℝ) * 500) = r2 / 500 := by dsimp only [r2]; ring
        rw [mul_one, mul_one, h1, h2]
        rw [hd_eq, hu_comb]; dsimp only [t]; ring
      · push_cast; dsimp only [t]; ring
  by_cases h1 : h ≤ 1 / 150
  · rcases hband (1, 500) (1, 150) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by push_cast; linarith) (by push_cast; linarith) (by norm_num) with hL | hR
    · exact ⟨_, by simp [sectorRootTris], hL⟩
    · exact ⟨_, by simp [sectorRootTris], hR⟩
  by_cases h2 : h ≤ 1 / 50
  · rcases hband (1, 150) (1, 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by push_cast; linarith) (by push_cast; linarith) (by norm_num) with hL | hR
    · exact ⟨_, by simp [sectorRootTris], hL⟩
    · exact ⟨_, by simp [sectorRootTris], hR⟩
  by_cases h3 : h ≤ 1 / 20
  · rcases hband (1, 50) (1, 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by push_cast; linarith) (by push_cast; linarith) (by norm_num) with hL | hR
    · exact ⟨_, by simp [sectorRootTris], hL⟩
    · exact ⟨_, by simp [sectorRootTris], hR⟩
  by_cases h4 : h ≤ 1 / 8
  · rcases hband (1, 20) (1, 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by push_cast; linarith) (by push_cast; linarith) (by norm_num) with hL | hR
    · exact ⟨_, by simp [sectorRootTris], hL⟩
    · exact ⟨_, by simp [sectorRootTris], hR⟩
  · -- Outer boundary quad [A1, A2, P2, P1] where A = ring 1/8, P = outer boundary
    push Not at h4
    have hmul_div : ∀ (a b c e : ℤ), ((a * c : ℤ) : ℝ) / ((b * e : ℤ) : ℝ) =
        ((a : ℝ) / (b : ℝ)) * ((c : ℝ) / (e : ℝ)) := fun a b c e => by
      push_cast; rw [mul_div_mul_comm]
    rcases hsplit with ⟨h2_le, h1_le⟩ | ⟨h1_ge, h2_gt⟩
    · -- Left of 1/2: outer line is h - d = 1/6 ⇒ h_max(u) = 1 / (6 * (1 - u))
      have h1mr1 : 0 < 1 - r1 := by
        dsimp only [r1]
        have : 2 * (u1.1 : ℝ) ≤ (u1.2 : ℝ) := by exact_mod_cast h1_le
        rw [sub_pos, div_lt_one hud1r]; linarith
      have h1mr2 : 0 < 1 - r2 := by
        dsimp only [r2]
        have : 2 * (u2.1 : ℝ) ≤ (u2.2 : ℝ) := by exact_mod_cast h2_le
        rw [sub_pos, div_lt_one hud2r]; linarith
      have h1mu : 0 < 1 - u := by linarith
      let hP1 := 1 / (6 * (1 - r1))
      let hP2 := 1 / (6 * (1 - r2))
      let hmax := 1 / (6 * (1 - u))
      have hh_le_max : h ≤ hmax := by
        dsimp only [hmax]; rw [le_div_iff₀ (by positivity)]
        have : h * (1 - u) = h - d := by rw [hd_eq]; ring
        linarith
      have h8_lt_P1 : 1 / 8 < hP1 := by
        dsimp only [hP1]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
      have h8_lt_P2 : 1 / 8 < hP2 := by
        dsimp only [hP2]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
      have h8_lt_max : 1 / 8 < hmax := by
        dsimp only [hmax]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
      -- Ray u hits segment P1--P2 at (u * hmax, hmax) = (1 - β) P1 + β P2
      -- with β = s * (1 - r2) / (1 - u) ∈ [0, 1]!
      let β := s * (1 - r2) / (1 - u)
      have hβ0 : 0 ≤ β := div_nonneg (mul_nonneg hs0 h1mr2.le) h1mu.le
      have hβ1 : β ≤ 1 := by
        dsimp only [β]; rw [div_le_one h1mu]
        have : 1 - u = (1 - s) * (1 - r1) + s * (1 - r2) := by rw [hu_comb]; ring
        nlinarith
      have h1mb : 1 - β = (1 - s) * (1 - r1) / (1 - u) := by
        dsimp only [β]
        have h1m : 1 - u = (1 - s) * (1 - r1) + s * (1 - r2) := by rw [hu_comb]; ring
        apply mul_right_cancel₀ h1mu.ne'
        rw [sub_mul, one_mul, div_mul_cancel₀ _ h1mu.ne', div_mul_cancel₀ _ h1mu.ne']
        linarith
      have hP_h : (1 - β) * hP1 + β * hP2 = hmax := by
        rw [h1mb]
        dsimp only [β, hP1, hP2, hmax]
        field_simp [h1mr1.ne', h1mr2.ne', h1mu.ne']; ring
      have hP_d : (1 - β) * (r1 * hP1) + β * (r2 * hP2) = u * hmax := by
        rw [h1mb]
        dsimp only [β, hP1, hP2, hmax]
        have hne1 : 6 * (1 - r1) ≠ 0 := by linarith
        have hne2 : 6 * (1 - r2) ≠ 0 := by linarith
        have hneu : 6 * (1 - u) ≠ 0 := by linarith
        field_simp [h1mr1.ne', h1mr2.ne', h1mu.ne', hne1, hne2, hneu]
        linear_combination -hu_comb
      let t := (h - 1 / 8) / (hmax - 1 / 8)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hh_comb : h = (1 - t) * (1 / 8) + t * hmax := by
        have ht_mul : t * (hmax - 1 / 8) = h - 1 / 8 := div_mul_cancel₀ _ (by linarith)
        linear_combination -ht_mul
      have hq := quad_diag_cover (r1 := r1) (r2 := r2) (ha := 1 / 8) (hP1 := hP1) (hP2 := hP2)
        (d := d) (h := h)
        (w0 := (1 - t) * (1 - s)) (w1 := (1 - t) * s) (w2 := t * β) (w3 := t * (1 - β))
        (by norm_num) h8_lt_P1 h8_lt_P2
        (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) hs0)
        (mul_nonneg ht0 hβ0) (mul_nonneg ht0 (by linarith))
        (by ring)
        (by linear_combination hd_eq + u * hh_comb + (1 - t) * (1 / 8) * hu_comb - t * hP_d)
        (by linear_combination hh_comb - t * hP_h)
      have hP1_d : (u1.1 : ℝ) / ((6 * (u1.2 - u1.1) : ℤ) : ℝ) = r1 * hP1 := by
        dsimp only [r1, hP1]; push_cast
        have hne : (u1.2 : ℝ) - (u1.1 : ℝ) ≠ 0 := by
          have h2 : 2 * (u1.1 : ℝ) ≤ (u1.2 : ℝ) := by exact_mod_cast h1_le
          linarith
        field_simp [hud1r.ne', h1mr1.ne', hne]
      have hP1_h : (u1.2 : ℝ) / ((6 * (u1.2 - u1.1) : ℤ) : ℝ) = hP1 := by
        dsimp only [r1, hP1]; push_cast
        have hne : (u1.2 : ℝ) - (u1.1 : ℝ) ≠ 0 := by
          have h2 : 2 * (u1.1 : ℝ) ≤ (u1.2 : ℝ) := by exact_mod_cast h1_le
          linarith
        field_simp [hud1r.ne', h1mr1.ne', hne]
      have hP2_d : (u2.1 : ℝ) / ((6 * (u2.2 - u2.1) : ℤ) : ℝ) = r2 * hP2 := by
        dsimp only [r2, hP2]; push_cast
        have hne : (u2.2 : ℝ) - (u2.1 : ℝ) ≠ 0 := by
          have h2 : 2 * (u2.1 : ℝ) ≤ (u2.2 : ℝ) := by exact_mod_cast h2_le
          linarith
        field_simp [hud2r.ne', h1mr2.ne', hne]
      have hP2_h : (u2.2 : ℝ) / ((6 * (u2.2 - u2.1) : ℤ) : ℝ) = hP2 := by
        dsimp only [r2, hP2]; push_cast
        have hne : (u2.2 : ℝ) - (u2.1 : ℝ) ≠ 0 := by
          have h2 : 2 * (u2.1 : ℝ) ≤ (u2.2 : ℝ) := by exact_mod_cast h2_le
          linarith
        field_simp [hud2r.ne', h1mr2.ne', hne]
      have hd1p : 0 < 6 * (u1.2 - u1.1) := by omega
      have hd2p : 0 < 6 * (u2.2 - u2.1) := by omega
      rcases hq with ⟨l0, l1, l2, hl0, hl1, hl2, hls, hd', hh'⟩ |
                     ⟨l0, l1, l2, hl0, hl1, hl2, hls, hd', hh'⟩
      · refine ⟨mkIntTri ((u1.1 * 1, u1.2 * 8), (1, 8)) ((u2.1 * 1, u2.2 * 8), (1, 8))
            ((u2.1, 6 * (u2.2 - u2.1)), (u2.2, 6 * (u2.2 - u2.1))),
          by simp [sectorRootTris, h1_le, h2_le],
          inIntTri_mkIntTri (mul_pos hud1 (by norm_num)) (by norm_num)
            (mul_pos hud2 (by norm_num)) (by norm_num) hd2p hd2p hl0 hl1 hl2 hls
            (by simp only [hmul_div, hP2_d]; push_cast; exact hd')
            (by simp only [hP2_h]; push_cast; exact hh')⟩
      · refine ⟨mkIntTri ((u1.1 * 1, u1.2 * 8), (1, 8))
            ((u2.1, 6 * (u2.2 - u2.1)), (u2.2, 6 * (u2.2 - u2.1)))
            ((u1.1, 6 * (u1.2 - u1.1)), (u1.2, 6 * (u1.2 - u1.1))),
          by simp [sectorRootTris, h1_le, h2_le],
          inIntTri_mkIntTri (mul_pos hud1 (by norm_num)) (by norm_num)
            hd2p hd2p hd1p hd1p hl0 hl1 hl2 hls
            (by simp only [hmul_div, hP1_d, hP2_d]; push_cast; exact hd')
            (by simp only [hP1_h, hP2_h]; push_cast; exact hh')⟩
    · -- Right of 1/2: outer line is d = 1/6 ⇒ h_max(u) = 1 / (6 * u)
      have hu_pos : 0 < u := lt_of_lt_of_le hr1_pos hu_ge
      let hP1 := 1 / (6 * r1)
      let hP2 := 1 / (6 * r2)
      let hmax := 1 / (6 * u)
      have hh_le_max : h ≤ hmax := by
        dsimp only [hmax]; rw [le_div_iff₀ (by positivity)]
        have : h * u = d := by rw [hd_eq]; ring
        linarith
      have h8_lt_P1 : 1 / 8 < hP1 := by
        dsimp only [hP1]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
      have h8_lt_P2 : 1 / 8 < hP2 := by
        dsimp only [hP2]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
      have h8_lt_max : 1 / 8 < hmax := by
        dsimp only [hmax]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
      let β := s * r2 / u
      have hβ0 : 0 ≤ β := div_nonneg (mul_nonneg hs0 hr2_pos.le) hu_pos.le
      have hβ1 : β ≤ 1 := by
        dsimp only [β]; rw [div_le_one hu_pos]
        have : 0 ≤ (1 - s) * r1 := mul_nonneg (by linarith) hr1_pos.le
        linarith [hu_comb]
      have h1mb : 1 - β = (1 - s) * r1 / u := by
        dsimp only [β]
        apply mul_right_cancel₀ hu_pos.ne'
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hu_pos.ne', div_mul_cancel₀ _ hu_pos.ne']
        linarith [hu_comb]
      have hP_h : (1 - β) * hP1 + β * hP2 = hmax := by
        rw [h1mb]
        dsimp only [β, hP1, hP2, hmax]
        field_simp [hr1_pos.ne', hr2_pos.ne', hu_pos.ne']; ring
      have hP_d : (1 - β) * (r1 * hP1) + β * (r2 * hP2) = u * hmax := by
        dsimp only [β, hP1, hP2, hmax]
        field_simp [hr1_pos.ne', hr2_pos.ne', hu_pos.ne']
        ring
      let t := (h - 1 / 8) / (hmax - 1 / 8)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hh_comb : h = (1 - t) * (1 / 8) + t * hmax := by
        have ht_mul : t * (hmax - 1 / 8) = h - 1 / 8 := div_mul_cancel₀ _ (by linarith)
        linear_combination -ht_mul
      have hq := quad_diag_cover (r1 := r1) (r2 := r2) (ha := 1 / 8) (hP1 := hP1) (hP2 := hP2)
        (d := d) (h := h)
        (w0 := (1 - t) * (1 - s)) (w1 := (1 - t) * s) (w2 := t * β) (w3 := t * (1 - β))
        (by norm_num) h8_lt_P1 h8_lt_P2
        (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) hs0)
        (mul_nonneg ht0 hβ0) (mul_nonneg ht0 (by linarith))
        (by ring)
        (by linear_combination hd_eq + u * hh_comb + (1 - t) * (1 / 8) * hu_comb - t * hP_d)
        (by linear_combination hh_comb - t * hP_h)
      have hP2_not : ¬ (2 * u2.1 ≤ u2.2) := by omega
      have hP2_d : (1 : ℝ) / (6 : ℝ) = r2 * hP2 := by dsimp only [hP2]; field_simp [hr2_pos.ne']
      have hP2_h : (u2.2 : ℝ) / ((6 * u2.1 : ℤ) : ℝ) = hP2 := by
        dsimp only [r2, hP2]; push_cast
        have : (u2.1 : ℝ) ≠ 0 := by exact_mod_cast hun2.ne'
        field_simp [hud2r.ne', this]
      have hP1_d : (1 : ℝ) / (6 : ℝ) = r1 * hP1 := by dsimp only [hP1]; field_simp [hr1_pos.ne']
      have hP1_h : (u1.2 : ℝ) / ((6 * u1.1 : ℤ) : ℝ) = hP1 := by
        dsimp only [r1, hP1]; push_cast
        have : (u1.1 : ℝ) ≠ 0 := by exact_mod_cast hun1.ne'
        field_simp [hud1r.ne', this]
      by_cases h1_eq : 2 * u1.1 ≤ u1.2
      · -- Boundary sector [1/2, 7/12]: at u1 = 1/2, both formulas for rayEnd give (1/6, 1/3)!
        have h21_eq : 2 * u1.1 = u1.2 := by omega
        have hP1_d' : (u1.1 : ℝ) / ((6 * (u1.2 - u1.1) : ℤ) : ℝ) = r1 * hP1 := by
          rw [← hP1_d]; push_cast
          have h2r : 2 * (u1.1 : ℝ) = (u1.2 : ℝ) := by exact_mod_cast h21_eq
          have hne : (u1.1 : ℝ) ≠ 0 := by exact_mod_cast hun1.ne'
          have hsub : (u1.2 : ℝ) - (u1.1 : ℝ) = (u1.1 : ℝ) := by linarith
          rw [hsub]; field_simp [hne]
        have hP1_h' : (u1.2 : ℝ) / ((6 * (u1.2 - u1.1) : ℤ) : ℝ) = hP1 := by
          rw [← hP1_h]; push_cast
          have h2r : 2 * (u1.1 : ℝ) = (u1.2 : ℝ) := by exact_mod_cast h21_eq
          have hsub : (u1.2 : ℝ) - (u1.1 : ℝ) = (u1.1 : ℝ) := by linarith
          rw [hsub]
        have hd1p : 0 < 6 * (u1.2 - u1.1) := by omega
        have h6u2 : 0 < 6 * u2.1 := by omega
        rcases hq with ⟨l0, l1, l2, hl0, hl1, hl2, hls, hd', hh'⟩ |
                       ⟨l0, l1, l2, hl0, hl1, hl2, hls, hd', hh'⟩
        · refine ⟨mkIntTri ((u1.1 * 1, u1.2 * 8), (1, 8)) ((u2.1 * 1, u2.2 * 8), (1, 8))
              ((1, 6), (u2.2, 6 * u2.1)),
            by simp [sectorRootTris, h1_eq, hP2_not],
            inIntTri_mkIntTri (mul_pos hud1 (by norm_num)) (by norm_num)
              (mul_pos hud2 (by norm_num)) (by norm_num) (by norm_num) h6u2 hl0 hl1 hl2 hls
              (by rw [← hP2_d] at hd'; simp only [hmul_div]; push_cast; exact hd')
              (by simp only [hP2_h]; push_cast; exact hh')⟩
        · refine ⟨mkIntTri ((u1.1 * 1, u1.2 * 8), (1, 8)) ((1, 6), (u2.2, 6 * u2.1))
              ((u1.1, 6 * (u1.2 - u1.1)), (u1.2, 6 * (u1.2 - u1.1))),
            by simp [sectorRootTris, h1_eq, hP2_not],
            inIntTri_mkIntTri (mul_pos hud1 (by norm_num)) (by norm_num)
              (by norm_num) h6u2 hd1p hd1p hl0 hl1 hl2 hls
              (by rw [← hP2_d] at hd'; simp only [hmul_div, hP1_d']; push_cast; exact hd')
              (by simp only [hP1_h', hP2_h]; push_cast; exact hh')⟩
      · have h6u1 : 0 < 6 * u1.1 := by omega
        have h6u2 : 0 < 6 * u2.1 := by omega
        rcases hq with ⟨l0, l1, l2, hl0, hl1, hl2, hls, hd', hh'⟩ |
                       ⟨l0, l1, l2, hl0, hl1, hl2, hls, hd', hh'⟩
        · refine ⟨mkIntTri ((u1.1 * 1, u1.2 * 8), (1, 8)) ((u2.1 * 1, u2.2 * 8), (1, 8))
              ((1, 6), (u2.2, 6 * u2.1)),
            by simp [sectorRootTris, h1_eq, hP2_not],
            inIntTri_mkIntTri (mul_pos hud1 (by norm_num)) (by norm_num)
              (mul_pos hud2 (by norm_num)) (by norm_num) (by norm_num) h6u2 hl0 hl1 hl2 hls
              (by rw [← hP2_d] at hd'; simp only [hmul_div]; push_cast; exact hd')
              (by simp only [hP2_h]; push_cast; exact hh')⟩
        · refine ⟨mkIntTri ((u1.1 * 1, u1.2 * 8), (1, 8)) ((1, 6), (u2.2, 6 * u2.1))
              ((1, 6), (u1.2, 6 * u1.1)),
            by simp [sectorRootTris, h1_eq, hP2_not],
            inIntTri_mkIntTri (mul_pos hud1 (by norm_num)) (by norm_num)
              (by norm_num) h6u2 (by norm_num) h6u1 hl0 hl1 hl2 hls
              (by rw [← hP1_d, ← hP2_d] at hd'; simp only [hmul_div]; push_cast; exact hd')
              (by simp only [hP1_h, hP2_h]; push_cast; exact hh')⟩

/-- Soundness of `checkSector`: if `checkSector u1 u2 trees = true` and `(d, h)` lies in some
`T ∈ sectorRootTris u1 u2`, then there exist `ν` (`‖ν‖_∞ ≤ 1`) and two distinct shifted unit-gap
instances with `‖θ‖_∞ ≤ 1` and two-stage KL `≤ 543/5000`. -/
lemma checkSector_sound {u1 u2 : ℤ × ℤ} {trees : List ConvTree}
    (hsec : checkSector u1 u2 trees = true) {T : IntTri}
    (hT : T ∈ sectorRootTris u1 u2)
    {d h : ℝ} (hIn : InIntTri T d h) (hh : 0 ≤ h) :
    CausalCover (face2Pt d h) h := by
  simp only [checkSector, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsec
  obtain ⟨hlen, hall⟩ := hsec
  obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hT
  have hi_trees : i < trees.length := hlen.symm ▸ hi_lt
  have hmem_zip : (trees[i]'hi_trees, (sectorRootTris u1 u2)[i]'hi_lt) ∈
      List.zip trees (sectorRootTris u1 u2) := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hlen, hi_lt], by simp⟩
  exact checkConvTree_sound _ _ (hall _ hmem_zip) hIn hh

/-- **Middle Wedge Theorem (`u ∈ [1/3, 6/5]`):**
Every point `(d, h)` in the Face 2 middle wedge admits a causal cover (`ν` and 3 shifts chosen
from the 185-code menu BEFORE observing `b ∈ h Δ_3`) with rate `≤ 543/5000`. -/
theorem middle_wedge_converse {d h : ℝ}
    (hh : 0 < h) (hd_lo : h / 3 ≤ d) (hd_hi : d ≤ 6 / 5 * h)
    (hd16 : d ≤ 1 / 6) (hh16 : h ≤ 1 / 6 + d) :
    CausalCover (face2Pt d h) h := by
  by_cases h0 : d ≤ 5 / 12 * h
  · obtain ⟨T, hT, hIn⟩ := sector_tiling_cover (u1 := (1, 3)) (u2 := (5, 12))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) hh (by push_cast; linarith) (by push_cast; linarith) hd16 hh16
    exact checkSector_sound cert_sector0 hT hIn hh.le
  by_cases h1 : d ≤ 1 / 2 * h
  · obtain ⟨T, hT, hIn⟩ := sector_tiling_cover (u1 := (5, 12)) (u2 := (1, 2))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) hh (by push_cast; linarith) (by push_cast; linarith) hd16 hh16
    exact checkSector_sound cert_sector1 hT hIn hh.le
  by_cases h2 : d ≤ 7 / 12 * h
  · obtain ⟨T, hT, hIn⟩ := sector_tiling_cover (u1 := (1, 2)) (u2 := (7, 12))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr ⟨by norm_num, by norm_num⟩) (by norm_num) hh (by push_cast; linarith) (by push_cast; linarith) hd16 hh16
    exact checkSector_sound cert_sector2 hT hIn hh.le
  by_cases h3 : d ≤ 2 / 3 * h
  · obtain ⟨T, hT, hIn⟩ := sector_tiling_cover (u1 := (7, 12)) (u2 := (2, 3))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr ⟨by norm_num, by norm_num⟩) (by norm_num) hh (by push_cast; linarith) (by push_cast; linarith) hd16 hh16
    exact checkSector_sound cert_sector3 hT hIn hh.le
  by_cases h4 : d ≤ 3 / 4 * h
  · obtain ⟨T, hT, hIn⟩ := sector_tiling_cover (u1 := (2, 3)) (u2 := (3, 4))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr ⟨by norm_num, by norm_num⟩) (by norm_num) hh (by push_cast; linarith) (by push_cast; linarith) hd16 hh16
    exact checkSector_sound cert_sector4 hT hIn hh.le
  by_cases h5 : d ≤ 5 / 6 * h
  · obtain ⟨T, hT, hIn⟩ := sector_tiling_cover (u1 := (3, 4)) (u2 := (5, 6))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr ⟨by norm_num, by norm_num⟩) (by norm_num) hh (by push_cast; linarith) (by push_cast; linarith) hd16 hh16
    exact checkSector_sound cert_sector5 hT hIn hh.le
  by_cases h6 : d ≤ 11 / 12 * h
  · obtain ⟨T, hT, hIn⟩ := sector_tiling_cover (u1 := (5, 6)) (u2 := (11, 12))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr ⟨by norm_num, by norm_num⟩) (by norm_num) hh (by push_cast; linarith) (by push_cast; linarith) hd16 hh16
    exact checkSector_sound cert_sector6 hT hIn hh.le
  by_cases h7 : d ≤ h
  · obtain ⟨T, hT, hIn⟩ := sector_tiling_cover (u1 := (11, 12)) (u2 := (1, 1))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr ⟨by norm_num, by norm_num⟩) (by norm_num) hh (by push_cast; linarith) (by push_cast; linarith) hd16 hh16
    exact checkSector_sound cert_sector7 hT hIn hh.le
  by_cases h8 : d ≤ 11 / 10 * h
  · obtain ⟨T, hT, hIn⟩ := sector_tiling_cover (u1 := (1, 1)) (u2 := (11, 10))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr ⟨by norm_num, by norm_num⟩) (by norm_num) hh (by push_cast; linarith) (by push_cast; linarith) hd16 hh16
    exact checkSector_sound cert_sector8 hT hIn hh.le
  · obtain ⟨T, hT, hIn⟩ := sector_tiling_cover (u1 := (11, 10)) (u2 := (6, 5))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr ⟨by norm_num, by norm_num⟩) (by norm_num) hh (by push_cast; linarith) (by push_cast; linarith) hd16 hh16
    exact checkSector_sound cert_sector9 hT hIn hh.le

/-- Helper lifting the unshifted analytic face bounds (`≤ 125/1152 ≤ 543/5000`) to `CausalCover`. -/
lemma causalCover_of_base {a ν : Fin 3 → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (i j : Fin 3) (hne : i ≠ j)
    (hp : ∀ b : Fin 3 → ℝ, (∀ m, 0 ≤ b m) → b 0 + b 1 + b 2 = h →
      (∀ m, |ν m| ≤ 1) ∧ twoStageKL (th0 i) a b ν ≤ 125 / 1152 ∧
      twoStageKL (th0 j) a b ν ≤ 125 / 1152) : CausalCover a h := by
  have hν := (hp ![h, 0, 0] (by intro m; fin_cases m <;> simp [hh]) (by simp)).1
  have hz : ∀ k : Fin 3, shiftedTh0 k 0 = th0 k := fun k => by ext m; simp [shiftedTh0]
  refine ⟨ν, fun _ => 0, hν, fun k => ⟨0, by fin_cases k <;> decide, by norm_num⟩,
    fun k m => by rw [hz]; exact th0_bound k m, ?_⟩
  intro b hb hs
  obtain ⟨_, h1, h2⟩ := hp b hb hs
  exact ⟨i, j, hne, by rw [hz]; linarith only [h1], by rw [hz]; linarith only [h2]⟩

/-- **Theorem 7 (Causal Boundary Converse on all of `∂D*`):**
For EVERY ordered boundary exit point `a ∈ ∂D*` (`a 2 ≤ a 1`), there exist a bounded reference `ν`
(`‖ν‖_∞ ≤ 1`) and 3 shifts drawn from the fixed 185-code menu, chosen BEFORE observing the Phase-2
allocation `b ∈ remH a · Δ_3`, such that for EVERY `b ∈ remH a · Δ_3`, two distinct optimal-arm
instances achieve two-stage KL at most `543 / 5000`. -/
theorem theorem7_causal_boundary {a : Fin 3 → ℝ}
    (ha : InDStar a) (h12 : a 2 ≤ a 1)
    (hbdry : remH a = 0 ∨ 5 * a 1 + 3 * a 2 = 10 / 3 ∨
      (a 0 - 1 / 6 ≥ remH a / 4 ∧ a 1 - a 2 ≥ 2 * (a 0 - 1 / 6))) :
    CausalCover a (remH a) := by
  rcases boundary_exhaustiveness ha h12 hbdry with
    hterm | ⟨e, h, he, hh, ha0, ha12, hrem⟩ | ⟨s, h, hh, hs0, hs1, ha0, ha12, hrem⟩ |
    ⟨u, h, hh, hu0, hu1, ha_eq⟩ | ⟨u, h, hh, hu0, hu1, ha_eq⟩ |
    ⟨d, h, hh, hd_lo, hd_hi, hd16, hh16, ha_eq⟩
  · rw [hterm]
    refine causalCover_of_base (ν := ![0, 0, 0]) le_rfl 1 2 (by decide) ?_
    intro b hb hs
    exact ⟨by intro m; fin_cases m <;> norm_num, analytic_terminal ha hterm hb hs⟩
  · rw [hrem]
    exact causalCover_of_base hh 1 2 (by decide) (fun _ => analytic_face3B he hh ha0 ha12 hrem)
  · rw [hrem]
    exact causalCover_of_base hh.le 1 2 (by decide) (fun _ => analytic_face3A hh hs0 hs1 ha0 ha12 hrem)
  · have hrem : remH a = h := by rw [ha_eq]; simp [remH, face2Pt]; ring
    rw [hrem, ha_eq]
    exact causalCover_of_base hh.le 0 2 (by decide) (fun _ => analytic_face2_low hh hu0 hu1)
  · have hrem : remH a = h := by rw [ha_eq]; simp [remH, face2Pt]; ring
    rw [hrem, ha_eq]
    exact causalCover_of_base hh.le 1 2 (by decide) (fun _ => analytic_face2_high hh hu0 hu1)
  · have hrem : remH a = h := by rw [ha_eq]; simp [remH, face2Pt]; ring
    rw [hrem, ha_eq]
    exact middle_wedge_converse hh hd_lo hd_hi hd16 hh16

/-- Pointwise corollary of `theorem7_causal_boundary` for a given continuation `b`. -/
theorem theorem7_sharp_converse_boundary {a b : Fin 3 → ℝ}
    (ha : InDStar a) (h12 : a 2 ≤ a 1)
    (hbdry : remH a = 0 ∨ 5 * a 1 + 3 * a 2 = 10 / 3 ∨
      (a 0 - 1 / 6 ≥ remH a / 4 ∧ a 1 - a 2 ≥ 2 * (a 0 - 1 / 6)))
    (hb0 : ∀ m, 0 ≤ b m) (hbsum : b 0 + b 1 + b 2 = remH a) :
    ∃ ν : Fin 3 → ℝ, (∀ j, |ν j| ≤ 1) ∧
      ∃ k₁ k₂ : Fin 3, k₁ ≠ k₂ ∧ ∃ sh₁ sh₂ : ℝ,
        (∀ j, |shiftedTh0 k₁ sh₁ j| ≤ 1) ∧ (∀ j, |shiftedTh0 k₂ sh₂ j| ≤ 1) ∧
        twoStageKL (shiftedTh0 k₁ sh₁) a b ν ≤ 543 / 5000 ∧
        twoStageKL (shiftedTh0 k₂ sh₂) a b ν ≤ 543 / 5000 := by
  obtain ⟨ν, sh, hν, _, hθ, hc⟩ := theorem7_causal_boundary ha h12 hbdry
  obtain ⟨i, j, hij, hi, hj⟩ := hc b hb0 hbsum
  exact ⟨ν, hν, i, j, hij, sh i, sh j, hθ i, hθ j, hi, hj⟩

/-- Exact strict ordering: `543/5000 < (13√13 - 46)/8 < 7/64 < 1/9`. -/
theorem rate_lt_BSharp : (543 / 5000 : ℝ) < Theorem2.BSharp := by
  unfold Theorem2.BSharp
  have hsq : Real.sqrt 13 ^ 2 = 13 := Theorem2.sqrt13_sq
  have hpos : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg 13
  nlinarith

end Theorem7

end GaussianBAI
