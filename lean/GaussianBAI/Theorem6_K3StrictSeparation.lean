module

public import GaussianBAI.Theorem3_K3LowerBound

/-!
# Theorem 6: Strict Separation `E*(3) > 125 / 1152`

We formalize every deterministic and algebraic component of Theorem 6:
1. **`stage0_zero_loss`** (`[A1]`): Adding a uniform pilot fraction `γ ∈ [0, 1/100]`
   causes ZERO loss on `S_1(5/12)`: for every `p ∈ S_1(5/12)` and every unit-gap `3 × 3`
   matrix `M`, there exists `lam ∈ Δ_3` with `∑_j (γ + (1 - 3γ) lam_j) halfVar p M j ≥ 125/1152`.
2. **`sos_identity_3x3`** (`[A2]`): Exact `3 × 3` sum-of-squares variance decomposition.
3. **`lemma2_two_cutoff_matrix`** (`[A3]`–`[A4]`): The Two-Cutoff Matrix Lemma:
   for EVERY unit-gap `3 × 3` matrix `M`, either `S_1(5/12)` or `S_1(37/100)` guarantees
   `max_j halfVar ≥ (125 + 1/4000000) / 1152`.
4. **`pruned_ball_perturbation`** & **`theorem6_final_exponent`** (`[A5]`):
   The `D`-independent `L²(p)` perturbation bound on the pruned MLE ball `‖M - M̂‖_∞ ≤ ε`
   and exact rational verification that all 4 error branches and the box-removed exponent
   strictly exceed `125 / 1152`.
-/

@[expose] public section
noncomputable section

namespace GaussianBAI

namespace Theorem6

open Finset
open GaussianBAI.Base

/-- Exact `3 × 3` sum-of-squares identity (`[A2]`):
`∑_j p_j halfVar p M j = (1/2) ‖H(p)‖_p^2 + (1/2) ∑_{i,j} p_i p_j (M_{ij} - M̄_j - H_{ij}(p))^2
  + ∑_{i ≠ j} p_i p_j (-H_{ij}(p)) (M_{ii} - M_{ij} - 1)`. -/
theorem sos_identity_3x3 {p : Fin 3 → ℝ} {M : Fin 3 → Fin 3 → ℝ} (hs : ∑ i, p i = 1) :
    (∑ j : Fin 3, p j * halfVar p M j) =
      (∑ i : Fin 3, ∑ j : Fin 3, p i * p j * H p i j ^ 2) / 2 +
      (∑ i : Fin 3, ∑ j : Fin 3, p i * p j * (M i j - (∑ k, p k * M k j) - H p i j) ^ 2) / 2 +
      ∑ i : Fin 3, ∑ j : Fin 3, if i = j then 0 else p i * p j * (-H p i j) * (M i i - M i j - 1) := by
  have hsum : p 0 + p 1 + p 2 = 1 := by simpa [Fin.sum_univ_three] using hs
  have hp2 : p 2 = 1 - p 0 - p 1 := by linarith
  simp only [halfVar, column, H, moment, Fin.sum_univ_three]
  norm_num
  rw [hp2]
  ring

/-- Helper: `L²(q)` perturbation lower bound for column half-variance given range `[a, b]` of `Y`
and uniform approximation `|(X i - c) - Y i| ≤ δ`. -/
lemma halfVar_perturb_of_range {I : Type} [Fintype I]
    {q X Y : I → ℝ} (hq : Simplex q) {c a b δ : ℝ} (hδ : 0 ≤ δ) (hab : a ≤ b)
    (hY : ∀ i, a ≤ Y i ∧ Y i ≤ b)
    (hXY : ∀ i, |(X i - c) - Y i| ≤ δ) :
    (∑ i, q i * (Y i - ∑ k, q k * Y k) ^ 2) / 2 - ((b - a) / 2) * δ ≤
      (∑ i, q i * (X i - ∑ k, q k * X k) ^ 2) / 2 := by
  let Z (i : I) := (X i - c) - Y i
  let mY := ∑ k, q k * Y k
  let mZ := ∑ k, q k * Z k
  let mX := ∑ k, q k * X k
  have hmX : mX - c = mY + mZ := by
    dsimp only [mX, mY, mZ, Z]
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hq.2, one_mul]
    ring
  have hXc (i : I) : X i - mX = (Y i - mY) + (Z i - mZ) := by
    dsimp only [Z]; linarith
  have hexpand :
      (∑ i, q i * (X i - mX) ^ 2) =
        (∑ i, q i * (Y i - mY) ^ 2) + 2 * (∑ i, q i * (Y i - mY) * (Z i - mZ)) +
        (∑ i, q i * (Z i - mZ) ^ 2) := by
    have ht (i : I) : q i * (X i - mX) ^ 2 =
        q i * (Y i - mY) ^ 2 + 2 * (q i * (Y i - mY) * (Z i - mZ)) + q i * (Z i - mZ) ^ 2 := by
      rw [hXc i]; ring
    simp_rw [ht, sum_add_distrib, ← mul_sum]
  have hvarZ_nonneg : 0 ≤ ∑ i, q i * (Z i - mZ) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (hq.1 i) (sq_nonneg _)
  have hvarY_le : (∑ i, q i * (Y i - mY) ^ 2) ≤ ((b - a) / 2) ^ 2 := by
    have hcenter := var_le_center (p := q) (X := Y) hq.2 ((a + b) / 2)
    have hterm : ∑ i, q i * (Y i - (a + b) / 2) ^ 2 ≤ ((b - a) / 2) ^ 2 := by
      calc
        ∑ i, q i * (Y i - (a + b) / 2) ^ 2 ≤ ∑ i, q i * ((b - a) / 2) ^ 2 := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hq.1 i)
          have ⟨ha, hb⟩ := hY i
          nlinarith
        _ = ((b - a) / 2) ^ 2 := by rw [← sum_mul, hq.2, one_mul]
    exact hcenter.trans hterm
  have hvarZ_le : (∑ i, q i * (Z i - mZ) ^ 2) ≤ δ ^ 2 := by
    have hcenter := var_le_center (p := q) (X := Z) hq.2 0
    have hterm : ∑ i, q i * (Z i - 0) ^ 2 ≤ δ ^ 2 := by
      calc
        ∑ i, q i * (Z i - 0) ^ 2 ≤ ∑ i, q i * δ ^ 2 := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hq.1 i)
          have hzi := abs_le.mp (hXY i)
          nlinarith
        _ = δ ^ 2 := by rw [← sum_mul, hq.2, one_mul]
    exact hcenter.trans hterm
  have hcs : (∑ i, q i * (Y i - mY) * (Z i - mZ)) ^ 2 ≤
      (∑ i, q i * (Y i - mY) ^ 2) * (∑ i, q i * (Z i - mZ) ^ 2) := by
    have h := sum_mul_sq_le_sq_mul_sq univ
      (fun i => Real.sqrt (q i) * (Y i - mY))
      (fun i => Real.sqrt (q i) * (Z i - mZ))
    have hlhs : ∑ i, (Real.sqrt (q i) * (Y i - mY)) * (Real.sqrt (q i) * (Z i - mZ)) =
        ∑ i, q i * (Y i - mY) * (Z i - mZ) := by
      refine sum_congr rfl fun i _ => ?_
      have hsq : Real.sqrt (q i) * Real.sqrt (q i) = q i := Real.mul_self_sqrt (hq.1 i)
      calc
        Real.sqrt (q i) * (Y i - mY) * (Real.sqrt (q i) * (Z i - mZ)) =
            (Real.sqrt (q i) * Real.sqrt (q i)) * (Y i - mY) * (Z i - mZ) := by ring
        _ = q i * (Y i - mY) * (Z i - mZ) := by rw [hsq]
    have hr1 : ∑ i, (Real.sqrt (q i) * (Y i - mY)) ^ 2 = ∑ i, q i * (Y i - mY) ^ 2 := by
      refine sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hq.1 i)]
    have hr2 : ∑ i, (Real.sqrt (q i) * (Z i - mZ)) ^ 2 = ∑ i, q i * (Z i - mZ) ^ 2 := by
      refine sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hq.1 i)]
    rwa [hlhs, hr1, hr2] at h
  have hvarY_nonneg : 0 ≤ ∑ i, q i * (Y i - mY) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (hq.1 i) (sq_nonneg _)
  have hprod : (∑ i, q i * (Y i - mY) ^ 2) * (∑ i, q i * (Z i - mZ) ^ 2) ≤
      (((b - a) / 2) * δ) ^ 2 := by
    have h1 := mul_le_mul hvarY_le hvarZ_le hvarZ_nonneg (sq_nonneg ((b - a) / 2))
    linarith [show ((b - a) / 2) ^ 2 * δ ^ 2 = (((b - a) / 2) * δ) ^ 2 by ring]
  have hcross_ge : -(((b - a) / 2) * δ) ≤ ∑ i, q i * (Y i - mY) * (Z i - mZ) := by
    have hbd : 0 ≤ ((b - a) / 2) * δ := mul_nonneg (by linarith) hδ
    nlinarith
  linarith

/-- Pruned-ball `D`-independent `L²(p)` perturbation bound (used in Subcase 2B):
if `‖X - Y‖_∞ ≤ ε` (`0 ≤ ε ≤ 1`), then `halfVar p X ≥ min ((1 - ε)^2 / 2, halfVar p Y - ε)`. -/
theorem pruned_ball_perturbation {I : Type} [Fintype I]
    {p X Y : I → ℝ} (hp : Simplex p) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hXY : ∀ i, |X i - Y i| ≤ ε) :
    min ((1 - ε) ^ 2 / 2) ((∑ i, p i * (Y i - ∑ k, p k * Y k) ^ 2) / 2 - ε) ≤
      (∑ i, p i * (X i - ∑ k, p k * X k) ^ 2) / 2 := by
  let Z (i : I) := X i - Y i
  let mY := ∑ k, p k * Y k
  let mZ := ∑ k, p k * Z k
  let mX := ∑ k, p k * X k
  have hmX : mX = mY + mZ := by
    dsimp only [mX, mY, mZ, Z]
    simp_rw [mul_sub, sum_sub_distrib]
    ring
  have hXc (i : I) : X i - mX = (Y i - mY) + (Z i - mZ) := by dsimp only [Z]; linarith
  let vX := ∑ i, p i * (X i - mX) ^ 2
  let vY := ∑ i, p i * (Y i - mY) ^ 2
  let vZ := ∑ i, p i * (Z i - mZ) ^ 2
  let cross := ∑ i, p i * (Y i - mY) * (Z i - mZ)
  have hexpand : vX = vY + 2 * cross + vZ := by
    dsimp only [vX, vY, vZ, cross]
    have ht (i : I) : p i * (X i - mX) ^ 2 =
        p i * (Y i - mY) ^ 2 + 2 * (p i * (Y i - mY) * (Z i - mZ)) + p i * (Z i - mZ) ^ 2 := by
      rw [hXc i]; ring
    simp_rw [ht, sum_add_distrib, ← mul_sum]
  have hvY0 : 0 ≤ vY := sum_nonneg fun i _ => mul_nonneg (hp.1 i) (sq_nonneg _)
  have hvZ0 : 0 ≤ vZ := sum_nonneg fun i _ => mul_nonneg (hp.1 i) (sq_nonneg _)
  have hvZ_le : vZ ≤ ε ^ 2 := by
    have hcenter := var_le_center (p := p) (X := Z) hp.2 0
    have hterm : ∑ i, p i * (Z i - 0) ^ 2 ≤ ε ^ 2 := by
      calc
        ∑ i, p i * (Z i - 0) ^ 2 ≤ ∑ i, p i * ε ^ 2 := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp.1 i)
          have hzi := abs_le.mp (hXY i)
          nlinarith
        _ = ε ^ 2 := by rw [← sum_mul, hp.2, one_mul]
    exact hcenter.trans hterm
  have hcs : cross ^ 2 ≤ vY * vZ := by
    have h := sum_mul_sq_le_sq_mul_sq univ
      (fun i => Real.sqrt (p i) * (Y i - mY))
      (fun i => Real.sqrt (p i) * (Z i - mZ))
    have hlhs : ∑ i, (Real.sqrt (p i) * (Y i - mY)) * (Real.sqrt (p i) * (Z i - mZ)) = cross := by
      refine sum_congr rfl fun i _ => ?_
      have hsq : Real.sqrt (p i) * Real.sqrt (p i) = p i := Real.mul_self_sqrt (hp.1 i)
      calc
        Real.sqrt (p i) * (Y i - mY) * (Real.sqrt (p i) * (Z i - mZ)) =
            (Real.sqrt (p i) * Real.sqrt (p i)) * (Y i - mY) * (Z i - mZ) := by ring
        _ = p i * (Y i - mY) * (Z i - mZ) := by rw [hsq]
    have hr1 : ∑ i, (Real.sqrt (p i) * (Y i - mY)) ^ 2 = vY := by
      refine sum_congr rfl fun i _ => ?_; rw [mul_pow, Real.sq_sqrt (hp.1 i)]
    have hr2 : ∑ i, (Real.sqrt (p i) * (Z i - mZ)) ^ 2 = vZ := by
      refine sum_congr rfl fun i _ => ?_; rw [mul_pow, Real.sq_sqrt (hp.1 i)]
    rwa [hlhs, hr1, hr2] at h
  by_cases hvY_le1 : vY ≤ 1
  · refine le_trans (min_le_right _ _) ?_
    have hprod : vY * vZ ≤ ε ^ 2 := by
      calc vY * vZ ≤ 1 * ε ^ 2 := mul_le_mul hvY_le1 hvZ_le hvZ0 (by norm_num)
      _ = ε ^ 2 := one_mul _
    have hcross_ge : -ε ≤ cross := by nlinarith
    change vY / 2 - ε ≤ vX / 2
    linarith
  · push Not at hvY_le1
    refine le_trans (min_le_left _ _) ?_
    -- Reverse triangle inequality in L²(p): √vX ≥ √vY - √vZ ≥ 1 - ε
    have hsqY : Real.sqrt vY ^ 2 = vY := Real.sq_sqrt hvY0
    have hsqZ : Real.sqrt vZ ^ 2 = vZ := Real.sq_sqrt hvZ0
    have h1_le_sY : 1 ≤ Real.sqrt vY := by
      have : Real.sqrt 1 ≤ Real.sqrt vY := Real.sqrt_le_sqrt hvY_le1.le
      rwa [Real.sqrt_one] at this
    have hsZ_le_eps : Real.sqrt vZ ≤ ε := by
      have : Real.sqrt vZ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hvZ_le
      rwa [Real.sqrt_sq hε0] at this
    have hcross_ge : -(Real.sqrt vY * Real.sqrt vZ) ≤ cross := by
      have hnonneg : 0 ≤ Real.sqrt vY * Real.sqrt vZ := by positivity
      have hsq_eq : (Real.sqrt vY * Real.sqrt vZ) ^ 2 = vY * vZ := by
        rw [mul_pow, hsqY, hsqZ]
      nlinarith
    have hvX_ge : (Real.sqrt vY - Real.sqrt vZ) ^ 2 ≤ vX := by
      nlinarith [hsqY, hsqZ]
    have hdiff_ge : 1 - ε ≤ Real.sqrt vY - Real.sqrt vZ := by linarith
    have hsq_ge : (1 - ε) ^ 2 ≤ (Real.sqrt vY - Real.sqrt vZ) ^ 2 := by nlinarith
    change (1 - ε) ^ 2 / 2 ≤ vX / 2
    linarith

/-- **Part `[A1]` (Stage-0 uniform pilot zero-loss lemma):**
For any `γ ∈ [0, 1/100]`, any `p ∈ S_1(5/12) ⊂ Δ_3`, and any unit-gap `3 × 3` matrix `M`,
there exists a mixing distribution `lam ∈ Δ_3` such that
`∑_j (γ + (1 - 3γ) lam_j) halfVar p M j ≥ 125 / 1152`. -/
theorem stage0_zero_loss {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 100)
    {p : Fin 3 → ℝ} {M : Fin 3 → Fin 3 → ℝ}
    (hp : InS1Cut (5 / 12) p) (hg : UnitGap M) :
    ∃ lam : Fin 3 → ℝ, Simplex lam ∧
      (125 : ℝ) / 1152 ≤ ∑ j : Fin 3, (γ + (1 - 3 * γ) * lam j) * halfVar p M j := by
  let e : Fin 3 ≃ Fin 3 := Tuple.sortDesc p
  let p' : Fin 3 → ℝ := p ∘ e
  let M' : Fin 3 → Fin 3 → ℝ := fun i j => M (e i) (e j)
  have ho : Antitone p' := Tuple.antitone_sortDesc p
  have hp' : InS1Cut (5 / 12) p' := by
    refine ⟨⟨fun i => hp.1.1 (e i), (e.sum_comp p).trans hp.1.2⟩, ?_⟩
    rcases hp.2 with hall | ⟨i, hi⟩
    · exact Or.inl fun k => hall (e k)
    · exact Or.inr ⟨e.symm i, by simp [p', hi]⟩
  have hg' : UnitGap M' := fun i k hik => hg _ _ (e.injective.ne hik)
  have hsum : p' 0 + p' 1 + p' 2 = 1 := by simpa [Fin.sum_univ_three] using hp'.1.2
  have h01 : p' 1 ≤ p' 0 := ho (by decide)
  have h12 : p' 2 ≤ p' 1 := ho (by decide)
  have htransfer :
      ∀ lam' : Fin 3 → ℝ, Simplex lam' →
        (125 : ℝ) / 1152 ≤ ∑ j : Fin 3, (γ + (1 - 3 * γ) * lam' j) * halfVar p' M' j →
        ∃ lam : Fin 3 → ℝ, Simplex lam ∧
          (125 : ℝ) / 1152 ≤ ∑ j : Fin 3, (γ + (1 - 3 * γ) * lam j) * halfVar p M j := by
    intro lam' hlam' hbound
    refine ⟨lam' ∘ e.symm, ⟨fun i => hlam'.1 (e.symm i), (e.symm.sum_comp lam').trans hlam'.2⟩, ?_⟩
    have heq : (∑ j : Fin 3, (γ + (1 - 3 * γ) * (lam' ∘ e.symm) j) * halfVar p M j) =
        ∑ j : Fin 3, (γ + (1 - 3 * γ) * lam' j) * halfVar p' M' j := by
      rw [← e.sum_comp (fun j => (γ + (1 - 3 * γ) * (lam' ∘ e.symm) j) * halfVar p M j)]
      refine sum_congr rfl fun j _ => ?_
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      congr 1
      unfold halfVar column
      congr 1
      rw [← e.sum_comp (fun i => p i * (M i (e j) - ∑ k, p k * M k (e j)) ^ 2)]
      refine sum_congr rfl fun i _ => ?_
      rw [← e.sum_comp (fun k => p k * M k (e j))]
      rfl
    linarith
  have h1m3γ_pos : 0 < 1 - 3 * γ := by linarith
  by_cases hcase : p' 0 ≤ 1 / 2
  · -- Both Case A (p' 0 ≤ 5/12) and Case B1' (p' 1 = 5/12, p' 0 ∈ (5/12, 1/2]):
    -- Here p' 2 ≥ 1/12 > γ and moment p' ≤ 1 - p' 0, so lam' j = (p' j - γ)/(1 - 3γ) works!
    have hp'2_ge : 1 / 12 ≤ p' 2 := by
      by_cases hA : p' 0 ≤ 5 / 12
      · linarith
      · push Not at hA
        have hp'1 : p' 1 = 5 / 12 := by
          rcases hp'.2 with hall | ⟨i, hi⟩
          · exact False.elim (hA.not_ge (hall 0))
          · match i with
            | 0 => linarith
            | 1 => exact hi
            | 2 => linarith
        linarith
    let lam' (j : Fin 3) := (p' j - γ) / (1 - 3 * γ)
    have hlam' : Simplex lam' := by
      refine ⟨?_, ?_⟩
      · intro i
        apply div_nonneg _ h1m3γ_pos.le
        have : p' 2 ≤ p' i := ho (Fin.le_last i)
        linarith
      · simp only [lam', Fin.sum_univ_three]
        rw [← add_div, ← add_div, div_eq_one_iff_eq h1m3γ_pos.ne']
        linarith
    have hw_eq (j : Fin 3) : γ + (1 - 3 * γ) * lam' j = p' j := by
      dsimp only [lam']
      have hne : 1 - 3 * γ ≠ 0 := h1m3γ_pos.ne'
      rw [mul_div_cancel₀ _ hne]; ring
    apply htransfer lam' hlam'
    simp_rw [hw_eq]
    have hQ_eq : moment p' = p' 0 ^ 2 + p' 1 ^ 2 + p' 2 ^ 2 := by
      simp [moment, Fin.sum_univ_three]
    have hC_eq : (∑ i : Fin 3, p' i ^ 3) = p' 0 ^ 3 + p' 1 ^ 3 + p' 2 ^ 3 := by
      simp [Fin.sum_univ_three]
    have hQ_le : moment p' ≤ 1 - p' 0 := by
      rw [hQ_eq]
      by_cases hA : p' 0 ≤ 5 / 12
      · let w := ((3 * p' 0 - 1) / 2) ^ 2 - (p' 1 - (1 - p' 0) / 2) ^ 2
        have hw0 : 0 ≤ w := by dsimp only [w]; nlinarith
        have hid : 1 - p' 0 - (p' 0 ^ 2 + p' 1 ^ 2 + p' 2 ^ 2) =
            3 * p' 0 * (1 - 2 * p' 0) + 2 * w := by
          have hp2e : p' 2 = 1 - p' 0 - p' 1 := by linarith
          dsimp only [w]; rw [hp2e]; ring
        nlinarith [hp'.1.1 0]
      · push Not at hA
        have hp'1 : p' 1 = 5 / 12 := by
          rcases hp'.2 with hall | ⟨i, hi⟩
          · exact False.elim (hA.not_ge (hall 0))
          · match i with
            | 0 => linarith
            | 1 => exact hi
            | 2 => linarith
        have hp2e : p' 2 = 7 / 12 - p' 0 := by linarith
        rw [hp'1, hp2e]
        nlinarith
    have hnobad := k3_nobad_of_antitone hp'.1.2 ho hQ_le
    have hbad0 : ∀ i j, bad p' i j = 0 := by
      intro i j
      unfold bad
      split_ifs with hij
      · rfl
      · exact max_eq_right (by linarith [hnobad i j hij])
    have hadj0 : ∀ i j, adj p' i j = 0 := fun i j => by
      unfold adj; split_ifs <;> simp [hbad0]
    have hdual := Base.dual hp'.1.1 hp'.1.2 hg'
    have hce := Base.centered_energy hp'.1.2
    have hsum_ge : (moment p' - 2 * (∑ i, p' i ^ 3) + moment p' ^ 2) / 2 ≤
        ∑ j : Fin 3, p' j * halfVar p' M' j := by
      have h1 : moment p' - 2 * (∑ i, p' i ^ 3) + moment p' ^ 2 ≤
          ∑ j, p' j * column p' M' j := by
        rw [← hce]
        refine le_trans (le_of_eq ?_) hdual
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hadj0 i j]; ring
      have h2 : (∑ j : Fin 3, p' j * halfVar p' M' j) = (∑ j : Fin 3, p' j * column p' M' j) / 2 := by
        simp only [halfVar, mul_div_assoc, sum_div]
      linarith
    refine le_trans ?_ hsum_ge
    rw [hQ_eq, hC_eq]
    by_cases hA : p' 0 ≤ 5 / 12
    · have hid := k3_caseA_identity (p' 0) (p' 1) (p' 2) hsum
      dsimp only at hid
      let w := ((3 * p' 0 - 1) / 2) ^ 2 - (p' 1 - (1 - p' 0) / 2) ^ 2
      have hw0 : 0 ≤ w := by
        dsimp only [w]
        have h1 : 0 ≤ p' 1 - (1 - p' 0) / 2 := by linarith
        have h2 : p' 1 - (1 - p' 0) / 2 ≤ (3 * p' 0 - 1) / 2 := by linarith
        nlinarith only [h1, h2]
      have h1 : 0 ≤ (12 * p' 0 - 5) ^ 2 * ((12 * p' 0 - 1) ^ 2 - 6) / 1152 := by
        have hp0_lo : 1 / 3 ≤ p' 0 := by linarith
        have h3 : (3 : ℝ) ≤ (12 * p' 0 - 1) ^ 2 - 6 := by nlinarith only [hp0_lo]
        have : 0 ≤ (12 * p' 0 - 5) ^ 2 * ((12 * p' 0 - 1) ^ 2 - 6) :=
          mul_nonneg (sq_nonneg _) (by linarith)
        linarith
      have h2 : 0 ≤ p' 0 * (5 - 12 * p' 0) * w :=
        mul_nonneg (mul_nonneg (hp'.1.1 0) (by linarith)) hw0
      dsimp only [w] at h2
      linarith [sq_nonneg (((3 * p' 0 - 1) / 2) ^ 2 - (p' 1 - (1 - p' 0) / 2) ^ 2)]
    · push Not at hA
      have hp'1 : p' 1 = 5 / 12 := by
        rcases hp'.2 with hall | ⟨i, hi⟩
        · exact False.elim (hA.not_ge (hall 0))
        · match i with
          | 0 => linarith
          | 1 => exact hi
          | 2 => linarith
      rw [hp'1]
      have hid := k3_caseB1_identity (p' 0) (p' 2) (by linarith)
      dsimp only at hid
      have hpos : 0 ≤ (6 * p' 0 - 1) ^ 2 * (12 * p' 0 - 5) ^ 2 / 2592 := by positivity
      linarith
  · -- Case B2': p' 0 > 1/2, p' 1 = 5/12 -> lam' = (1/2, 1/2, 0), Cauchy-Schwarz gives >= 9/80 > 125/1152
    push Not at hcase
    have hp'1 : p' 1 = 5 / 12 := by
      rcases hp'.2 with hall | ⟨i, hi⟩
      · exact False.elim ((by linarith : (5 / 12 : ℝ) < p' 0).not_ge (hall 0))
      · match i with
        | 0 => linarith
        | 1 => exact hi
        | 2 => linarith
    let lam' : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    have hlam' : Simplex lam' := by
      refine ⟨fun i => by fin_cases i <;> norm_num [lam'], by norm_num [lam', Fin.sum_univ_three]⟩
    apply htransfer lam' hlam'
    have hcs_gap : (2 : ℝ) ≤ (M' 0 0 - M' 1 0) ^ 2 + (M' 0 1 - M' 1 1) ^ 2 := by
      have hg01 : 1 ≤ M' 0 0 - M' 0 1 := by linarith [hg' 0 1 (by decide)]
      have hg10 : 1 ≤ M' 1 1 - M' 1 0 := by linarith [hg' 1 0 (by decide)]
      have hs2 : 2 ≤ (M' 0 0 - M' 1 0) + (M' 1 1 - M' 0 1) := by linarith
      nlinarith [sq_nonneg ((M' 0 0 - M' 1 0) - (M' 1 1 - M' 0 1))]
    have hc0 := column_ge_two_point (M := M') hp'.1.1 (show (0 : Fin 3) ≠ 1 by decide) 0
    have hc1 := column_ge_two_point (M := M') hp'.1.1 (show (0 : Fin 3) ≠ 1 by decide) 1
    have hsum_pos : 0 < p' 0 + p' 1 := by linarith
    have hadd : 2 * (p' 0 * p' 1) ≤ (p' 0 + p' 1) * (column p' M' 0 + column p' M' 1) := by
      have hm : 2 * (p' 0 * p' 1) ≤ p' 0 * p' 1 * ((M' 0 0 - M' 1 0) ^ 2 + (M' 0 1 - M' 1 1) ^ 2) := by
        nlinarith [mul_nonneg (hp'.1.1 0) (hp'.1.1 1)]
      linarith
    have hhalf_sum : p' 0 * p' 1 / (p' 0 + p' 1) ≤ halfVar p' M' 0 + halfVar p' M' 1 := by
      unfold halfVar
      rw [div_le_iff₀ hsum_pos]
      linarith
    have hratio_ge : (5 : ℝ) / 22 ≤ p' 0 * p' 1 / (p' 0 + p' 1) := by
      rw [hp'1, div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have hv2_nonneg : 0 ≤ halfVar p' M' 2 := halfVar_nonneg hp'.1.1 2
    have hsum_eval :
        (∑ j : Fin 3, (γ + (1 - 3 * γ) * lam' j) * halfVar p' M' j) =
          ((1 - γ) / 2) * (halfVar p' M' 0 + halfVar p' M' 1) + γ * halfVar p' M' 2 := by
      simp only [lam', Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hsum_eval]
    have h99 : (99 : ℝ) / 200 ≤ (1 - γ) / 2 := by linarith
    nlinarith

/-- Extremal matrix `M*` attaining `125 / 1152` on `S_1(5/12)` (shifted by column constants from `H(p*)`). -/
def MStar : Fin 3 → Fin 3 → ℝ :=
  ![![1, 0, 0],
    ![0, 1, 0],
    ![1/4, 1/4, 5/4]]

/-- **Part `[A4]` for `M*`:** On `S_1(37/100)`, `M*` always achieves half-variance `≥ 629 / 5760`. -/
lemma MStar_on_S1_37 {q : Fin 3 → ℝ} (hq : InS1Cut (37 / 100) q) :
    ∃ j : Fin 3, (629 : ℝ) / 5760 ≤ halfVar q MStar j := by
  have hq0 : 0 ≤ q 0 := hq.1.1 0
  have hq1 : 0 ≤ q 1 := hq.1.1 1
  have hq2 : 0 ≤ q 2 := hq.1.1 2
  have hsum : q 0 + q 1 + q 2 = 1 := by simpa [Fin.sum_univ_three] using hq.1.2
  have hcol2 : halfVar q MStar 2 = 25 / 32 * q 2 * (1 - q 2) := by
    simp only [halfVar, column, MStar, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have : q 0 = 1 - q 1 - q 2 := by linarith
    rw [this]; ring
  have hcol2_ok : 1681 / 10000 ≤ q 2 → q 2 ≤ 63 / 100 → (629 : ℝ) / 5760 ≤ halfVar q MStar 2 := by
    intro hlo hhi
    rw [hcol2]
    nlinarith only [hlo, hhi]
  rcases hq.2 with hall | ⟨i, hi⟩
  · -- Interior: max q_i ≤ 37/100 ⇒ q 2 ∈ [26/100, 37/100]
    exact ⟨2, hcol2_ok (by linarith [hall 0, hall 1]) (by linarith [hall 2])⟩
  · match i with
    | 2 =>
      exact ⟨2, hcol2_ok (by linarith) (by linarith)⟩
    | 0 =>
      -- Slice 0: q 0 = 37/100, q 2 ∈ [0, 63/100]
      by_cases hsplit : 1681 / 10000 ≤ q 2
      · exact ⟨2, hcol2_ok hsplit (by linarith)⟩
      · push Not at hsplit
        refine ⟨1, ?_⟩
        have hcol1 : halfVar q MStar 1 =
            (1 / 2 : ℝ) * (q 0 * (0 - (q 1 + q 2 / 4)) ^ 2 +
              q 1 * (1 - (q 1 + q 2 / 4)) ^ 2 + q 2 * (1 / 4 - (q 1 + q 2 / 4)) ^ 2) := by
          simp only [halfVar, column, MStar, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          ring
        rw [hcol1, hi, show q 1 = 63 / 100 - q 2 by linarith]
        nlinarith only [hq2, hsplit]
    | 1 =>
      -- Slice 1: q 1 = 37/100 (symmetric to Slice 0 under 0 ↔ 1)
      by_cases hsplit : 1681 / 10000 ≤ q 2
      · exact ⟨2, hcol2_ok hsplit (by linarith)⟩
      · push Not at hsplit
        refine ⟨0, ?_⟩
        have hcol0 : halfVar q MStar 0 =
            (1 / 2 : ℝ) * (q 0 * (1 - (q 0 + q 2 / 4)) ^ 2 +
              q 1 * (0 - (q 0 + q 2 / 4)) ^ 2 + q 2 * (1 / 4 - (q 0 + q 2 / 4)) ^ 2) := by
          simp only [halfVar, column, MStar, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          ring
        rw [hcol0, hi, show q 0 = 63 / 100 - q 2 by linarith]
        nlinarith only [hq2, hsplit]

set_option maxHeartbeats 800000 in
/-- **Lemma 2 (Two-Cutoff Matrix Lemma, `[A3]`–`[A4]`):**
Let `s_η = 1 / 2000` and `η_0 = s_η^2 = 1 / 4000000`.
For EVERY unit-gap `3 × 3` matrix `M`, either `S_1(5/12)` or `S_1(37/100)` guarantees
a column half-variance of at least `(125 + η_0) / 1152`. -/
theorem lemma2_two_cutoff_matrix {M : Fin 3 → Fin 3 → ℝ} (hg : UnitGap M) :
    (∀ p : Fin 3 → ℝ, InS1Cut (5 / 12) p → ∃ j : Fin 3, (125 + 1 / 4000000 : ℝ) / 1152 ≤ halfVar p M j) ∨
    (∀ q : Fin 3 → ℝ, InS1Cut (37 / 100) q → ∃ j : Fin 3, (125 + 1 / 4000000 : ℝ) / 1152 ≤ halfVar q M j) := by
  by_cases h1 : ∀ p : Fin 3 → ℝ, InS1Cut (5 / 12) p →
      ∃ j : Fin 3, (125 + 1 / 4000000 : ℝ) / 1152 ≤ halfVar p M j
  · exact Or.inl h1
  · right
    push Not at h1
    obtain ⟨p0, hp0, hlt0⟩ := h1
    -- Sort p0 descending by e = sortDesc p0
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
    have hlt : ∀ j : Fin 3, halfVar p M' j < (125 + 1 / 4000000 : ℝ) / 1152 := by
      intro j
      have heq : halfVar p M' j = halfVar p0 M (e j) := by
        unfold halfVar column
        congr 1
        simp only [p, M', Function.comp_apply]
        rw [e.sum_comp (fun i => p0 i * M i (e j))]
        exact e.sum_comp (fun i => p0 i * (M i (e j) - ∑ k, p0 k * M k (e j)) ^ 2)
      rw [heq]; exact hlt0 (e j)
    have hsum : p 0 + p 1 + p 2 = 1 := by simpa [Fin.sum_univ_three] using hp.1.2
    have h01 : p 1 ≤ p 0 := ho (by decide)
    have h12 : p 2 ≤ p 1 := ho (by decide)
    have hQ_eq : moment p = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by simp [moment, Fin.sum_univ_three]
    have hC_eq : (∑ i : Fin 3, p i ^ 3) = p 0 ^ 3 + p 1 ^ 3 + p 2 ^ 3 := by simp [Fin.sum_univ_three]
    -- Weighted sum < (125 + η_0)/1152
    have havg_lt : (∑ j : Fin 3, p j * halfVar p M' j) < (125 + 1 / 4000000 : ℝ) / 1152 := by
      by_contra hge
      push Not at hge
      have hge2 : ((125 + 1 / 4000000 : ℝ) / 1152) * 2 ≤ ∑ j : Fin 3, p j * column p M' j := by
        have : (∑ j : Fin 3, p j * halfVar p M' j) = (∑ j : Fin 3, p j * column p M' j) / 2 := by
          simp only [halfVar, mul_div_assoc, sum_div]
        linarith
      obtain ⟨j, hj⟩ := Base.reach hp.1.1 hp.1.2 hge2
      have : (125 + 1 / 4000000 : ℝ) / 1152 ≤ halfVar p M' j := by unfold halfVar; linarith
      exact (hlt j).not_ge this
    -- Step 1: Exclude Case B2 (p 0 ≥ 23/50)
    have hp0_lt_23_50 : p 0 < 23 / 50 := by
      by_contra hge
      push Not at hge
      have hp1_eq : p 1 = 5 / 12 := by
        rcases hp.2 with hall | ⟨i, hi⟩
        · linarith [hall 0]
        · match i with
          | 0 => linarith
          | 1 => exact hi
          | 2 => linarith
      obtain ⟨j, hj⟩ := halfVar_two_row_cauchy hp.1.1 hg' (show (0 : Fin 3) ≠ 1 by decide) (by linarith)
      have hbad : (125 + 1 / 4000000 : ℝ) / 1152 ≤ p 0 * p 1 / (2 * (p 0 + p 1)) := by
        rw [hp1_eq, div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
      exact (hlt j).not_ge (hbad.trans hj)
    -- Step 2: Show 1 - p 0 - Q ≥ 0 (so -H_{ij}(p) ≥ 0 for i ≠ j)
    have hQ_le : moment p ≤ 1 - p 0 := by
      rw [hQ_eq]
      by_cases hA : p 0 ≤ 5 / 12
      · let w := ((3 * p 0 - 1) / 2) ^ 2 - (p 1 - (1 - p 0) / 2) ^ 2
        have hw0 : 0 ≤ w := by dsimp only [w]; nlinarith
        have hid : 1 - p 0 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) = 3 * p 0 * (1 - 2 * p 0) + 2 * w := by
          have hp2e : p 2 = 1 - p 0 - p 1 := by linarith
          dsimp only [w]; rw [hp2e]; ring
        nlinarith [hp.1.1 0]
      · push Not at hA
        have hp1_eq : p 1 = 5 / 12 := by
          rcases hp.2 with hall | ⟨i, hi⟩
          · linarith [hall 0]
          · match i with
            | 0 => linarith
            | 1 => exact hi
            | 2 => linarith
        have hp2e : p 2 = 7 / 12 - p 0 := by linarith
        rw [hp1_eq, hp2e]
        nlinarith
    have hnobad := k3_nobad_of_antitone hp.1.2 ho hQ_le
    -- Step 3: Apply SOS identity to obtain both excess bounds
    have hsos := sos_identity_3x3 (M := M') hp.1.2
    have hgap_nonneg :
        0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, if i = j then 0 else p i * p j * (-H p i j) * (M' i i - M' i j - 1) := by
      refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
      split_ifs with hij
      · exact le_rfl
      · have hnegH : 0 ≤ -H p i j := by
          simp only [H, hij, ite_false]
          linarith [hnobad i j hij]
        have hgap : 0 ≤ M' i i - M' i j - 1 := by linarith [hg' i j hij]
        have hpij : 0 ≤ p i * p j := mul_nonneg (hp.1.1 i) (hp.1.1 j)
        positivity
    have hsq_nonneg :
        0 ≤ (∑ i : Fin 3, ∑ j : Fin 3, p i * p j * (M' i j - (∑ k, p k * M' k j) - H p i j) ^ 2) / 2 := by
      apply div_nonneg _ (by norm_num)
      exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hp.1.1 i) (hp.1.1 j)) (sq_nonneg _)
    have hce := Base.centered_energy hp.1.2
    have hH2_lt : (moment p - 2 * (∑ i, p i ^ 3) + moment p ^ 2) / 2 - 125 / 1152 <
        (1 / 4000000 : ℝ) / 1152 := by
      rw [← hce]; linarith
    have hH2_ge : (125 : ℝ) / 1152 ≤ (moment p - 2 * (∑ i, p i ^ 3) + moment p ^ 2) / 2 := by
      rw [hQ_eq, hC_eq]
      by_cases hA : p 0 ≤ 5 / 12
      · have hid := k3_caseA_identity (p 0) (p 1) (p 2) hsum
        dsimp only at hid
        let w := ((3 * p 0 - 1) / 2) ^ 2 - (p 1 - (1 - p 0) / 2) ^ 2
        have hp0_lo : 1 / 3 ≤ p 0 := by linarith
        have hw0 : 0 ≤ w := by
          dsimp only [w]
          have ha : 0 ≤ p 1 - (1 - p 0) / 2 := by linarith
          have hb : p 1 - (1 - p 0) / 2 ≤ (3 * p 0 - 1) / 2 := by linarith
          nlinarith only [ha, hb]
        have h1 : 0 ≤ (12 * p 0 - 5) ^ 2 * ((12 * p 0 - 1) ^ 2 - 6) / 1152 := by
          have : (3 : ℝ) ≤ (12 * p 0 - 1) ^ 2 - 6 := by nlinarith only [hp0_lo]
          have : 0 ≤ (12 * p 0 - 5) ^ 2 * ((12 * p 0 - 1) ^ 2 - 6) :=
            mul_nonneg (sq_nonneg _) (by linarith)
          linarith
        have h2 : 0 ≤ p 0 * (5 - 12 * p 0) * w :=
          mul_nonneg (mul_nonneg (hp.1.1 0) (by linarith)) hw0
        dsimp only [w] at h2
        linarith [sq_nonneg (((3 * p 0 - 1) / 2) ^ 2 - (p 1 - (1 - p 0) / 2) ^ 2)]
      · push Not at hA
        have hp1_eq : p 1 = 5 / 12 := by
          rcases hp.2 with hall | ⟨i, hi⟩
          · linarith [hall 0]
          · match i with
            | 0 => linarith
            | 1 => exact hi
            | 2 => linarith
        rw [hp1_eq]
        have hid := k3_caseB1_identity (p 0) (p 2) (by linarith)
        dsimp only at hid
        have hpos : 0 ≤ (6 * p 0 - 1) ^ 2 * (12 * p 0 - 5) ^ 2 / 2592 := by positivity
        linarith
    have hsq_lt :
        (∑ i : Fin 3, ∑ j : Fin 3, p i * p j * (M' i j - (∑ k, p k * M' k j) - H p i j) ^ 2) / 2 <
          (1 / 4000000 : ℝ) / 1152 := by
      rw [hce] at hsos; linarith
    -- Step 4: Quantitative localization ‖p - p*‖₁ < (3/4) s_η and ‖p - p*‖_∞ < (3/8) s_η
    let s_eta : ℝ := 1 / 2000
    have hp_close :
        |p 0 - 5 / 12| + |p 1 - 5 / 12| + |p 2 - 1 / 6| < 3 / 4 * s_eta ∧
        |p 0 - 5 / 12| < 3 / 8 * s_eta ∧ |p 1 - 5 / 12| < 3 / 8 * s_eta ∧ |p 2 - 1 / 6| < 3 / 8 * s_eta := by
      rw [hQ_eq, hC_eq] at hH2_lt
      by_cases hA : p 0 ≤ 5 / 12
      · have hid := k3_caseA_identity (p 0) (p 1) (p 2) hsum
        dsimp only at hid
        let w := ((3 * p 0 - 1) / 2) ^ 2 - (p 1 - (1 - p 0) / 2) ^ 2
        have hp0_lo : 1 / 3 ≤ p 0 := by linarith
        have hw0 : 0 ≤ w := by
          dsimp only [w]
          have h1 : 0 ≤ p 1 - (1 - p 0) / 2 := by linarith
          have h2 : p 1 - (1 - p 0) / 2 ≤ (3 * p 0 - 1) / 2 := by linarith
          nlinarith only [h1, h2]
        have hterm1_nonneg : 0 ≤ (12 * p 0 - 5) ^ 2 * ((12 * p 0 - 1) ^ 2 - 6) / 1152 := by
          have h3 : (3 : ℝ) ≤ (12 * p 0 - 1) ^ 2 - 6 := by nlinarith only [hp0_lo]
          have : 0 ≤ (12 * p 0 - 5) ^ 2 * ((12 * p 0 - 1) ^ 2 - 6) :=
            mul_nonneg (sq_nonneg _) (by linarith)
          linarith
        have hterm2_nonneg : 0 ≤ p 0 * (5 - 12 * p 0) * w :=
          mul_nonneg (mul_nonneg (hp.1.1 0) (by linarith)) hw0
        have hbdry_lt : (12 * p 0 - 5) ^ 2 * ((12 * p 0 - 1) ^ 2 - 6) / 1152 < s_eta ^ 2 / 1152 := by
          dsimp only [s_eta, w] at hterm2_nonneg ⊢
          linarith [sq_nonneg (((3 * p 0 - 1) / 2) ^ 2 - (p 1 - (1 - p 0) / 2) ^ 2)]
        have hp0_gap : 5 / 12 - p 0 < s_eta / 20 := by
          have h3 : (3 : ℝ) ≤ (12 * p 0 - 1) ^ 2 - 6 := by nlinarith only [hp0_lo]
          have h3mul : 3 * (12 * p 0 - 5) ^ 2 ≤ (12 * p 0 - 5) ^ 2 * ((12 * p 0 - 1) ^ 2 - 6) := by
            nlinarith only [h3, sq_nonneg (12 * p 0 - 5)]
          have h3lt : 3 * (12 * p 0 - 5) ^ 2 < s_eta ^ 2 := by
            dsimp only [s_eta] at hbdry_lt ⊢; linarith only [h3mul, hbdry_lt]
          have h400 : (20 * (5 / 12 - p 0)) ^ 2 ≤ 3 * (12 * p 0 - 5) ^ 2 := by
            have hid2 : 3 * (12 * p 0 - 5) ^ 2 - (20 * (5 / 12 - p 0)) ^ 2 =
                32 * (5 / 12 - p 0) ^ 2 := by ring
            linarith only [hid2, sq_nonneg (5 / 12 - p 0)]
          have hs0 : (0 : ℝ) < s_eta := by dsimp only [s_eta]; norm_num
          have hsq : (20 * (5 / 12 - p 0)) ^ 2 < s_eta ^ 2 := lt_of_le_of_lt h400 h3lt
          have hlt20 : 20 * (5 / 12 - p 0) < s_eta := by
            nlinarith only [hsq, hs0, hA]
          dsimp only [s_eta] at hlt20 ⊢; linarith only [hlt20]
        have hw_lt : w < s_eta / 48 := by
          have h2w2 : 2 * w ^ 2 < s_eta ^ 2 / 1152 := by
            dsimp only [s_eta, w] at hterm2_nonneg ⊢; linarith only [hid, hH2_lt, hterm1_nonneg, hterm2_nonneg]
          have h48 : (48 * w) ^ 2 < s_eta ^ 2 := by
            dsimp only [s_eta] at h2w2 ⊢; nlinarith only [h2w2]
          have hs0 : (0 : ℝ) < s_eta := by dsimp only [s_eta]; norm_num
          have hlt48 : 48 * w < s_eta := by nlinarith only [h48, hs0, hw0]
          dsimp only [s_eta] at hlt48 ⊢; linarith only [hlt48]
        have humax_gt : (1 : ℝ) / 10 < (3 * p 0 - 1) / 2 := by dsimp only [s_eta] at hp0_gap; linarith
        have hu_nonneg : 0 ≤ p 1 - (1 - p 0) / 2 := by linarith
        have hp01_lt : p 0 - p 1 < 5 / 24 * s_eta := by
          have hfac : w = (p 0 - p 1) * ((3 * p 0 - 1) / 2 + (p 1 - (1 - p 0) / 2)) := by
            dsimp only [w]; ring
          have hsum_gt : (1 : ℝ) / 10 < (3 * p 0 - 1) / 2 + (p 1 - (1 - p 0) / 2) := by linarith
          nlinarith only [hfac, hsum_gt, hw_lt, h01]
        have ha0 : |p 0 - 5 / 12| = 5 / 12 - p 0 := by rw [abs_of_nonpos (by linarith)]; ring
        have ha1 : |p 1 - 5 / 12| = 5 / 12 - p 1 := by rw [abs_of_nonpos (by linarith)]; ring
        have ha2 : |p 2 - 1 / 6| = p 2 - 1 / 6 := by rw [abs_of_nonneg (by linarith)]
        rw [ha0, ha1, ha2]
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      · push Not at hA
        have hp1_eq : p 1 = 5 / 12 := by
          rcases hp.2 with hall | ⟨i, hi⟩
          · linarith [hall 0]
          · match i with
            | 0 => linarith
            | 1 => exact hi
            | 2 => linarith
        rw [hp1_eq] at hH2_lt
        have hid := k3_caseB1_identity (p 0) (p 2) (by linarith)
        dsimp only at hid
        have hsq_lt_b1 : (12 * p 0 - 5) ^ 2 < s_eta ^ 2 := by
          have h6 : (9 : ℝ) / 4 ≤ (6 * p 0 - 1) ^ 2 := by nlinarith only [hA]
          have hmul : (9 / 4 : ℝ) * (12 * p 0 - 5) ^ 2 ≤ (6 * p 0 - 1) ^ 2 * (12 * p 0 - 5) ^ 2 :=
            mul_le_mul_of_nonneg_right h6 (sq_nonneg _)
          dsimp only [s_eta]; linarith only [hmul, hid, hH2_lt]
        have hp0_gap : p 0 - 5 / 12 < s_eta / 12 := by
          dsimp only [s_eta] at hsq_lt_b1 ⊢
          nlinarith only [hsq_lt_b1, hA]
        have ha0 : |p 0 - 5 / 12| = p 0 - 5 / 12 := abs_of_nonneg (by linarith)
        have ha1 : |p 1 - 5 / 12| = 0 := by rw [hp1_eq]; norm_num
        have ha2 : |p 2 - 1 / 6| = p 0 - 5 / 12 := by
          rw [show p 2 - 1 / 6 = -(p 0 - 5 / 12) by linarith, abs_neg, abs_of_nonneg (by linarith)]
        rw [ha0, ha1, ha2]
        refine ⟨by linarith, by linarith, by dsimp only [s_eta]; norm_num, by linarith⟩
    -- Step 5: Entrywise lock |M'_{ij} - c_j - M*_{ij}| < (43/24) s_η
    let pStar : Fin 3 → ℝ := ![5 / 12, 5 / 12, 1 / 6]
    have hQ_close : |moment p - moment pStar| < 3 / 4 * s_eta := by
      have hid : moment p - moment pStar =
          (p 0 + 5 / 12) * (p 0 - 5 / 12) + (p 1 + 5 / 12) * (p 1 - 5 / 12) +
          (p 2 + 1 / 6) * (p 2 - 1 / 6) := by
        simp only [moment, pStar, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        ring
      rw [hid]
      have htri := abs_add_le ((p 0 + 5 / 12) * (p 0 - 5 / 12) + (p 1 + 5 / 12) * (p 1 - 5 / 12))
        ((p 2 + 1 / 6) * (p 2 - 1 / 6))
      have htri2 := abs_add_le ((p 0 + 5 / 12) * (p 0 - 5 / 12)) ((p 1 + 5 / 12) * (p 1 - 5 / 12))
      rw [abs_mul] at htri
      rw [abs_mul, abs_mul] at htri2
      have hb0 : |p 0 + 5 / 12| ≤ 1 := by rw [abs_of_nonneg (by linarith [hp.1.1 0])]; linarith
      have hb1 : |p 1 + 5 / 12| ≤ 1 := by rw [abs_of_nonneg (by linarith [hp.1.1 1])]; linarith
      have hb2 : |p 2 + 1 / 6| ≤ 1 := by rw [abs_of_nonneg (by linarith [hp.1.1 2])]; linarith
      have hm0 : |p 0 + 5 / 12| * |p 0 - 5 / 12| ≤ |p 0 - 5 / 12| := by nlinarith only [hb0, abs_nonneg (p 0 - 5 / 12)]
      have hm1 : |p 1 + 5 / 12| * |p 1 - 5 / 12| ≤ |p 1 - 5 / 12| := by nlinarith only [hb1, abs_nonneg (p 1 - 5 / 12)]
      have hm2 : |p 2 + 1 / 6| * |p 2 - 1 / 6| ≤ |p 2 - 1 / 6| := by nlinarith only [hb2, abs_nonneg (p 2 - 1 / 6)]
      linarith only [htri, htri2, hm0, hm1, hm2, hp_close.1]
    have hH_close : ∀ i j : Fin 3, |H p i j - H pStar i j| < 3 / 2 * s_eta := by
      intro i j
      have hid : H p i j - H pStar i j = -(p i - pStar i) - (p j - pStar j) + (moment p - moment pStar) := by
        unfold H; ring
      rw [hid]
      have h1 := abs_add_le (-(p i - pStar i) - (p j - pStar j)) (moment p - moment pStar)
      have h2 := abs_sub (-(p i - pStar i)) (p j - pStar j)
      rw [abs_neg] at h2
      have hpi : |p i - pStar i| < 3 / 8 * s_eta := by
        match i with
        | 0 => exact hp_close.2.1
        | 1 => exact hp_close.2.2.1
        | 2 => exact hp_close.2.2.2
      have hpj : |p j - pStar j| < 3 / 8 * s_eta := by
        match j with
        | 0 => exact hp_close.2.1
        | 1 => exact hp_close.2.2.1
        | 2 => exact hp_close.2.2.2
      linarith
    have hp_min : ∀ i : Fin 3, (1 : ℝ) / 7 < p i := by
      intro i
      match i with
      | 0 => have := abs_lt.mp hp_close.2.1; dsimp only [s_eta] at this; linarith
      | 1 => have := abs_lt.mp hp_close.2.2.1; dsimp only [s_eta] at this; linarith
      | 2 => have := abs_lt.mp hp_close.2.2.2; dsimp only [s_eta] at this; linarith
    have hM_H_close : ∀ i j : Fin 3, |M' i j - (∑ k, p k * M' k j) - H p i j| < 7 / 24 * s_eta := by
      intro i j
      have hsingle : p i * p j * (M' i j - (∑ k, p k * M' k j) - H p i j) ^ 2 ≤
          ∑ a : Fin 3, ∑ b : Fin 3, p a * p b * (M' a b - (∑ k, p k * M' k b) - H p a b) ^ 2 := by
        have h1 : p i * p j * (M' i j - (∑ k, p k * M' k j) - H p i j) ^ 2 ≤
            ∑ b : Fin 3, p i * p b * (M' i b - (∑ k, p k * M' k b) - H p i b) ^ 2 :=
          single_le_sum (f := fun b => p i * p b * (M' i b - (∑ k, p k * M' k b) - H p i b) ^ 2)
            (fun b _ => mul_nonneg (mul_nonneg (hp.1.1 i) (hp.1.1 b)) (sq_nonneg _)) (mem_univ j)
        have h2 : (∑ b : Fin 3, p i * p b * (M' i b - (∑ k, p k * M' k b) - H p i b) ^ 2) ≤
            ∑ a : Fin 3, ∑ b : Fin 3, p a * p b * (M' a b - (∑ k, p k * M' k b) - H p a b) ^ 2 :=
          single_le_sum (f := fun a => ∑ b : Fin 3, p a * p b * (M' a b - (∑ k, p k * M' k b) - H p a b) ^ 2)
            (fun a _ => sum_nonneg fun b _ =>
              mul_nonneg (mul_nonneg (hp.1.1 a) (hp.1.1 b)) (sq_nonneg _)) (mem_univ i)
        exact h1.trans h2
      have hpij : (1 : ℝ) / 49 < p i * p j := by
        have hi := hp_min i; have hj := hp_min j; nlinarith only [hi, hj]
      have hsq_bound : (M' i j - (∑ k, p k * M' k j) - H p i j) ^ 2 < (7 / 24 * s_eta) ^ 2 := by
        dsimp only [s_eta] at hsq_lt ⊢
        nlinarith only [hsingle, hpij, hsq_lt, sq_nonneg (M' i j - (∑ k, p k * M' k j) - H p i j)]
      rw [abs_lt]
      dsimp only [s_eta] at hsq_bound ⊢
      constructor <;> nlinarith only [hsq_bound]
    have hHstar_Mstar : ∀ i j : Fin 3, H pStar i j + pStar j + 1 / 24 = MStar i j := by
      intro i j
      match i, j with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
        simp only [H, moment, pStar, MStar, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        norm_num
    have hM_close_Mstar : ∀ i j : Fin 3,
        |(M' i j - ((∑ k, p k * M' k j) - pStar j - 1 / 24)) - MStar i j| ≤ 43 / 24 * s_eta := by
      intro i j
      have hid : (M' i j - ((∑ k, p k * M' k j) - pStar j - 1 / 24)) - MStar i j =
          (M' i j - (∑ k, p k * M' k j) - H p i j) + (H p i j - H pStar i j) := by
        linarith [hHstar_Mstar i j]
      rw [hid]
      have htri := abs_add_le (M' i j - (∑ k, p k * M' k j) - H p i j) (H p i j - H pStar i j)
      linarith [hM_H_close i j, hH_close i j]
    -- Step 6: Transfer MStar lower bound on S_1(37/100) to M', then back to M via e
    intro q hq
    let q' : Fin 3 → ℝ := q ∘ e
    have hq' : InS1Cut (37 / 100) q' := by
      refine ⟨⟨fun i => hq.1.1 (e i), (e.sum_comp q).trans hq.1.2⟩, ?_⟩
      rcases hq.2 with hall | ⟨i, hi⟩
      · exact Or.inl fun k => hall (e k)
      · exact Or.inr ⟨e.symm i, by simp [q', hi]⟩
    obtain ⟨j, hj⟩ := MStar_on_S1_37 hq'
    have hrange : ∀ i : Fin 3, (0 : ℝ) ≤ MStar i j ∧ MStar i j ≤ 5 / 4 := by
      intro i
      match i, j with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
        simp only [MStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        norm_num
    have hpert := halfVar_perturb_of_range (X := fun i => M' i j) (Y := fun i => MStar i j)
      hq'.1 (c := (∑ k, p k * M' k j) - pStar j - 1 / 24) (a := 0) (b := 5 / 4)
      (δ := 43 / 24 * s_eta) (by dsimp only [s_eta]; norm_num) (by norm_num)
      hrange (fun i => hM_close_Mstar i j)
    have hM'_ge : (125 + 1 / 4000000 : ℝ) / 1152 ≤ halfVar q' M' j := by
      unfold halfVar column at hj ⊢
      dsimp only [s_eta] at hpert
      linarith
    exact exists_halfVar_perm e ⟨j, hM'_ge⟩

/-- **Part `[A5]` (Exact rational assembly of full-space separation exponent):**
All four Phase-2 error branches and the box-removed final exponent `E_final`
strictly exceed `125 / 1152`. -/
theorem theorem6_final_exponent :
    let B : ℝ := 125 / 1152
    let eta0 : ℝ := 1 / 4000000
    let eps : ℝ := eta0 / 2304
    let E2 : ℝ := B + eta0 / 2304
    let delta2 : ℝ := eps ^ 2 / 500
    let r : ℝ := eps ^ 2 / 1000
    let exp_tail : ℝ := (1 - r) / 2
    let exp_rule1 : ℝ := (1 - r) * B + 5 / 12 * delta2
    let exp_rule2a : ℝ := (1 - r) * B + ((1 - r) / 200) * eps ^ 2 - delta2
    let exp_rule2b : ℝ := (1 - r) * B + r * E2
    let E_box : ℝ := exp_rule2b
    let delta_box : ℝ := (E_box - B) / 2
    let E_final : ℝ := (1 - delta_box) * E_box
    E2 ≤ (1 - eps) ^ 2 / 2 ∧
    E_box ≤ exp_tail ∧ E_box ≤ exp_rule1 ∧ E_box ≤ exp_rule2a ∧
    B < E_box ∧ E_box < 1 ∧ B < E_final := by
  dsimp only
  norm_num

end Theorem6

end GaussianBAI
