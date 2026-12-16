module

public import GaussianBAI.K4.DualCore
public import GaussianBAI.Certs.K4CenterBallData
public import GaussianBAI.Certs.K4CornerBallData

@[expose] public section
noncomputable section
set_option maxRecDepth 8000
namespace GaussianBAI

namespace K4

open scoped BigOperators
open Finset

/-!
# Theorem 5 Parts 4 and 5: Giant Origin Center Ball & All 12 Origin Corner Balls

This module formalizes:
- **Part 4 (Giant Origin Center Ball)**: `h + 2 d2 + 3 d3 ≤ 9/25`, `‖p - 1/4‖_∞ ≤ 9/100`:
  1. Exact dual flow `F_{rs} = p_s (1_{r=s} - p_r - p_s + Q) + (11/100)(q_s - mt_s)` with `W_j = p_j`,
     proved off-diagonally nonpositive (`F_{rs} ≤ 0`) everywhere on the ball, yielding the exact
     orthogonal identity `Phi4 mu p M ≥ 3/32 + P_ort(u, v, w, h, g, d3)`.
  2. Exact 4-line hand-written SOS proofs for BOTH Inner Balls:
     - Branch A (`u ≤ 0`, `s = -u ≤ 1/45`, `U ≤ 1/45`),
     - Branch B (`0 ≤ u ≤ 1/120`, with exact single-coordinate lower bound `‖q - mt‖₂² ≥ (9/16) h²`
       proved across all 5 regions of `InS1Adapt`).
  3. Proved-sound 4D exact-integer De Casteljau verifier (`checkDC4Tree_sound` for all degrees `≤ 4`)
     validating all 22 remainder pieces in `K4CenterBallData.lean`.
- **Part 5 (All 12 Origin Corner Balls)**: `h ≤ 1/5, d2 ≤ 1/20, d3 ≤ 1/10, ek, el ≤ 1/20`:
  1. Rank-1 dual flow soundness (`W_m = 39/100` for `m ∈ {i, j}`, `11/100` otherwise, `N_w[m] > 0`).
  2. Proved-sound 5-variable tagged monomial-absorption verifier (`checkTagged5_sound` on `[0, 1]^5`),
     closing ALL 12 corner balls via `K4CornerBallData.lean` (`by decide`).
-/

/-! ### Part 4a: Exact Dual Reduction & Orthogonal Identity on the Giant Origin Center Ball -/

/-- Orthogonal excess polynomial `P_ort(u, v, w, h, g, d3)` on the Giant Origin Center Ball. -/
def centerPort (u v w h g d3 : ℝ) : ℝ :=
  (11 / 200 : ℝ) * ((u - (g + h / 2)) ^ 2 + (1 / 2 : ℝ) * (v - h) ^ 2 + (1 / 2 : ℝ) * (w - d3) ^ 2) -
  (3 / 4 : ℝ) * u * (v ^ 2 - w ^ 2) +
  (1 / 2 : ℝ) * (u ^ 2 + (1 / 2 : ℝ) * v ^ 2 + (1 / 2 : ℝ) * w ^ 2) ^ 2

set_option maxHeartbeats 600000 in
/-- **Part 4a (Center Ball Dual Reduction & Orthogonal Identity):**
On the Giant Origin Center Ball (`0 ≤ h, d2, d3`, `h + 2 d2 + 3 d3 ≤ 9/25`, `∀ j, |p j - 1/4| ≤ 9/100`),
taking `W_j = p_j` and the exact dual flow `F_{rs} = p_s (1_{r=s} - p_r - p_s + Q) + (11/100)(q_s - mt_s)`
gives `3 / 32 + centerPort u v w h g d3 ≤ Phi4 (muOfGaps h d2 d3) p M`! -/
theorem center_ball_dual_reduction {h d2 d3 : ℝ} {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hh : 0 ≤ h) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3)
    (hrad : h + 2 * d2 + 3 * d3 ≤ 9 / 25)
    (hp : Simplex p) (hball : ∀ j : Fin 4, |p j - 1 / 4| ≤ 9 / 100) (hg : UnitGap M) :
    let q : Fin 4 → ℝ := fun j => p j - 1 / 4
    let u := q 0 + q 1
    let v := q 0 - q 1
    let w := q 2 - q 3
    let g := d2 + d3 / 2
    (3 / 32 : ℝ) + centerPort u v w h g d3 ≤ Phi4 (muOfGaps h d2 d3) p M := by
  dsimp only
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.2
  let q : Fin 4 → ℝ := fun j => p j - 1 / 4
  have hq_bd : ∀ j : Fin 4, -(9 / 100 : ℝ) ≤ q j ∧ q j ≤ 9 / 100 := fun j => abs_le.mp (hball j)
  have hp_pos : ∀ j : Fin 4, 4 / 25 ≤ p j := fun j => by have := (hq_bd j).1; dsimp only [q] at this; linarith
  have hq_sum : q 0 + q 1 + q 2 + q 3 = 0 := by dsimp only [q]; linarith
  let muMean : ℝ := (h + 2 * d2 + 3 * d3) / 4
  let mt : Fin 4 → ℝ := fun j => muOfGaps h d2 d3 j - muMean
  have hmt_lo : ∀ j : Fin 4, -(9 / 100 : ℝ) ≤ mt j := by
    intro j; match j with
    | 0 => simp only [mt, muOfGaps, muMean, Matrix.cons_val_zero]; linarith
    | 1 => simp only [mt, muOfGaps, muMean, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
    | 2 => simp only [mt, muOfGaps, muMean, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; linarith
    | 3 => simp only [mt, muOfGaps, muMean, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; linarith
  -- Dual column weights lam_j = (p_j - 11/100) / (14/25) ∈ Δ_4 so dualW lam j = p j!
  let lam : Fin 4 → ℝ := fun j => (p j - 11 / 100) / (14 / 25)
  have hlam : Simplex lam := by
    refine ⟨fun j => div_nonneg (by linarith [hp_pos j]) (by norm_num), ?_⟩
    simp only [lam, Fin.sum_univ_four]; linarith
  have hW_eq : ∀ j : Fin 4, dualW lam j = p j := by
    intro j; unfold dualW; dsimp only [lam]; ring
  let Qp : ℝ := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2
  have hQp_eq : Qp = 1 / 4 + (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) := by
    dsimp only [Qp, q]; linear_combination (1 / 2 : ℝ) * hsum
  have hQp_le : Qp ≤ 1 / 4 + 81 / 2500 := by
    have hq0 := hq_bd 0; have hq1 := hq_bd 1; have hq2 := hq_bd 2; have hq3 := hq_bd 3
    have h0 : q 0 ^ 2 ≤ (9 / 100 : ℝ) ^ 2 := by nlinarith only [hq0.1, hq0.2]
    have h1 : q 1 ^ 2 ≤ (9 / 100 : ℝ) ^ 2 := by nlinarith only [hq1.1, hq1.2]
    have h2 : q 2 ^ 2 ≤ (9 / 100 : ℝ) ^ 2 := by nlinarith only [hq2.1, hq2.2]
    have h3 : q 3 ^ 2 ≤ (9 / 100 : ℝ) ^ 2 := by nlinarith only [hq3.1, hq3.2]
    linarith only [hQp_eq, h0, h1, h2, h3]
  let F : Fin 4 → Fin 4 → ℝ := fun r s =>
    p s * ((if r = s then (1 : ℝ) else 0) - p r - p s + Qp) + (11 / 100 : ℝ) * (q s - mt s)
  have hp3_s : p 3 = 1 - p 0 - p 1 - p 2 := by linarith only [hsum]
  have hq3_s : q 3 = -q 0 - q 1 - q 2 := by linarith only [hq_sum]
  have hFrow : ∀ r : Fin 4, ∑ s : Fin 4, F r s = 0 := by
    intro r
    have hmt_sum : mt 0 + mt 1 + mt 2 + mt 3 = 0 := by
      simp only [mt, muOfGaps, muMean, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
    have hmt3_s : mt 3 = -mt 0 - mt 1 - mt 2 := by linarith only [hmt_sum]
    match r with
    | 0 | 1 | 2 | 3 =>
      simp only [F, Fin.sum_univ_four, ite_true, ite_false,
        show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
        show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
        show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
        show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide]
      dsimp only [Qp]
      rw [hp3_s, hq3_s, hmt3_s]; ring
  -- Off-diagonal nonpositivity F r s ≤ 0 (1-line quadratic bound!)
  have hFoff : ∀ r s : Fin 4, r ≠ s → F r s ≤ 0 := by
    intro r s hrs
    simp only [F, hrs, ite_false, zero_sub]
    have hps0 : 0 ≤ p s := hp.1 s
    have hqr := hq_bd r
    have hqs := hq_bd s
    have hmt := hmt_lo s
    have hstep1 : p s * (-p r - p s + Qp) ≤ p s * (-1 / 4 - q r - q s + 81 / 2500) := by
      have : -p r - p s + Qp ≤ -1 / 4 - q r - q s + 81 / 2500 := by dsimp only [q]; linarith
      exact mul_le_mul_of_nonneg_left this hps0
    have hstep2 : (11 / 100 : ℝ) * (q s - mt s) ≤ (11 / 100 : ℝ) * (q s + 9 / 100) := by linarith
    have hps_q : p s = 1 / 4 + q s := by dsimp only [q]; ring
    rw [hps_q] at hstep1 ⊢
    have hqr_step : (1 / 4 + q s) * (-1 / 4 - q r - q s + 81 / 2500) ≤
        (1 / 4 + q s) * (-1 / 4 + 9 / 100 - q s + 81 / 2500) := by
      have : 0 ≤ 1 / 4 + q s := by linarith
      nlinarith
    have hquad : (1 / 4 + q s) * (-1 / 4 + 9 / 100 - q s + 81 / 2500) + (11 / 100 : ℝ) * (q s + 9 / 100) ≤ 0 := by
      have hid :
          (1 / 4 + q s) * (-1 / 4 + 9 / 100 - q s + 81 / 2500) + (11 / 100 : ℝ) * (q s + 9 / 100) =
          -(q s + 669 / 5000) ^ 2 - 102439 / 25000000 := by ring
      linarith only [hid, sq_nonneg (q s + 669 / 5000)]
    linarith only [hstep1, hstep2, hqr_step, hquad]
  -- Apply primal_dual_sound on translated (mt, M - muMean)
  have hpd := primal_dual_sound (mu := mt) (p := p) (lam := lam) (M := fun i j => M i j - muMean) (F := F)
    hp (fun i j hij => by have := hg i j hij; linarith) hlam hFoff hFrow
  rw [Phi4_shift (muOfGaps h d2 d3) p M muMean hp] at hpd
  -- Exact algebraic identity: dualLB4 lam F mt p = 3/32 + centerPort u v w h g d3!
  have hid : dualLB4 lam F mt p = (3 / 32 : ℝ) + centerPort (q 0 + q 1) (q 0 - q 1) (q 2 - q 3) h (d2 + d3 / 2) d3 := by
    -- First compute fbar_s = ∑_r p_r F_{rs} = (11/100) * (q s - mt s)!
    have hfbar : ∀ s : Fin 4, (∑ r : Fin 4, p r * F r s) = (11 / 100 : ℝ) * (q s - mt s) := by
      intro s
      match s with
      | 0 | 1 | 2 | 3 =>
        simp only [F, Fin.sum_univ_four, ite_true, ite_false,
          show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
          show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
          show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide]
        dsimp only [Qp]
        rw [hp3_s]; ring
    -- Expand dualLB4 using dualW lam j = p j (clearing p_j ≠ 0 cleanly!)
    have hpne : ∀ j : Fin 4, p j ≠ 0 := fun j => by linarith [hp_pos j]
    unfold dualLB4 dualC dualQ
    simp_rw [hfbar, hW_eq]
    -- Split (∑_i p_i F_{ii}) - (1/2) ∑_s (∑_i p_i F_{is}^2 - fbar_s^2) / p_s - ∑_s fbar_s mt_s - (50/11) ∑_s fbar_s^2
    have hcol_sim : ∀ s : Fin 4,
        (∑ r : Fin 4, p r * F r s ^ 2) - ((11 / 100 : ℝ) * (q s - mt s)) ^ 2 =
        p s ^ 2 * (p s - 2 * p s ^ 2 + Qp * p s - 2 * (∑ r : Fin 4, p r ^ 2 * (if r = s then 1 else 0)) * 0 +
          (∑ r : Fin 4, p r * ((if r = s then (1 : ℝ) else 0) - p r - p s + Qp) ^ 2)) -
        p s ^ 2 * (p s - 2 * p s ^ 2 + Qp * p s) := by
      intro s
      have hfs_zero : ∑ r : Fin 4, p r * ((if r = s then (1 : ℝ) else 0) - p r - p s + Qp) = 0 := by
        match s with
        | 0 | 1 | 2 | 3 =>
          simp only [Fin.sum_univ_four, ite_true, ite_false,
            show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
            show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
            show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
            show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide]
          dsimp only [Qp]
          rw [hp3_s]; ring
      have hexp : ∀ r : Fin 4, p r * F r s ^ 2 =
          p s ^ 2 * (p r * ((if r = s then (1 : ℝ) else 0) - p r - p s + Qp) ^ 2) +
          2 * p s * ((11 / 100 : ℝ) * (q s - mt s)) *
            (p r * ((if r = s then (1 : ℝ) else 0) - p r - p s + Qp)) +
          p r * ((11 / 100 : ℝ) * (q s - mt s)) ^ 2 := fun r => by dsimp only [F]; ring
      simp only [hexp, sum_add_distrib, ← mul_sum, ← sum_mul, hfs_zero, hp.2]
      ring
    -- Use hcol_sim to cancel p s from the denominator (1 / (2 * p s))!
    have hsum_cancel :
        (∑ r : Fin 4, p r * (F r r - (1 / 2) * ∑ s : Fin 4, F r s ^ 2 / p s)) -
        (∑ s : Fin 4, (50 / 11 - 1 / (2 * p s)) * ((11 / 100 : ℝ) * (q s - mt s)) ^ 2) =
        (∑ r : Fin 4, p r * F r r) -
        (1 / 2 : ℝ) * (∑ s : Fin 4, p s * (∑ r : Fin 4, p r * ((if r = s then (1 : ℝ) else 0) - p r - p s + Qp) ^ 2)) -
        (50 / 11 : ℝ) * (∑ s : Fin 4, ((11 / 100 : ℝ) * (q s - mt s)) ^ 2) := by
      have hcomm : (∑ r : Fin 4, p r * ((1 / 2 : ℝ) * ∑ s : Fin 4, F r s ^ 2 / p s)) =
          ∑ s : Fin 4, (1 / (2 * p s)) * (∑ r : Fin 4, p r * F r s ^ 2) := by
        simp_rw [mul_sum]; rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        refine sum_congr rfl fun r _ => by ring
      have h1 : (∑ r : Fin 4, p r * (F r r - (1 / 2 : ℝ) * ∑ s : Fin 4, F r s ^ 2 / p s)) =
          (∑ r : Fin 4, p r * F r r) - (∑ r : Fin 4, p r * ((1 / 2 : ℝ) * ∑ s : Fin 4, F r s ^ 2 / p s)) := by
        simp_rw [mul_sub, sum_sub_distrib]
      have h2 : (∑ s : Fin 4, (50 / 11 - 1 / (2 * p s)) * ((11 / 100 : ℝ) * (q s - mt s)) ^ 2) =
          (50 / 11 : ℝ) * (∑ s : Fin 4, ((11 / 100 : ℝ) * (q s - mt s)) ^ 2) -
          (∑ s : Fin 4, (1 / (2 * p s)) * ((11 / 100 : ℝ) * (q s - mt s)) ^ 2) := by
        simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]
      have hcomb :
          (∑ s : Fin 4, (1 / (2 * p s)) * ((∑ r : Fin 4, p r * F r s ^ 2) - ((11 / 100 : ℝ) * (q s - mt s)) ^ 2)) =
          (1 / 2 : ℝ) * ∑ s : Fin 4, p s * ∑ r : Fin 4, p r * ((if r = s then (1 : ℝ) else 0) - p r - p s + Qp) ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [hcol_sim s]
        have hne := hpne s
        field_simp [hne]; ring
      have hsub :
          (∑ s : Fin 4, (1 / (2 * p s)) * ((∑ r : Fin 4, p r * F r s ^ 2) - ((11 / 100 : ℝ) * (q s - mt s)) ^ 2)) =
          (∑ s : Fin 4, (1 / (2 * p s)) * (∑ r : Fin 4, p r * F r s ^ 2)) -
          (∑ s : Fin 4, (1 / (2 * p s)) * ((11 / 100 : ℝ) * (q s - mt s)) ^ 2) := by
        simp_rw [mul_sub, sum_sub_distrib]
      linarith only [h1, h2, hcomm, hcomb, hsub]
    rw [sub_right_comm, hsum_cancel]
    -- Now ZERO denominators remain! Expand Fin 4 sums and close by exact polynomial identity!
    have hp0_e : p 0 = 1 / 4 + q 0 := by dsimp only [q]; ring
    have hp1_e : p 1 = 1 / 4 + q 1 := by dsimp only [q]; ring
    have hp2_e : p 2 = 1 / 4 + q 2 := by dsimp only [q]; ring
    have hp3_e : p 3 = 1 / 4 - q 0 - q 1 - q 2 := by dsimp only [q]; linarith
    have hq3_e : q 3 = -q 0 - q 1 - q 2 := by linarith
    simp only [Fin.sum_univ_four, F, Qp, centerPort, mt, muOfGaps, muMean, ite_true, ite_false,
      show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
      show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
      show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hp0_e, hp1_e, hp2_e, hp3_e, hq3_e]
    ring
  linarith

/-! ### Part 4b: Hand-Written 4-Line SOS Proofs for Both Inner Balls -/

/-- **Inner Ball Branch A (`u ≤ 0`, `s = -u ≤ 1/45`, `U = g + h/2 ≤ 1/45`):**
`0 ≤ centerPort u v w h g d3` via the 4-line hand-written SOS! -/
theorem center_ball_inner_A {u v w h g d3 : ℝ}
    (hu0 : u ≤ 0) (hs : -u ≤ 1 / 45) (hU : g + h / 2 ≤ 1 / 45)
    (_hh : 0 ≤ h) (hd3 : 0 ≤ d3) (hd3_le : d3 ≤ 2 * (g + h / 2)) :
    0 ≤ centerPort u v w h g d3 := by
  let s := -u
  let U := g + h / 2
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith
  have hU0 : 0 ≤ U := by dsimp only [U]; linarith
  have hw2 : w ^ 2 = (3 / 2 : ℝ) * (w - d3) ^ 2 + 3 * d3 ^ 2 - (1 / 2 : ℝ) * (w - 3 * d3) ^ 2 := by ring
  have hd3_sq : d3 ^ 2 ≤ 4 * U ^ 2 := by dsimp only [U]; nlinarith only [hd3, hd3_le]
  have h1 : (3 / 4 : ℝ) * s * w ^ 2 ≤ (9 / 8 : ℝ) * s * (w - d3) ^ 2 + (9 / 4 : ℝ) * s * d3 ^ 2 := by
    have : 0 ≤ (3 / 8 : ℝ) * s * (w - 3 * d3) ^ 2 := by positivity
    rw [hw2]; linarith
  have h2 : (9 / 4 : ℝ) * s * d3 ^ 2 ≤ 9 * s * U ^ 2 := by
    have := mul_le_mul_of_nonneg_left hd3_sq (show 0 ≤ (9 / 4 : ℝ) * s by positivity)
    linarith
  have h3 : (11 / 200 : ℝ) * (u - U) ^ 2 = (11 / 200 : ℝ) * (s + U) ^ 2 := by dsimp only [s]; ring
  have h4 : (11 / 50 : ℝ) * s * U ≤ (11 / 200 : ℝ) * (s + U) ^ 2 := by
    have : 0 ≤ (s - U) ^ 2 := sq_nonneg (s - U)
    nlinarith
  have hcoeff1 : (9 / 8 : ℝ) * s ≤ 11 / 400 := by dsimp only [s]; linarith
  have ht1 : (9 / 8 : ℝ) * s * (w - d3) ^ 2 ≤ (11 / 400 : ℝ) * (w - d3) ^ 2 :=
    mul_le_mul_of_nonneg_right hcoeff1 (sq_nonneg _)
  have ht2 : 9 * s * U ^ 2 ≤ (11 / 50 : ℝ) * s * U := by
    have hU9 : 9 * U ≤ 11 / 50 := by dsimp only [U]; linarith
    have hsU : 0 ≤ s * U := mul_nonneg hs0 hU0
    nlinarith
  have hpos_v : 0 ≤ (3 / 4 : ℝ) * s * v ^ 2 := by positivity
  have hpos_vh : 0 ≤ (11 / 400 : ℝ) * (v - h) ^ 2 := by positivity
  have hpos_q4 : 0 ≤ (1 / 2 : ℝ) * (u ^ 2 + (1 / 2 : ℝ) * v ^ 2 + (1 / 2 : ℝ) * w ^ 2) ^ 2 := by positivity
  unfold centerPort
  have hrew : -((3 / 4 : ℝ) * u * (v ^ 2 - w ^ 2)) = (3 / 4 : ℝ) * s * v ^ 2 - (3 / 4 : ℝ) * s * w ^ 2 := by
    dsimp only [s]; ring
  dsimp only [U] at h2 h3 h4 ht2
  linarith only [h1, h2, h3, h4, ht1, ht2, hpos_v, hpos_vh, hpos_q4, hrew]

/-- Exact single-coordinate lower bound across ALL 5 regions of `InS1Adapt` on the Giant Origin Center Ball:
`(9 / 16) * h^2 ≤ (u - U)^2 + (1/2) * (v - h)^2 + (1/2) * (w - d3)^2`! -/
lemma center_ball_branchB_dist {h d2 d3 : ℝ} {p : Fin 4 → ℝ}
    (hh : 0 ≤ h) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) (hrad : h + 2 * d2 + 3 * d3 ≤ 9 / 25)
    (hp : InS1Adapt h d2 d3 p) :
    let q : Fin 4 → ℝ := fun j => p j - 1 / 4
    (9 / 16 : ℝ) * h ^ 2 ≤
      ((q 0 + q 1) - (d2 + d3 / 2 + h / 2)) ^ 2 +
      (1 / 2 : ℝ) * ((q 0 - q 1) - h) ^ 2 +
      (1 / 2 : ℝ) * ((q 2 - q 3) - d3) ^ 2 := by
  dsimp only
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.1.2
  let q : Fin 4 → ℝ := fun j => p j - 1 / 4
  let muMean : ℝ := (h + 2 * d2 + 3 * d3) / 4
  let mt : Fin 4 → ℝ := fun j => muOfGaps h d2 d3 j - muMean
  have hq3 : q 3 = -q 0 - q 1 - q 2 := by dsimp only [q]; linarith
  -- Exact orthogonal norm identity: ∑_j (q_j - mt_j)^2 = (1/2) * ((u - U)^2 + (1/2)(v - h)^2 + (1/2)(w - d3)^2)
  -- WAIT: check the factor of 1/2!
  -- q_0 = (u+v)/2, q_1 = (u-v)/2, q_2 = (-u+w)/2, q_3 = (-u-w)/2!
  -- ∑_j (q_j - mt_j)^2 = (1/2)(u-U)^2 + (1/2)(v-h)^2? Wait: ((u-U)+(v-h))^2/4 + ((u-U)-(v-h))^2/4 = ((u-U)^2 + (v-h)^2)/2,
  -- plus ((-u+U)+(w-d3))^2/4 + ((-u+U)-(w-d3))^2/4 = ((u-U)^2 + (w-d3)^2)/2,
  -- TOTAL = (u - U)^2 + (1/2)*(v - h)^2 + (1/2)*(w - d3)^2!! EXACT FACTOR 1!!
  have hnorm :
      (q 0 - mt 0) ^ 2 + (q 1 - mt 1) ^ 2 + (q 2 - mt 2) ^ 2 + (q 3 - mt 3) ^ 2 =
      ((q 0 + q 1) - (d2 + d3 / 2 + h / 2)) ^ 2 +
      (1 / 2 : ℝ) * ((q 0 - q 1) - h) ^ 2 +
      (1 / 2 : ℝ) * ((q 2 - q 3) - d3) ^ 2 := by
    simp only [mt, muOfGaps, muMean, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [hq3]; ring
  rw [← hnorm]
  -- Unsaturated thresholds on Giant Origin Center Ball (h + d2 + d3/2 ≤ h + 2 d2 + 3 d3 ≤ 9/25 < 19/52)
  have hc1_eq : c1Of d2 d3 = 1 / 4 + 11 / 25 * (d2 + d3 / 2) := by
    unfold c1Of; exact min_eq_left (by linarith)
  have ha_eq : aOf h d2 d3 = 1 / 4 + 13 / 25 * (h + d2 + d3 / 2) := by
    unfold aOf; exact min_eq_left (by linarith)
  have hmt0 : mt 0 = 3 / 4 * h + 1 / 2 * (d2 + d3 / 2) := by
    simp only [mt, muOfGaps, muMean, Matrix.cons_val_zero]; ring
  have hmt1 : mt 1 = 1 / 2 * (d2 + d3 / 2 - h / 2) := by
    simp only [mt, muOfGaps, muMean, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have hmt2 : mt 2 = (-h / 2 - d2 + d3 / 2) / 2 := by
    simp only [mt, muOfGaps, muMean, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have hmt3 : mt 3 = (-h / 2 - d2 - 3 / 2 * d3) / 2 := by
    simp only [mt, muOfGaps, muMean, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
  rcases hp.2 with ⟨h0, _, _, _⟩ | h0 | h1 | h2 | h3
  · -- Interior: q 0 ≤ (11/25) g ⇒ mt 0 - q 0 ≥ (3/4) h + (3/50) g ≥ (3/4) h!
    rw [hc1_eq] at h0
    have hgap : 3 / 4 * h ≤ mt 0 - q 0 := by dsimp only [q]; linarith only [h0, hmt0, hd2, hd3]
    nlinarith only [hgap, hh, sq_nonneg (q 1 - mt 1), sq_nonneg (q 2 - mt 2), sq_nonneg (q 3 - mt 3)]
  · -- Slice 0: q 0 = (11/25) g ⇒ mt 0 - q 0 ≥ (3/4) h!
    rw [hc1_eq] at h0
    have hgap : 3 / 4 * h ≤ mt 0 - q 0 := by dsimp only [q]; linarith only [h0, hmt0, hd2, hd3]
    nlinarith only [hgap, hh, sq_nonneg (q 1 - mt 1), sq_nonneg (q 2 - mt 2), sq_nonneg (q 3 - mt 3)]
  · -- Slice 1: q 1 = (13/25)(h + g) ⇒ q 1 - mt 1 = (77/100) h + (1/50) g ≥ (3/4) h!
    rw [ha_eq] at h1
    have hgap : 3 / 4 * h ≤ q 1 - mt 1 := by dsimp only [q]; linarith only [h1, hmt1, hh, hd2, hd3]
    nlinarith only [hgap, hh, sq_nonneg (q 0 - mt 0), sq_nonneg (q 2 - mt 2), sq_nonneg (q 3 - mt 3)]
  · -- Slice 2: q 2 = (13/25)(h + g) ⇒ q 2 - mt 2 = (77/100) h + (51/50) d2 + (1/100) d3 ≥ (3/4) h!
    rw [ha_eq] at h2
    have hgap : 3 / 4 * h ≤ q 2 - mt 2 := by dsimp only [q]; linarith only [h2, hmt2, hh, hd2, hd3]
    nlinarith only [hgap, hh, sq_nonneg (q 0 - mt 0), sq_nonneg (q 1 - mt 1), sq_nonneg (q 3 - mt 3)]
  · -- Slice 3: q 3 = (13/25)(h + g) ⇒ q 3 - mt 3 ≥ q 3 - mt 2 ≥ (3/4) h!
    rw [ha_eq] at h3
    have hgap : 3 / 4 * h ≤ q 3 - mt 3 := by dsimp only [q]; linarith only [h3, hmt3, hh, hd2, hd3]
    nlinarith only [hgap, hh, sq_nonneg (q 0 - mt 0), sq_nonneg (q 1 - mt 1), sq_nonneg (q 2 - mt 2)]

/-- **Inner Ball Branch B (`0 ≤ u ≤ 1/120`, all 5 regions of `InS1Adapt`):**
`0 ≤ centerPort u v w h g d3` via the 4-line hand-written SOS (`t = 9/10`, `θ = 81/161`)! -/
theorem center_ball_inner_B {h d2 d3 : ℝ} {p : Fin 4 → ℝ}
    (hh : 0 ≤ h) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) (hrad : h + 2 * d2 + 3 * d3 ≤ 9 / 25)
    (hp : InS1Adapt h d2 d3 p)
    (hu0 : 0 ≤ (p 0 - 1 / 4) + (p 1 - 1 / 4))
    (hu1 : (p 0 - 1 / 4) + (p 1 - 1 / 4) ≤ 1 / 120) :
    let q : Fin 4 → ℝ := fun j => p j - 1 / 4
    0 ≤ centerPort (q 0 + q 1) (q 0 - q 1) (q 2 - q 3) h (d2 + d3 / 2) d3 := by
  dsimp only
  let q : Fin 4 → ℝ := fun j => p j - 1 / 4
  let u := q 0 + q 1
  let v := q 0 - q 1
  let w := q 2 - q 3
  let g := d2 + d3 / 2
  have hu0' : 0 ≤ u := hu0
  have hu1' : u ≤ 1 / 120 := hu1
  have hdist := center_ball_branchB_dist hh hd2 hd3 hrad hp
  change (9 / 16 : ℝ) * h ^ 2 ≤ (u - (g + h / 2)) ^ 2 + (1 / 2 : ℝ) * (v - h) ^ 2 + (1 / 2 : ℝ) * (w - d3) ^ 2 at hdist
  have hv2 : (19 / 10 : ℝ) * (v - h) ^ 2 + (19 / 9 : ℝ) * h ^ 2 - v ^ 2 =
      (9 / 10 : ℝ) * (v - (19 / 9 : ℝ) * h) ^ 2 := by ring
  have hv_le : v ^ 2 ≤ (19 / 10 : ℝ) * (v - h) ^ 2 + (19 / 9 : ℝ) * h ^ 2 := by
    linarith only [hv2, sq_nonneg (v - (19 / 9 : ℝ) * h)]
  have hneg_uv : (3 / 4 : ℝ) * u * v ^ 2 ≤
      (19 / 1600 : ℝ) * (v - h) ^ 2 + (19 / 1440 : ℝ) * h ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hv_le (show 0 ≤ (3 / 4 : ℝ) * u by linarith only [hu0'])
    have h2 : (3 / 4 : ℝ) * u * ((19 / 10 : ℝ) * (v - h) ^ 2) ≤ (19 / 1600 : ℝ) * (v - h) ^ 2 := by
      nlinarith only [hu1', sq_nonneg (v - h)]
    have h3 : (3 / 4 : ℝ) * u * ((19 / 9 : ℝ) * h ^ 2) ≤ (19 / 1440 : ℝ) * h ^ 2 := by
      nlinarith only [hu1', sq_nonneg h]
    linarith only [h1, h2, h3]
  have hsplit_norm :
      (81 / 161 : ℝ) * ((11 / 400 : ℝ) * (v - h) ^ 2) + (80 / 161 : ℝ) * ((11 / 200 : ℝ) * ((9 / 16 : ℝ) * h ^ 2)) ≤
      (11 / 200 : ℝ) * ((u - (g + h / 2)) ^ 2 + (1 / 2 : ℝ) * (v - h) ^ 2 + (1 / 2 : ℝ) * (w - d3) ^ 2) := by
    have h1 : (81 / 161 : ℝ) * ((11 / 400 : ℝ) * (v - h) ^ 2) ≤
        (81 / 161 : ℝ) * ((11 / 200 : ℝ) * ((u - (g + h / 2)) ^ 2 + (1 / 2 : ℝ) * (v - h) ^ 2 + (1 / 2 : ℝ) * (w - d3) ^ 2)) := by
      have : 0 ≤ (u - (g + h / 2)) ^ 2 + (1 / 2 : ℝ) * (w - d3) ^ 2 := by positivity
      linarith only [this]
    have h2 : (80 / 161 : ℝ) * ((11 / 200 : ℝ) * ((9 / 16 : ℝ) * h ^ 2)) ≤
        (80 / 161 : ℝ) * ((11 / 200 : ℝ) * ((u - (g + h / 2)) ^ 2 + (1 / 2 : ℝ) * (v - h) ^ 2 + (1 / 2 : ℝ) * (w - d3) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist (by norm_num)) (by norm_num)
    linarith only [h1, h2]
  have hc1 : (19 / 1600 : ℝ) * (v - h) ^ 2 ≤ (81 / 161 : ℝ) * ((11 / 400 : ℝ) * (v - h) ^ 2) := by
    nlinarith only [sq_nonneg (v - h)]
  have hc2 : (19 / 1440 : ℝ) * h ^ 2 ≤ (80 / 161 : ℝ) * ((11 / 200 : ℝ) * ((9 / 16 : ℝ) * h ^ 2)) := by
    nlinarith only [sq_nonneg h]
  have hpos_w : 0 ≤ (3 / 4 : ℝ) * u * w ^ 2 := by positivity
  have hpos_q4 : 0 ≤ (1 / 2 : ℝ) * (u ^ 2 + (1 / 2 : ℝ) * v ^ 2 + (1 / 2 : ℝ) * w ^ 2) ^ 2 := by positivity
  change 0 ≤ centerPort u v w h g d3
  unfold centerPort
  have hrew : (3 / 4 : ℝ) * u * (v ^ 2 - w ^ 2) = (3 / 4 : ℝ) * u * v ^ 2 - (3 / 4 : ℝ) * u * w ^ 2 := by ring
  linarith only [hneg_uv, hsplit_norm, hc1, hc2, hpos_w, hpos_q4, hrew]

/-! ### Part 4c: Proved-Sound 4D Exact-Integer De Casteljau Bernstein Verifier -/

open GaussianBAI.Certs.K4CenterBall

/-- 1D Bernstein evaluation for vectors of length `≤ 5` (`d ∈ {0, 1, 2, 3, 4}`). -/
def evalBernV {α : Type} (ev : α → ℝ) (b : List α) (t : ℝ) : ℝ :=
  match b with
  | [b0] => ev b0
  | [b0, b1] => (1 - t) * ev b0 + t * ev b1
  | [b0, b1, b2] => (1 - t) ^ 2 * ev b0 + 2 * t * (1 - t) * ev b1 + t ^ 2 * ev b2
  | [b0, b1, b2, b3] =>
      (1 - t) ^ 3 * ev b0 + 3 * t * (1 - t) ^ 2 * ev b1 + 3 * t ^ 2 * (1 - t) * ev b2 + t ^ 3 * ev b3
  | [b0, b1, b2, b3, b4] =>
      (1 - t) ^ 4 * ev b0 + 4 * t * (1 - t) ^ 3 * ev b1 + 6 * t ^ 2 * (1 - t) ^ 2 * ev b2 +
      4 * t ^ 3 * (1 - t) * ev b3 + t ^ 4 * ev b4
  | _ => 0

/-- 4D Bernstein evaluation of a nested integer tensor `T` (degrees `≤ 4` on each axis). -/
def evalBern1 (b : List Int) (t : ℝ) : ℝ := evalBernV (fun x : Int => (x : ℝ)) b t
def evalBern2 (p : List (List Int)) (t2 t3 : ℝ) : ℝ := evalBernV (fun r => evalBern1 r t3) p t2
def evalBern3 (c : List (List (List Int))) (t1 t2 t3 : ℝ) : ℝ := evalBernV (fun p => evalBern2 p t2 t3) c t1
def evalBern4 (T : List (List (List (List Int)))) (t0 t1 t2 t3 : ℝ) : ℝ :=
  evalBernV (fun c => evalBern3 c t1 t2 t3) T t0

lemma evalBernV_nonneg {α : Type} {ev : α → ℝ} {b : List α} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hb : ∀ x ∈ b, 0 ≤ ev x) : 0 ≤ evalBernV ev b t := by
  match b with
  | [] => simp [evalBernV]
  | [b0] => exact hb b0 (by simp)
  | [b0, b1] =>
    simp only [evalBernV]
    have h0 := hb b0 (by simp); have h1 := hb b1 (by simp)
    have : 0 ≤ 1 - t := by linarith
    positivity
  | [b0, b1, b2] =>
    simp only [evalBernV]
    have h0 := hb b0 (by simp); have h1 := hb b1 (by simp); have h2 := hb b2 (by simp)
    have : 0 ≤ 1 - t := by linarith
    positivity
  | [b0, b1, b2, b3] =>
    simp only [evalBernV]
    have h0 := hb b0 (by simp); have h1 := hb b1 (by simp)
    have h2 := hb b2 (by simp); have h3 := hb b3 (by simp)
    have : 0 ≤ 1 - t := by linarith
    positivity
  | [b0, b1, b2, b3, b4] =>
    simp only [evalBernV]
    have h0 := hb b0 (by simp); have h1 := hb b1 (by simp); have h2 := hb b2 (by simp)
    have h3 := hb b3 (by simp); have h4 := hb b4 (by simp)
    have : 0 ≤ 1 - t := by linarith
    positivity
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [evalBernV]

/-- Predicate-guarded 1D vector De Casteljau left-half identity for all lengths `≤ 5`. -/
lemma evalBernV_dcLeft_P {α : Type} {ev : α → ℝ} {add : α → α → α} {scale : Int → α → α} {P : α → Prop}
    (hP_add : ∀ x y, P x → P y → P (add x y))
    (_hP_scale : ∀ k x, P x → P (scale k x))
    (hadd : ∀ x y, P x → P y → ev (add x y) = ev x + ev y)
    (hscale : ∀ k x, P x → ev (scale k x) = (k : ℝ) * ev x)
    (b : List α) (hb : b.length ≤ 5) (hPb : ∀ x ∈ b, P x) (t : ℝ) :
    evalBernV ev (dcLeftV add scale b) (2 * t) = (2 : ℝ) ^ (b.length - 1) * evalBernV ev b t := by
  match b with
  | [] => simp [dcLeftV, dcLeftVGo, evalBernV]
  | [b0] =>
    have h0 := hPb b0 (by simp)
    simp [dcLeftV, dcLeftVGo, evalBernV, hscale, h0]
  | [b0, b1] =>
    have h0 := hPb b0 (by simp); have h1 := hPb b1 (by simp)
    simp only [dcLeftV, dcLeftVGo, dcStepV, List.length_cons, List.length_nil, evalBernV]
    repeat first | rw [hscale] | rw [hadd]
    · push_cast; ring
    all_goals repeat first | assumption | apply hP_add
  | [b0, b1, b2] =>
    have h0 := hPb b0 (by simp); have h1 := hPb b1 (by simp); have h2 := hPb b2 (by simp)
    simp only [dcLeftV, dcLeftVGo, dcStepV, List.length_cons, List.length_nil, evalBernV]
    repeat first | rw [hscale] | rw [hadd]
    · push_cast; ring
    all_goals repeat first | assumption | apply hP_add
  | [b0, b1, b2, b3] =>
    have h0 := hPb b0 (by simp); have h1 := hPb b1 (by simp)
    have h2 := hPb b2 (by simp); have h3 := hPb b3 (by simp)
    simp only [dcLeftV, dcLeftVGo, dcStepV, List.length_cons, List.length_nil, evalBernV]
    repeat first | rw [hscale] | rw [hadd]
    · push_cast; ring
    all_goals repeat first | assumption | apply hP_add
  | [b0, b1, b2, b3, b4] =>
    have h0 := hPb b0 (by simp); have h1 := hPb b1 (by simp)
    have h2 := hPb b2 (by simp); have h3 := hPb b3 (by simp); have h4 := hPb b4 (by simp)
    simp only [dcLeftV, dcLeftVGo, dcStepV, List.length_cons, List.length_nil, evalBernV]
    repeat first | rw [hscale] | rw [hadd]
    · push_cast; ring
    all_goals repeat first | assumption | apply hP_add
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hb; omega

/-- Predicate-guarded 1D vector De Casteljau right-half identity for all lengths `≤ 5`. -/
lemma evalBernV_dcRight_P {α : Type} {ev : α → ℝ} {add : α → α → α} {scale : Int → α → α} {z : α} {P : α → Prop}
    (hP_add : ∀ x y, P x → P y → P (add x y))
    (_hP_scale : ∀ k x, P x → P (scale k x))
    (hadd : ∀ x y, P x → P y → ev (add x y) = ev x + ev y)
    (hscale : ∀ k x, P x → ev (scale k x) = (k : ℝ) * ev x)
    (b : List α) (hb : b.length ≤ 5) (hPb : ∀ x ∈ b, P x) (t : ℝ) :
    evalBernV ev (dcRightV add scale z b) (2 * t - 1) = (2 : ℝ) ^ (b.length - 1) * evalBernV ev b t := by
  match b with
  | [] => simp [dcRightV, dcRightVGo, evalBernV]
  | [b0] =>
    simp [dcRightV, dcRightVGo, evalBernV, List.getLastD]
  | [b0, b1] =>
    have h0 := hPb b0 (by simp); have h1 := hPb b1 (by simp)
    simp only [dcRightV, dcRightVGo, dcStepV, List.length_cons, List.length_nil, List.getLastD,
      List.getLast_cons_cons, List.getLast_singleton, List.cons_append, List.nil_append, evalBernV]
    repeat first | rw [hscale] | rw [hadd]
    · push_cast; ring
    all_goals assumption
  | [b0, b1, b2] =>
    have h0 := hPb b0 (by simp); have h1 := hPb b1 (by simp); have h2 := hPb b2 (by simp)
    simp only [dcRightV, dcRightVGo, dcStepV, List.length_cons, List.length_nil, List.getLastD,
      List.getLast_cons_cons, List.getLast_singleton, List.cons_append, List.nil_append, evalBernV]
    repeat first | rw [hscale] | rw [hadd]
    · push_cast; ring
    all_goals repeat first | assumption | apply hP_add
  | [b0, b1, b2, b3] =>
    have h0 := hPb b0 (by simp); have h1 := hPb b1 (by simp)
    have h2 := hPb b2 (by simp); have h3 := hPb b3 (by simp)
    simp only [dcRightV, dcRightVGo, dcStepV, List.length_cons, List.length_nil, List.getLastD,
      List.getLast_cons_cons, List.getLast_singleton, List.cons_append, List.nil_append, evalBernV]
    repeat first | rw [hscale] | rw [hadd]
    · push_cast; ring
    all_goals repeat first | assumption | apply hP_add
  | [b0, b1, b2, b3, b4] =>
    have h0 := hPb b0 (by simp); have h1 := hPb b1 (by simp)
    have h2 := hPb b2 (by simp); have h3 := hPb b3 (by simp); have h4 := hPb b4 (by simp)
    simp only [dcRightV, dcRightVGo, dcStepV, List.length_cons, List.length_nil, List.getLastD,
      List.getLast_cons_cons, List.getLast_singleton, List.cons_append, List.nil_append, evalBernV]
    repeat first | rw [hscale] | rw [hadd]
    · push_cast; ring
    all_goals repeat first | assumption | apply hP_add
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hb; omega

lemma evalBernV_addL_P {α : Type} {ev : α → ℝ} {add : α → α → α} {P : α → Prop}
    (hadd : ∀ x y, P x → P y → ev (add x y) = ev x + ev y)
    {xs ys : List α} (hlen : xs.length = ys.length) (h5 : xs.length ≤ 5)
    (hxs : ∀ x ∈ xs, P x) (hys : ∀ y ∈ ys, P y) (t : ℝ) :
    evalBernV ev (addL add xs ys) t = evalBernV ev xs t + evalBernV ev ys t := by
  match xs, ys with
  | [], [] => simp [addL, evalBernV]
  | [a0], [b0] =>
    simp [addL, evalBernV, hadd _ _ (hxs a0 (by simp)) (hys b0 (by simp))]
  | [a0, a1], [b0, b1] =>
    simp only [addL, evalBernV, hadd _ _ (hxs a0 (by simp)) (hys b0 (by simp)),
      hadd _ _ (hxs a1 (by simp)) (hys b1 (by simp))]; ring
  | [a0, a1, a2], [b0, b1, b2] =>
    simp only [addL, evalBernV, hadd _ _ (hxs a0 (by simp)) (hys b0 (by simp)),
      hadd _ _ (hxs a1 (by simp)) (hys b1 (by simp)),
      hadd _ _ (hxs a2 (by simp)) (hys b2 (by simp))]; ring
  | [a0, a1, a2, a3], [b0, b1, b2, b3] =>
    simp only [addL, evalBernV, hadd _ _ (hxs a0 (by simp)) (hys b0 (by simp)),
      hadd _ _ (hxs a1 (by simp)) (hys b1 (by simp)),
      hadd _ _ (hxs a2 (by simp)) (hys b2 (by simp)),
      hadd _ _ (hxs a3 (by simp)) (hys b3 (by simp))]; ring
  | [a0, a1, a2, a3, a4], [b0, b1, b2, b3, b4] =>
    simp only [addL, evalBernV, hadd _ _ (hxs a0 (by simp)) (hys b0 (by simp)),
      hadd _ _ (hxs a1 (by simp)) (hys b1 (by simp)),
      hadd _ _ (hxs a2 (by simp)) (hys b2 (by simp)),
      hadd _ _ (hxs a3 (by simp)) (hys b3 (by simp)),
      hadd _ _ (hxs a4 (by simp)) (hys b4 (by simp))]; ring
  | _ :: _ :: _ :: _ :: _ :: _ :: _, _ => simp at h5; omega
  | [], _ :: _ | [_], _ :: _ :: _ | [_, _], [] | [_, _], [_] | [_, _], _ :: _ :: _ :: _
  | [_, _, _], [] | [_, _, _], [_] | [_, _, _], [_, _] | [_, _, _], _ :: _ :: _ :: _ :: _
  | [_, _, _, _], [] | [_, _, _, _], [_] | [_, _, _, _], [_, _] | [_, _, _, _], [_, _, _]
  | [_, _, _, _], _ :: _ :: _ :: _ :: _ :: _
  | [_, _, _, _, _], [] | [_, _, _, _, _], [_] | [_, _, _, _, _], [_, _] | [_, _, _, _, _], [_, _, _]
  | [_, _, _, _, _], [_, _, _, _] | [_, _, _, _, _], _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

lemma evalBernV_scaleL_P {α : Type} {ev : α → ℝ} {scale : Int → α → α} {P : α → Prop}
    (hscale : ∀ k x, P x → ev (scale k x) = (k : ℝ) * ev x)
    (k : Int) (xs : List α) (h5 : xs.length ≤ 5) (hxs : ∀ x ∈ xs, P x) (t : ℝ) :
    evalBernV ev (xs.map (scale k)) t = (k : ℝ) * evalBernV ev xs t := by
  match xs with
  | [] => simp [evalBernV]
  | [a0] => simp [evalBernV, hscale k a0 (hxs a0 (by simp))]
  | [a0, a1] =>
    simp only [List.map, evalBernV, hscale k a0 (hxs a0 (by simp)), hscale k a1 (hxs a1 (by simp))]; ring
  | [a0, a1, a2] =>
    simp only [List.map, evalBernV, hscale k a0 (hxs a0 (by simp)), hscale k a1 (hxs a1 (by simp)),
      hscale k a2 (hxs a2 (by simp))]; ring
  | [a0, a1, a2, a3] =>
    simp only [List.map, evalBernV, hscale k a0 (hxs a0 (by simp)), hscale k a1 (hxs a1 (by simp)),
      hscale k a2 (hxs a2 (by simp)), hscale k a3 (hxs a3 (by simp))]; ring
  | [a0, a1, a2, a3, a4] =>
    simp only [List.map, evalBernV, hscale k a0 (hxs a0 (by simp)), hscale k a1 (hxs a1 (by simp)),
      hscale k a2 (hxs a2 (by simp)), hscale k a3 (hxs a3 (by simp)), hscale k a4 (hxs a4 (by simp))]; ring
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h5; omega

lemma evalBernV_map {α β : Type} {ev : β → ℝ} {f : α → β} {g : α → ℝ}
    {xs : List α} (h : ∀ x ∈ xs, ev (f x) = g x) (t : ℝ) :
    evalBernV ev (xs.map f) t = evalBernV g xs t := by
  match xs with
  | [] => simp [evalBernV]
  | [a0] => simp [evalBernV, h a0 (by simp)]
  | [a0, a1] => simp [evalBernV, h a0 (by simp), h a1 (by simp)]
  | [a0, a1, a2] => simp [evalBernV, h a0 (by simp), h a1 (by simp), h a2 (by simp)]
  | [a0, a1, a2, a3] => simp [evalBernV, h a0 (by simp), h a1 (by simp), h a2 (by simp), h a3 (by simp)]
  | [a0, a1, a2, a3, a4] =>
    simp [evalBernV, h a0 (by simp), h a1 (by simp), h a2 (by simp), h a3 (by simp), h a4 (by simp)]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [evalBernV]

lemma evalBernV_const_mul {α : Type} {ev : α → ℝ} (c : ℝ) (xs : List α) (t : ℝ) :
    evalBernV (fun x => c * ev x) xs t = c * evalBernV ev xs t := by
  match xs with
  | [] => simp [evalBernV]
  | [a0] => simp [evalBernV]
  | [a0, a1] => simp [evalBernV]; ring
  | [a0, a1, a2] => simp [evalBernV]; ring
  | [a0, a1, a2, a3] => simp [evalBernV]; ring
  | [a0, a1, a2, a3, a4] => simp [evalBernV]; ring
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [evalBernV]

/-- Shape-uniformity predicate for 4D tensors of degree `≤ 4` on each axis. -/
def HasShape4 (n0 n1 n2 n3 : Nat) (T : List (List (List (List Int)))) : Prop :=
  T.length = n0 ∧
  ∀ c ∈ T, c.length = n1 ∧
    ∀ p ∈ c, p.length = n2 ∧
      ∀ r ∈ p, r.length = n3

lemma dcLeftV_length {α : Type} (add : α → α → α) (scale : Int → α → α)
    (b : List α) (h5 : b.length ≤ 5) : (dcLeftV add scale b).length = b.length := by
  match b with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h5; omega

lemma dcRightV_length {α : Type} (add : α → α → α) (scale : Int → α → α) (z : α)
    (b : List α) (h5 : b.length ≤ 5) : (dcRightV add scale z b).length = b.length := by
  match b with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h5; omega

/-- **Soundness of 4D De Casteljau Tree Verifier (`checkDC4Tree_sound`):**
If `T` has uniform shape `(n0, n1, n2, n3)` with each `n_k ≤ 5` and `checkDC4Tree tr T = true`,
then `0 ≤ evalBern4 T t0 t1 t2 t3` for EVERY `(t0, t1, t2, t3) ∈ [0, 1]^4`! -/
theorem checkDC4Tree_sound (tr : DC4Tree) :
    ∀ {n0 n1 n2 n3 : Nat} (_hn0 : n0 ≤ 5) (_hn1 : n1 ≤ 5) (_hn2 : n2 ≤ 5) (_hn3 : n3 ≤ 5)
      (T : List (List (List (List Int)))),
      HasShape4 n0 n1 n2 n3 T → checkDC4Tree tr T = true →
      ∀ {t0 t1 t2 t3 : ℝ},
        0 ≤ t0 → t0 ≤ 1 → 0 ≤ t1 → t1 ≤ 1 → 0 ≤ t2 → t2 ≤ 1 → 0 ≤ t3 → t3 ≤ 1 →
        0 ≤ evalBern4 T t0 t1 t2 t3 := by
  -- Helper: preserve shape under addL / scaleL
  have haddL_len : ∀ {α : Type} (add : α → α → α) (xs ys : List α),
      xs.length = ys.length → (addL add xs ys).length = xs.length := by
    intro α add xs; induction xs with
    | nil => intro ys h; cases ys <;> simp [addL] at h ⊢
    | cons a as ih => intro ys h; cases ys with | nil => simp at h | cons b bs => simp [addL]; exact ih bs (by simpa using h)
  have haddL_mem : ∀ {α : Type} (add : α → α → α) (P : α → Prop)
      (hP : ∀ x y, P x → P y → P (add x y)) (xs ys : List α),
      (∀ x ∈ xs, P x) → (∀ y ∈ ys, P y) → ∀ z ∈ addL add xs ys, P z := by
    intro α add P hP xs; induction xs with
    | nil => intro ys _ _ z hz; simp [addL] at hz
    | cons a as ih =>
      intro ys hxs hys z hz; cases ys with
      | nil => simp [addL] at hz
      | cons b bs =>
        simp only [addL, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hP a b (hxs a (by simp)) (hys b (by simp))
        · exact ih bs (fun x hx => hxs x (by simp [hx])) (fun y hy => hys y (by simp [hy])) z hz
  have hdc_mem : ∀ {α : Type} (add : α → α → α) (scale : Int → α → α) (z : α) (P : α → Prop)
      (hadd : ∀ x y, P x → P y → P (add x y)) (hscale : ∀ k x, P x → P (scale k x))
      (xs : List α), xs.length ≤ 5 → (∀ x ∈ xs, P x) →
      (∀ y ∈ dcLeftV add scale xs, P y) ∧ (∀ y ∈ dcRightV add scale z xs, P y) := by
    intro α add scale z P hadd hscale xs h5 hxs
    match xs with
    | [] => simp [dcLeftV, dcLeftVGo, dcRightV, dcRightVGo]
    | [a0] =>
      have ha0 := hxs a0 (by simp)
      constructor <;> (intro y hy; simp [dcLeftV, dcLeftVGo, dcRightV, dcRightVGo, List.getLastD] at hy; subst hy; first | exact ha0 | exact hscale _ _ ha0)
    | [a0, a1] =>
      have ha0 := hxs a0 (by simp); have ha1 := hxs a1 (by simp)
      constructor <;> (intro y hy; simp [dcLeftV, dcLeftVGo, dcRightV, dcRightVGo, dcStepV, List.getLastD] at hy; rcases hy with rfl | rfl <;> first | exact hscale _ _ ha0 | exact hscale _ _ ha1 | exact hscale _ _ (hadd _ _ ha0 ha1) | exact hadd _ _ ha0 ha1)
    | [a0, a1, a2] =>
      have ha0 := hxs a0 (by simp); have ha1 := hxs a1 (by simp); have ha2 := hxs a2 (by simp)
      constructor <;> (intro y hy; simp [dcLeftV, dcLeftVGo, dcRightV, dcRightVGo, dcStepV, List.getLastD] at hy; rcases hy with rfl | rfl | rfl <;> repeat first | apply hscale | apply hadd | assumption)
    | [a0, a1, a2, a3] =>
      have ha0 := hxs a0 (by simp); have ha1 := hxs a1 (by simp); have ha2 := hxs a2 (by simp); have ha3 := hxs a3 (by simp)
      constructor <;> (intro y hy; simp [dcLeftV, dcLeftVGo, dcRightV, dcRightVGo, dcStepV, List.getLastD] at hy; rcases hy with rfl | rfl | rfl | rfl <;> repeat first | apply hscale | apply hadd | assumption)
    | [a0, a1, a2, a3, a4] =>
      have ha0 := hxs a0 (by simp); have ha1 := hxs a1 (by simp); have ha2 := hxs a2 (by simp); have ha3 := hxs a3 (by simp); have ha4 := hxs a4 (by simp)
      constructor <;> (intro y hy; simp [dcLeftV, dcLeftVGo, dcRightV, dcRightVGo, dcStepV, List.getLastD] at hy; rcases hy with rfl | rfl | rfl | rfl | rfl <;> repeat first | apply hscale | apply hadd | assumption)
    | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h5; omega
  induction tr with
  | leaf =>
    intro n0 n1 n2 n3 _ _ _ _ T _ hchk t0 t1 t2 t3 h00 h01 h10 h11 h20 h21 h30 h31
    simp only [checkDC4Tree, allNonneg4D, List.all_eq_true, decide_eq_true_eq] at hchk
    exact evalBernV_nonneg h00 h01 fun c hc =>
      evalBernV_nonneg h10 h11 fun p hp =>
        evalBernV_nonneg h20 h21 fun r hr =>
          evalBernV_nonneg h30 h31 fun x hx => by exact_mod_cast hchk c hc p hp r hr x hx
  | split ax l r ihl ihr =>
    intro n0 n1 n2 n3 hn0 hn1 hn2 hn3 T hsh hchk t0 t1 t2 t3 h00 h01 h10 h11 h20 h21 h30 h31
    simp only [checkDC4Tree] at hchk
    split_ifs at hchk with hgt
    · simp only [Bool.and_eq_true] at hchk
      obtain ⟨hl_ok, hr_ok⟩ := hchk
      have hpow_pos : ∀ k : Nat, (0 : ℝ) < (2 : ℝ) ^ k := fun k => by positivity
      -- Shape predicates & algebraic homomorphisms at levels 1, 2, 3
      let P1 : List Int → Prop := fun row => row.length = n3
      let P2 : List (List Int) → Prop := fun pl => pl.length = n2 ∧ ∀ row ∈ pl, P1 row
      let P3 : List (List (List Int)) → Prop := fun cb => cb.length = n1 ∧ ∀ pl ∈ cb, P2 pl
      have hP1_add : ∀ x y, P1 x → P1 y → P1 (add1 x y) := fun x y hx hy => by
        dsimp only [P1, add1]; rw [haddL_len add0 x y (hx.trans hy.symm), hx]
      have hP1_sc : ∀ k x, P1 x → P1 (scale1 k x) := fun k x hx => by simp [P1, scale1, hx]
      have hP2_add : ∀ x y, P2 x → P2 y → P2 (add2 x y) := fun x y hx hy =>
        ⟨by dsimp only [add2]; rw [haddL_len add1 x y (hx.1.trans hy.1.symm), hx.1],
         haddL_mem add1 P1 hP1_add x y hx.2 hy.2⟩
      have hP2_sc : ∀ k x, P2 x → P2 (scale2 k x) := fun k x hx =>
        ⟨by simp [scale2, hx.1], fun row hr => by
          simp only [scale2, List.mem_map] at hr; obtain ⟨row', hr', rfl⟩ := hr
          exact hP1_sc k row' (hx.2 row' hr')⟩
      have hP3_add : ∀ x y, P3 x → P3 y → P3 (add3 x y) := fun x y hx hy =>
        ⟨by dsimp only [add3]; rw [haddL_len add2 x y (hx.1.trans hy.1.symm), hx.1],
         haddL_mem add2 P2 hP2_add x y hx.2 hy.2⟩
      have hP3_sc : ∀ k x, P3 x → P3 (scale3 k x) := fun k x hx =>
        ⟨by simp [scale3, hx.1], fun pl hp => by
          simp only [scale3, List.mem_map] at hp; obtain ⟨pl', hp', rfl⟩ := hp
          exact hP2_sc k pl' (hx.2 pl' hp')⟩
      have hadd1_ev : ∀ x y, P1 x → P1 y → evalBern1 (add1 x y) t3 = evalBern1 x t3 + evalBern1 y t3 :=
        fun x y hx hy => evalBernV_addL_P (P := fun _ => True) (fun a b _ _ => by dsimp only [add0]; push_cast; ring)
          (hx.trans hy.symm) (hx ▸ hn3) (fun _ _ => trivial) (fun _ _ => trivial) t3
      have hsc1_ev : ∀ k x, P1 x → evalBern1 (scale1 k x) t3 = (k : ℝ) * evalBern1 x t3 :=
        fun k x hx => evalBernV_scaleL_P (P := fun _ => True) (fun m a _ => by dsimp only [scale0]; push_cast; ring)
          k x (hx ▸ hn3) (fun _ _ => trivial) t3
      have hadd2_ev : ∀ x y, P2 x → P2 y → evalBern2 (add2 x y) t2 t3 = evalBern2 x t2 t3 + evalBern2 y t2 t3 :=
        fun x y hx hy => evalBernV_addL_P (P := P1) hadd1_ev (hx.1.trans hy.1.symm) (hx.1 ▸ hn2) hx.2 hy.2 t2
      have hsc2_ev : ∀ k x, P2 x → evalBern2 (scale2 k x) t2 t3 = (k : ℝ) * evalBern2 x t2 t3 :=
        fun k x hx => evalBernV_scaleL_P (P := P1) hsc1_ev k x (hx.1 ▸ hn2) hx.2 t2
      have hadd3_ev : ∀ x y, P3 x → P3 y → evalBern3 (add3 x y) t1 t2 t3 = evalBern3 x t1 t2 t3 + evalBern3 y t1 t2 t3 :=
        fun x y hx hy => evalBernV_addL_P (P := P2) hadd2_ev (hx.1.trans hy.1.symm) (hx.1 ▸ hn1) hx.2 hy.2 t1
      have hsc3_ev : ∀ k x, P3 x → evalBern3 (scale3 k x) t1 t2 t3 = (k : ℝ) * evalBern3 x t1 t2 t3 :=
        fun k x hx => evalBernV_scaleL_P (P := P2) hsc2_ev k x (hx.1 ▸ hn1) hx.2 t1
      match ax with
      | 0 =>
        have hmem := hdc_mem add3 scale3 [] P3 hP3_add hP3_sc T (hsh.1 ▸ hn0) hsh.2
        have hshL : HasShape4 n0 n1 n2 n3 (dcSplit4D 0 T).1 :=
          ⟨by simpa [dcSplit4D, hsh.1] using dcLeftV_length add3 scale3 T (hsh.1 ▸ hn0), hmem.1⟩
        have hshR : HasShape4 n0 n1 n2 n3 (dcSplit4D 0 T).2 :=
          ⟨by simpa [dcSplit4D, hsh.1] using dcRightV_length add3 scale3 [] T (hsh.1 ▸ hn0), hmem.2⟩
        by_cases hm : t0 ≤ 1 / 2
        · have hge := ihl hn0 hn1 hn2 hn3 _ hshL hl_ok (t0 := 2 * t0) (by linarith) (by linarith) h10 h11 h20 h21 h30 h31
          have hid : evalBern4 (dcSplit4D 0 T).1 (2 * t0) t1 t2 t3 = (2 : ℝ) ^ (T.length - 1) * evalBern4 T t0 t1 t2 t3 :=
            evalBernV_dcLeft_P hP3_add hP3_sc hadd3_ev hsc3_ev T (hsh.1 ▸ hn0) hsh.2 t0
          rw [hid] at hge; exact nonneg_of_mul_nonneg_right hge (hpow_pos _)
        · push Not at hm
          have hge := ihr hn0 hn1 hn2 hn3 _ hshR hr_ok (t0 := 2 * t0 - 1) (by linarith) (by linarith) h10 h11 h20 h21 h30 h31
          have hid : evalBern4 (dcSplit4D 0 T).2 (2 * t0 - 1) t1 t2 t3 = (2 : ℝ) ^ (T.length - 1) * evalBern4 T t0 t1 t2 t3 :=
            evalBernV_dcRight_P hP3_add hP3_sc hadd3_ev hsc3_ev T (hsh.1 ▸ hn0) hsh.2 t0
          rw [hid] at hge; exact nonneg_of_mul_nonneg_right hge (hpow_pos _)
      | 1 =>
        have hshL : HasShape4 n0 n1 n2 n3 (dcSplit4D 1 T).1 := by
          refine ⟨by simp [dcSplit4D, hsh.1], fun c hc => ?_⟩
          simp only [dcSplit4D, List.mem_map] at hc; obtain ⟨c', hc', rfl⟩ := hc
          have hcsh := hsh.2 c' hc'
          exact ⟨by simpa [hcsh.1] using dcLeftV_length add2 scale2 c' (hcsh.1 ▸ hn1),
                 (hdc_mem add2 scale2 [] P2 hP2_add hP2_sc c' (hcsh.1 ▸ hn1) hcsh.2).1⟩
        have hshR : HasShape4 n0 n1 n2 n3 (dcSplit4D 1 T).2 := by
          refine ⟨by simp [dcSplit4D, hsh.1], fun c hc => ?_⟩
          simp only [dcSplit4D, List.mem_map] at hc; obtain ⟨c', hc', rfl⟩ := hc
          have hcsh := hsh.2 c' hc'
          exact ⟨by simpa [hcsh.1] using dcRightV_length add2 scale2 [] c' (hcsh.1 ▸ hn1),
                 (hdc_mem add2 scale2 [] P2 hP2_add hP2_sc c' (hcsh.1 ▸ hn1) hcsh.2).2⟩
        by_cases hm : t1 ≤ 1 / 2
        · have hge := ihl hn0 hn1 hn2 hn3 _ hshL hl_ok h00 h01 (t1 := 2 * t1) (by linarith) (by linarith) h20 h21 h30 h31
          have hid : evalBern4 (dcSplit4D 1 T).1 t0 (2 * t1) t2 t3 = (2 : ℝ) ^ (n1 - 1) * evalBern4 T t0 t1 t2 t3 := by
            dsimp only [evalBern4]
            rw [show (dcSplit4D 1 T).1 = T.map (dcLeftV add2 scale2) from rfl]
            rw [evalBernV_map (g := fun c => (2 : ℝ) ^ (n1 - 1) * evalBern3 c t1 t2 t3) (fun c hc => by
              have hcsh := hsh.2 c hc
              simpa [evalBern3, hcsh.1] using evalBernV_dcLeft_P (ev := fun pl => evalBern2 pl t2 t3)
                hP2_add hP2_sc hadd2_ev hsc2_ev c (hcsh.1 ▸ hn1) hcsh.2 t1)]
            exact evalBernV_const_mul _ T t0
          rw [hid] at hge; exact nonneg_of_mul_nonneg_right hge (hpow_pos _)
        · push Not at hm
          have hge := ihr hn0 hn1 hn2 hn3 _ hshR hr_ok h00 h01 (t1 := 2 * t1 - 1) (by linarith) (by linarith) h20 h21 h30 h31
          have hid : evalBern4 (dcSplit4D 1 T).2 t0 (2 * t1 - 1) t2 t3 = (2 : ℝ) ^ (n1 - 1) * evalBern4 T t0 t1 t2 t3 := by
            dsimp only [evalBern4]
            rw [show (dcSplit4D 1 T).2 = T.map (dcRightV add2 scale2 []) from rfl]
            rw [evalBernV_map (g := fun c => (2 : ℝ) ^ (n1 - 1) * evalBern3 c t1 t2 t3) (fun c hc => by
              have hcsh := hsh.2 c hc
              simpa [evalBern3, hcsh.1] using evalBernV_dcRight_P (ev := fun pl => evalBern2 pl t2 t3)
                hP2_add hP2_sc hadd2_ev hsc2_ev c (hcsh.1 ▸ hn1) hcsh.2 t1)]
            exact evalBernV_const_mul _ T t0
          rw [hid] at hge; exact nonneg_of_mul_nonneg_right hge (hpow_pos _)
      | 2 =>
        have hshL : HasShape4 n0 n1 n2 n3 (dcSplit4D 2 T).1 := by
          refine ⟨by simp [dcSplit4D, hsh.1], fun c hc => ?_⟩
          simp only [dcSplit4D, List.mem_map] at hc; obtain ⟨c', hc', rfl⟩ := hc
          have hcsh := hsh.2 c' hc'
          refine ⟨by simp [hcsh.1], fun pl hp => ?_⟩
          simp only [List.mem_map] at hp; obtain ⟨pl', hp', rfl⟩ := hp
          have hpsh := hcsh.2 pl' hp'
          exact ⟨by simpa [hpsh.1] using dcLeftV_length add1 scale1 pl' (hpsh.1 ▸ hn2),
                 (hdc_mem add1 scale1 [] P1 hP1_add hP1_sc pl' (hpsh.1 ▸ hn2) hpsh.2).1⟩
        have hshR : HasShape4 n0 n1 n2 n3 (dcSplit4D 2 T).2 := by
          refine ⟨by simp [dcSplit4D, hsh.1], fun c hc => ?_⟩
          simp only [dcSplit4D, List.mem_map] at hc; obtain ⟨c', hc', rfl⟩ := hc
          have hcsh := hsh.2 c' hc'
          refine ⟨by simp [hcsh.1], fun pl hp => ?_⟩
          simp only [List.mem_map] at hp; obtain ⟨pl', hp', rfl⟩ := hp
          have hpsh := hcsh.2 pl' hp'
          exact ⟨by simpa [hpsh.1] using dcRightV_length add1 scale1 [] pl' (hpsh.1 ▸ hn2),
                 (hdc_mem add1 scale1 [] P1 hP1_add hP1_sc pl' (hpsh.1 ▸ hn2) hpsh.2).2⟩
        by_cases hm : t2 ≤ 1 / 2
        · have hge := ihl hn0 hn1 hn2 hn3 _ hshL hl_ok h00 h01 h10 h11 (t2 := 2 * t2) (by linarith) (by linarith) h30 h31
          have hid : evalBern4 (dcSplit4D 2 T).1 t0 t1 (2 * t2) t3 = (2 : ℝ) ^ (n2 - 1) * evalBern4 T t0 t1 t2 t3 := by
            dsimp only [evalBern4]
            rw [show (dcSplit4D 2 T).1 = T.map (fun c => c.map (dcLeftV add1 scale1)) from rfl]
            rw [evalBernV_map (g := fun c => (2 : ℝ) ^ (n2 - 1) * evalBern3 c t1 t2 t3) (fun c hc => by
              have hcsh := hsh.2 c hc
              dsimp only [evalBern3]
              rw [evalBernV_map (g := fun pl => (2 : ℝ) ^ (n2 - 1) * evalBern2 pl t2 t3) (fun pl hp => by
                have hpsh := hcsh.2 pl hp
                simpa [evalBern2, hpsh.1] using evalBernV_dcLeft_P (ev := fun row => evalBern1 row t3)
                  hP1_add hP1_sc hadd1_ev hsc1_ev pl (hpsh.1 ▸ hn2) hpsh.2 t2)]
              exact evalBernV_const_mul _ c t1)]
            exact evalBernV_const_mul _ T t0
          rw [hid] at hge; exact nonneg_of_mul_nonneg_right hge (hpow_pos _)
        · push Not at hm
          have hge := ihr hn0 hn1 hn2 hn3 _ hshR hr_ok h00 h01 h10 h11 (t2 := 2 * t2 - 1) (by linarith) (by linarith) h30 h31
          have hid : evalBern4 (dcSplit4D 2 T).2 t0 t1 (2 * t2 - 1) t3 = (2 : ℝ) ^ (n2 - 1) * evalBern4 T t0 t1 t2 t3 := by
            dsimp only [evalBern4]
            rw [show (dcSplit4D 2 T).2 = T.map (fun c => c.map (dcRightV add1 scale1 [])) from rfl]
            rw [evalBernV_map (g := fun c => (2 : ℝ) ^ (n2 - 1) * evalBern3 c t1 t2 t3) (fun c hc => by
              have hcsh := hsh.2 c hc
              dsimp only [evalBern3]
              rw [evalBernV_map (g := fun pl => (2 : ℝ) ^ (n2 - 1) * evalBern2 pl t2 t3) (fun pl hp => by
                have hpsh := hcsh.2 pl hp
                simpa [evalBern2, hpsh.1] using evalBernV_dcRight_P (ev := fun row => evalBern1 row t3)
                  hP1_add hP1_sc hadd1_ev hsc1_ev pl (hpsh.1 ▸ hn2) hpsh.2 t2)]
              exact evalBernV_const_mul _ c t1)]
            exact evalBernV_const_mul _ T t0
          rw [hid] at hge; exact nonneg_of_mul_nonneg_right hge (hpow_pos _)
      | 3 =>
        have hshL : HasShape4 n0 n1 n2 n3 (dcSplit4D 3 T).1 := by
          refine ⟨by simp [dcSplit4D, hsh.1], fun c hc => ?_⟩
          simp only [dcSplit4D, List.mem_map] at hc; obtain ⟨c', hc', rfl⟩ := hc
          have hcsh := hsh.2 c' hc'
          refine ⟨by simp [hcsh.1], fun pl hp => ?_⟩
          simp only [List.mem_map] at hp; obtain ⟨pl', hp', rfl⟩ := hp
          have hpsh := hcsh.2 pl' hp'
          refine ⟨by simp [hpsh.1], fun row hr => ?_⟩
          simp only [List.mem_map] at hr; obtain ⟨row', hr', rfl⟩ := hr
          have hrsh := hpsh.2 row' hr'
          simpa [hrsh] using dcLeftV_length add0 scale0 row' (hrsh ▸ hn3)
        have hshR : HasShape4 n0 n1 n2 n3 (dcSplit4D 3 T).2 := by
          refine ⟨by simp [dcSplit4D, hsh.1], fun c hc => ?_⟩
          simp only [dcSplit4D, List.mem_map] at hc; obtain ⟨c', hc', rfl⟩ := hc
          have hcsh := hsh.2 c' hc'
          refine ⟨by simp [hcsh.1], fun pl hp => ?_⟩
          simp only [List.mem_map] at hp; obtain ⟨pl', hp', rfl⟩ := hp
          have hpsh := hcsh.2 pl' hp'
          refine ⟨by simp [hpsh.1], fun row hr => ?_⟩
          simp only [List.mem_map] at hr; obtain ⟨row', hr', rfl⟩ := hr
          have hrsh := hpsh.2 row' hr'
          simpa [hrsh] using dcRightV_length add0 scale0 0 row' (hrsh ▸ hn3)
        by_cases hm : t3 ≤ 1 / 2
        · have hge := ihl hn0 hn1 hn2 hn3 _ hshL hl_ok h00 h01 h10 h11 h20 h21 (t3 := 2 * t3) (by linarith) (by linarith)
          have hid : evalBern4 (dcSplit4D 3 T).1 t0 t1 t2 (2 * t3) = (2 : ℝ) ^ (n3 - 1) * evalBern4 T t0 t1 t2 t3 := by
            dsimp only [evalBern4]
            rw [show (dcSplit4D 3 T).1 = T.map (fun c => c.map (fun pl => pl.map (dcLeftV add0 scale0))) from rfl]
            rw [evalBernV_map (g := fun c => (2 : ℝ) ^ (n3 - 1) * evalBern3 c t1 t2 t3) (fun c hc => by
              have hcsh := hsh.2 c hc
              dsimp only [evalBern3]
              rw [evalBernV_map (g := fun pl => (2 : ℝ) ^ (n3 - 1) * evalBern2 pl t2 t3) (fun pl hp => by
                have hpsh := hcsh.2 pl hp
                dsimp only [evalBern2]
                rw [evalBernV_map (g := fun row => (2 : ℝ) ^ (n3 - 1) * evalBern1 row t3) (fun row hr => by
                  have hrsh := hpsh.2 row hr
                  simpa [evalBern1, hrsh] using evalBernV_dcLeft_P (ev := fun x : Int => (x : ℝ)) (P := fun _ => True)
                    (fun _ _ _ _ => trivial) (fun _ _ _ => trivial)
                    (fun a b _ _ => by dsimp only [add0]; push_cast; ring)
                    (fun k a _ => by dsimp only [scale0]; push_cast; ring)
                    row (hrsh ▸ hn3) (fun _ _ => trivial) t3)]
                exact evalBernV_const_mul _ pl t2)]
              exact evalBernV_const_mul _ c t1)]
            exact evalBernV_const_mul _ T t0
          rw [hid] at hge; exact nonneg_of_mul_nonneg_right hge (hpow_pos _)
        · push Not at hm
          have hge := ihr hn0 hn1 hn2 hn3 _ hshR hr_ok h00 h01 h10 h11 h20 h21 (t3 := 2 * t3 - 1) (by linarith) (by linarith)
          have hid : evalBern4 (dcSplit4D 3 T).2 t0 t1 t2 (2 * t3 - 1) = (2 : ℝ) ^ (n3 - 1) * evalBern4 T t0 t1 t2 t3 := by
            dsimp only [evalBern4]
            rw [show (dcSplit4D 3 T).2 = T.map (fun c => c.map (fun pl => pl.map (dcRightV add0 scale0 0))) from rfl]
            rw [evalBernV_map (g := fun c => (2 : ℝ) ^ (n3 - 1) * evalBern3 c t1 t2 t3) (fun c hc => by
              have hcsh := hsh.2 c hc
              dsimp only [evalBern3]
              rw [evalBernV_map (g := fun pl => (2 : ℝ) ^ (n3 - 1) * evalBern2 pl t2 t3) (fun pl hp => by
                have hpsh := hcsh.2 pl hp
                dsimp only [evalBern2]
                rw [evalBernV_map (g := fun row => (2 : ℝ) ^ (n3 - 1) * evalBern1 row t3) (fun row hr => by
                  have hrsh := hpsh.2 row hr
                  simpa [evalBern1, hrsh] using evalBernV_dcRight_P (ev := fun x : Int => (x : ℝ)) (P := fun _ => True)
                    (fun _ _ _ _ => trivial) (fun _ _ _ => trivial)
                    (fun a b _ _ => by dsimp only [add0]; push_cast; ring)
                    (fun k a _ => by dsimp only [scale0]; push_cast; ring)
                    row (hrsh ▸ hn3) (fun _ _ => trivial) t3)]
                exact evalBernV_const_mul _ pl t2)]
              exact evalBernV_const_mul _ c t1)]
            exact evalBernV_const_mul _ T t0
          rw [hid] at hge; exact nonneg_of_mul_nonneg_right hge (hpow_pos _)
      | _ + 4 => omega

/-! ### Part 4c (cont.): Pure-Kernel Bernstein-to-Sparse-Power Bridge & All 22 Pieces -/

/-- 1D power-basis evaluation for lists of length `≤ 5`. -/
def evalPowerV {α : Type} (ev : α → ℝ) (c : List α) (t : ℝ) : ℝ :=
  match c with
  | [] => 0
  | [c0] => ev c0
  | [c0, c1] => ev c0 + t * ev c1
  | [c0, c1, c2] => ev c0 + t * ev c1 + t ^ 2 * ev c2
  | [c0, c1, c2, c3] => ev c0 + t * ev c1 + t ^ 2 * ev c2 + t ^ 3 * ev c3
  | [c0, c1, c2, c3, c4] => ev c0 + t * ev c1 + t ^ 2 * ev c2 + t ^ 3 * ev c3 + t ^ 4 * ev c4
  | _ => 0

def evalPower1 (r : List Int) (t3 : ℝ) : ℝ := evalPowerV (fun x : Int => (x : ℝ)) r t3
def evalPower2 (p : List (List Int)) (t2 t3 : ℝ) : ℝ := evalPowerV (fun r => evalPower1 r t3) p t2
def evalPower3 (c : List (List (List Int))) (t1 t2 t3 : ℝ) : ℝ := evalPowerV (fun p => evalPower2 p t2 t3) c t1
def evalPower4 (P : List (List (List (List Int)))) (t0 t1 t2 t3 : ℝ) : ℝ :=
  evalPowerV (fun c => evalPower3 c t1 t2 t3) P t0

/-- Recursive Horner/shifted power evaluation `∑_i t^(k + i) * ev xs[i]`. -/
def evalPolyFrom {α : Type} (ev : α → ℝ) (k : Nat) (xs : List α) (t : ℝ) : ℝ :=
  match xs with
  | [] => 0
  | x :: rest => t ^ k * ev x + evalPolyFrom ev (k + 1) rest t

/-- Evaluate a single 4-variable integer monomial `c * t0^e0 * t1^e1 * t2^e2 * t3^e3`. -/
def evalMono4 (m : Mono4) (t0 t1 t2 t3 : ℝ) : ℝ :=
  (m.c : ℝ) * t0 ^ m.e0 * t1 ^ m.e1 * t2 ^ m.e2 * t3 ^ m.e3

/-- Evaluate a sparse list of 4-variable integer monomials. -/
def evalSparse4 (ms : List Mono4) (t0 t1 t2 t3 : ℝ) : ℝ :=
  match ms with
  | [] => 0
  | m :: rest => evalMono4 m t0 t1 t2 t3 + evalSparse4 rest t0 t1 t2 t3

lemma evalSparse4_append (l1 l2 : List Mono4) (t0 t1 t2 t3 : ℝ) :
    evalSparse4 (l1 ++ l2) t0 t1 t2 t3 = evalSparse4 l1 t0 t1 t2 t3 + evalSparse4 l2 t0 t1 t2 t3 := by
  induction l1 with
  | nil => simp [evalSparse4]
  | cons m rest ih => simp [evalSparse4, ih]; ring

lemma evalPolyFrom_congr {α : Type} {f g : α → ℝ} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) (k : Nat) (t : ℝ) :
    evalPolyFrom f k xs t = evalPolyFrom g k xs t := by
  induction xs generalizing k with
  | nil => rfl
  | cons x rest ih =>
    simp only [evalPolyFrom, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

lemma evalPolyFrom_eq_evalPowerV {α : Type} (ev : α → ℝ) (xs : List α) (h5 : xs.length ≤ 5) (t : ℝ) :
    evalPolyFrom ev 0 xs t = evalPowerV ev xs t := by
  match xs with
  | [] => simp [evalPolyFrom, evalPowerV]
  | [c0] => simp [evalPolyFrom, evalPowerV]
  | [c0, c1] => simp [evalPolyFrom, evalPowerV]
  | [c0, c1, c2] => simp [evalPolyFrom, evalPowerV]; ring
  | [c0, c1, c2, c3] => simp [evalPolyFrom, evalPowerV]; ring
  | [c0, c1, c2, c3, c4] => simp [evalPolyFrom, evalPowerV]; ring
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h5; omega

lemma evalSparse4_toSparse1 (i0 i1 i2 k : Nat) (r : List Int) (t0 t1 t2 t3 : ℝ) :
    evalSparse4 (toSparse1 i0 i1 i2 k r) t0 t1 t2 t3 =
    t0 ^ i0 * t1 ^ i1 * t2 ^ i2 * evalPolyFrom (fun x : Int => (x : ℝ)) k r t3 := by
  induction r generalizing k with
  | nil => simp [toSparse1, evalSparse4, evalPolyFrom]
  | cons x rest ih =>
    simp only [toSparse1]
    split_ifs with hx
    · simp only [beq_iff_eq] at hx; subst hx
      rw [ih (k + 1)]; simp [evalPolyFrom]
    · simp only [evalSparse4, evalMono4, ih (k + 1), evalPolyFrom]; ring

lemma evalSparse4_toSparse2 (i0 i1 k : Nat) (p : List (List Int)) (t0 t1 t2 t3 : ℝ) :
    evalSparse4 (toSparse2 i0 i1 k p) t0 t1 t2 t3 =
    t0 ^ i0 * t1 ^ i1 * evalPolyFrom (fun r => evalPolyFrom (fun x : Int => (x : ℝ)) 0 r t3) k p t2 := by
  induction p generalizing k with
  | nil => simp [toSparse2, evalSparse4, evalPolyFrom]
  | cons r rest ih =>
    simp only [toSparse2, evalSparse4_append, evalSparse4_toSparse1, ih (k + 1), evalPolyFrom]; ring

lemma evalSparse4_toSparse3 (i0 k : Nat) (c : List (List (List Int))) (t0 t1 t2 t3 : ℝ) :
    evalSparse4 (toSparse3 i0 k c) t0 t1 t2 t3 =
    t0 ^ i0 * evalPolyFrom (fun p => evalPolyFrom (fun r => evalPolyFrom (fun x : Int => (x : ℝ)) 0 r t3) 0 p t2) k c t1 := by
  induction c generalizing k with
  | nil => simp [toSparse3, evalSparse4, evalPolyFrom]
  | cons p rest ih =>
    simp only [toSparse3, evalSparse4_append, evalSparse4_toSparse2, ih (k + 1), evalPolyFrom]; ring

lemma evalSparse4_toSparse4Go (k : Nat) (P : List (List (List (List Int)))) (t0 t1 t2 t3 : ℝ) :
    evalSparse4 (toSparse4Go k P) t0 t1 t2 t3 =
    evalPolyFrom (fun c => evalPolyFrom (fun p => evalPolyFrom (fun r => evalPolyFrom (fun x : Int => (x : ℝ)) 0 r t3) 0 p t2) 0 c t1) k P t0 := by
  induction P generalizing k with
  | nil => simp [toSparse4Go, evalSparse4, evalPolyFrom]
  | cons c rest ih =>
    simp only [toSparse4Go, evalSparse4_append, evalSparse4_toSparse3, ih (k + 1), evalPolyFrom]

lemma evalSparse4_toSparse4 {n0 n1 n2 n3 : Nat}
    (hn0 : n0 ≤ 5) (hn1 : n1 ≤ 5) (hn2 : n2 ≤ 5) (hn3 : n3 ≤ 5)
    {P : List (List (List (List Int)))} (hsh : HasShape4 n0 n1 n2 n3 P) (t0 t1 t2 t3 : ℝ) :
    evalSparse4 (toSparse4 P) t0 t1 t2 t3 = evalPower4 P t0 t1 t2 t3 := by
  unfold toSparse4 evalPower4
  rw [evalSparse4_toSparse4Go]
  rw [evalPolyFrom_congr (g := fun c => evalPower3 c t1 t2 t3) (fun c hc => by
    have hcsh := hsh.2 c hc
    rw [evalPolyFrom_congr (g := fun p => evalPower2 p t2 t3) (fun p hp => by
      have hpsh := hcsh.2 p hp
      rw [evalPolyFrom_congr (g := fun r => evalPower1 r t3) (fun r hr => by
        have hrsh := hpsh.2 r hr
        exact evalPolyFrom_eq_evalPowerV _ r (hrsh ▸ hn3) t3)]
      exact evalPolyFrom_eq_evalPowerV _ p (hpsh.1 ▸ hn2) t2)]
    exact evalPolyFrom_eq_evalPowerV _ c (hcsh.1 ▸ hn1) t1)]
  exact evalPolyFrom_eq_evalPowerV _ P (hsh.1 ▸ hn0) t0

lemma evalPowerV_map {α β : Type} {ev : β → ℝ} {f : α → β} {g : α → ℝ}
    {xs : List α} (h : ∀ x ∈ xs, ev (f x) = g x) (t : ℝ) :
    evalPowerV ev (xs.map f) t = evalPowerV g xs t := by
  match xs with
  | [] => simp [evalPowerV]
  | [a0] => simp [evalPowerV, h a0 (by simp)]
  | [a0, a1] => simp [evalPowerV, h a0 (by simp), h a1 (by simp)]
  | [a0, a1, a2] => simp [evalPowerV, h a0 (by simp), h a1 (by simp), h a2 (by simp)]
  | [a0, a1, a2, a3] => simp [evalPowerV, h a0 (by simp), h a1 (by simp), h a2 (by simp), h a3 (by simp)]
  | [a0, a1, a2, a3, a4] =>
    simp [evalPowerV, h a0 (by simp), h a1 (by simp), h a2 (by simp), h a3 (by simp), h a4 (by simp)]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [evalPowerV]

lemma evalPowerV_bernToPowerV_P {α : Type} {ev : α → ℝ} {add : α → α → α} {scale : Int → α → α} {P : α → Prop}
    (hP_add : ∀ x y, P x → P y → P (add x y))
    (hP_scale : ∀ k x, P x → P (scale k x))
    (hadd : ∀ x y, P x → P y → ev (add x y) = ev x + ev y)
    (hscale : ∀ k x, P x → ev (scale k x) = (k : ℝ) * ev x)
    (b : List α) (hb : b.length ≤ 5) (hPb : ∀ x ∈ b, P x) (t : ℝ) :
    evalPowerV ev (bernToPowerV add scale b) t = evalBernV ev b t := by
  match b with
  | [] => simp [bernToPowerV, evalPowerV, evalBernV]
  | [b0] => simp [bernToPowerV, evalPowerV, evalBernV]
  | [b0, b1] =>
    have h0 := hPb b0 (by simp); have h1 := hPb b1 (by simp)
    simp only [bernToPowerV, evalPowerV, evalBernV]
    repeat first | rw [hscale] | rw [hadd]
    · push_cast; ring
    all_goals repeat first | assumption | apply hP_scale
  | [b0, b1, b2] =>
    have h0 := hPb b0 (by simp); have h1 := hPb b1 (by simp); have h2 := hPb b2 (by simp)
    simp only [bernToPowerV, evalPowerV, evalBernV]
    repeat first | rw [hscale] | rw [hadd]
    · push_cast; ring
    all_goals repeat first | assumption | apply hP_add | apply hP_scale
  | [b0, b1, b2, b3] =>
    have h0 := hPb b0 (by simp); have h1 := hPb b1 (by simp)
    have h2 := hPb b2 (by simp); have h3 := hPb b3 (by simp)
    simp only [bernToPowerV, evalPowerV, evalBernV]
    repeat first | rw [hscale] | rw [hadd]
    · push_cast; ring
    all_goals repeat first | assumption | apply hP_add | apply hP_scale
  | [b0, b1, b2, b3, b4] =>
    have h0 := hPb b0 (by simp); have h1 := hPb b1 (by simp)
    have h2 := hPb b2 (by simp); have h3 := hPb b3 (by simp); have h4 := hPb b4 (by simp)
    simp only [bernToPowerV, evalPowerV, evalBernV]
    repeat first | rw [hscale] | rw [hadd]
    · push_cast; ring
    all_goals repeat first | assumption | apply hP_add | apply hP_scale
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hb; omega

lemma bernToPowerV_len_mem {α : Type} {add : α → α → α} {scale : Int → α → α} {P : α → Prop}
    (hP_add : ∀ x y, P x → P y → P (add x y))
    (hP_scale : ∀ k x, P x → P (scale k x))
    (b : List α) (hb : b.length ≤ 5) (hPb : ∀ x ∈ b, P x) :
    (bernToPowerV add scale b).length = b.length ∧ ∀ y ∈ bernToPowerV add scale b, P y := by
  match b with
  | [] => simp [bernToPowerV]
  | [a0] =>
    have ha0 := hPb a0 (by simp)
    exact ⟨rfl, fun y hy => by simp [bernToPowerV] at hy; subst hy; exact ha0⟩
  | [a0, a1] =>
    have ha0 := hPb a0 (by simp); have ha1 := hPb a1 (by simp)
    refine ⟨rfl, fun y hy => ?_⟩
    simp only [bernToPowerV, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> repeat first | apply hP_add | apply hP_scale | assumption
  | [a0, a1, a2] =>
    have ha0 := hPb a0 (by simp); have ha1 := hPb a1 (by simp); have ha2 := hPb a2 (by simp)
    refine ⟨rfl, fun y hy => ?_⟩
    simp only [bernToPowerV, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> repeat first | apply hP_add | apply hP_scale | assumption
  | [a0, a1, a2, a3] =>
    have ha0 := hPb a0 (by simp); have ha1 := hPb a1 (by simp)
    have ha2 := hPb a2 (by simp); have ha3 := hPb a3 (by simp)
    refine ⟨rfl, fun y hy => ?_⟩
    simp only [bernToPowerV, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> repeat first | apply hP_add | apply hP_scale | assumption
  | [a0, a1, a2, a3, a4] =>
    have ha0 := hPb a0 (by simp); have ha1 := hPb a1 (by simp)
    have ha2 := hPb a2 (by simp); have ha3 := hPb a3 (by simp); have ha4 := hPb a4 (by simp)
    refine ⟨rfl, fun y hy => ?_⟩
    simp only [bernToPowerV, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> repeat first | apply hP_add | apply hP_scale | assumption
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hb; omega

lemma hasShape4_of_bool {n0 n1 n2 n3 : Nat} {T : List (List (List (List Int)))}
    (h : hasShape4Bool n0 n1 n2 n3 T = true) : HasShape4 n0 n1 n2 n3 T := by
  simp only [hasShape4Bool, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1, fun c hc => ?_⟩
  have h1 := h.2 c hc
  refine ⟨h1.1, fun p hp => ?_⟩
  have h2 := h1.2 p hp
  exact ⟨h2.1, fun r hr => h2.2 r hr⟩

lemma evalPower4_bernToPower4D {n0 n1 n2 n3 : Nat}
    (hn0 : n0 ≤ 5) (hn1 : n1 ≤ 5) (hn2 : n2 ≤ 5) (hn3 : n3 ≤ 5)
    {T : List (List (List (List Int)))} (hsh : HasShape4 n0 n1 n2 n3 T) (t0 t1 t2 t3 : ℝ) :
    HasShape4 n0 n1 n2 n3 (bernToPower4D T) ∧
    evalPower4 (bernToPower4D T) t0 t1 t2 t3 = evalBern4 T t0 t1 t2 t3 := by
  have haddL_len : ∀ {α : Type} (add : α → α → α) (xs ys : List α),
      xs.length = ys.length → (addL add xs ys).length = xs.length := by
    intro α add xs; induction xs with
    | nil => intro ys h; cases ys <;> simp [addL] at h ⊢
    | cons a as ih => intro ys h; cases ys with | nil => simp at h | cons b bs => simp [addL]; exact ih bs (by simpa using h)
  have haddL_mem : ∀ {α : Type} (add : α → α → α) (P : α → Prop)
      (hP : ∀ x y, P x → P y → P (add x y)) (xs ys : List α),
      (∀ x ∈ xs, P x) → (∀ y ∈ ys, P y) → ∀ z ∈ addL add xs ys, P z := by
    intro α add P hP xs; induction xs with
    | nil => intro ys _ _ z hz; simp [addL] at hz
    | cons a as ih =>
      intro ys hxs hys z hz; cases ys with
      | nil => simp [addL] at hz
      | cons b bs =>
        simp only [addL, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hP a b (hxs a (by simp)) (hys b (by simp))
        · exact ih bs (fun x hx => hxs x (by simp [hx])) (fun y hy => hys y (by simp [hy])) z hz
  let P1 : List Int → Prop := fun row => row.length = n3
  let P2 : List (List Int) → Prop := fun pl => pl.length = n2 ∧ ∀ row ∈ pl, P1 row
  let P3 : List (List (List Int)) → Prop := fun cb => cb.length = n1 ∧ ∀ pl ∈ cb, P2 pl
  have hP1_add : ∀ x y, P1 x → P1 y → P1 (add1 x y) := fun x y hx hy => by
    dsimp only [P1, add1]; rw [haddL_len add0 x y (hx.trans hy.symm), hx]
  have hP1_sc : ∀ k x, P1 x → P1 (scale1 k x) := fun k x hx => by simp [P1, scale1, hx]
  have hP2_add : ∀ x y, P2 x → P2 y → P2 (add2 x y) := fun x y hx hy =>
    ⟨by dsimp only [add2]; rw [haddL_len add1 x y (hx.1.trans hy.1.symm), hx.1],
     haddL_mem add1 P1 hP1_add x y hx.2 hy.2⟩
  have hP2_sc : ∀ k x, P2 x → P2 (scale2 k x) := fun k x hx =>
    ⟨by simp [scale2, hx.1], fun row hr => by
      simp only [scale2, List.mem_map] at hr; obtain ⟨row', hr', rfl⟩ := hr
      exact hP1_sc k row' (hx.2 row' hr')⟩
  have hP3_add : ∀ x y, P3 x → P3 y → P3 (add3 x y) := fun x y hx hy =>
    ⟨by dsimp only [add3]; rw [haddL_len add2 x y (hx.1.trans hy.1.symm), hx.1],
     haddL_mem add2 P2 hP2_add x y hx.2 hy.2⟩
  have hP3_sc : ∀ k x, P3 x → P3 (scale3 k x) := fun k x hx =>
    ⟨by simp [scale3, hx.1], fun pl hp => by
      simp only [scale3, List.mem_map] at hp; obtain ⟨pl', hp', rfl⟩ := hp
      exact hP2_sc k pl' (hx.2 pl' hp')⟩
  have hadd1_ev : ∀ x y, P1 x → P1 y → evalBern1 (add1 x y) t3 = evalBern1 x t3 + evalBern1 y t3 :=
    fun x y hx hy => evalBernV_addL_P (P := fun _ => True) (fun a b _ _ => by dsimp only [add0]; push_cast; ring)
      (hx.trans hy.symm) (hx ▸ hn3) (fun _ _ => trivial) (fun _ _ => trivial) t3
  have hsc1_ev : ∀ k x, P1 x → evalBern1 (scale1 k x) t3 = (k : ℝ) * evalBern1 x t3 :=
    fun k x hx => evalBernV_scaleL_P (P := fun _ => True) (fun m a _ => by dsimp only [scale0]; push_cast; ring)
      k x (hx ▸ hn3) (fun _ _ => trivial) t3
  have hadd2_ev : ∀ x y, P2 x → P2 y → evalBern2 (add2 x y) t2 t3 = evalBern2 x t2 t3 + evalBern2 y t2 t3 :=
    fun x y hx hy => evalBernV_addL_P (P := P1) hadd1_ev (hx.1.trans hy.1.symm) (hx.1 ▸ hn2) hx.2 hy.2 t2
  have hsc2_ev : ∀ k x, P2 x → evalBern2 (scale2 k x) t2 t3 = (k : ℝ) * evalBern2 x t2 t3 :=
    fun k x hx => evalBernV_scaleL_P (P := P1) hsc1_ev k x (hx.1 ▸ hn2) hx.2 t2
  have hadd3_ev : ∀ x y, P3 x → P3 y → evalBern3 (add3 x y) t1 t2 t3 = evalBern3 x t1 t2 t3 + evalBern3 y t1 t2 t3 :=
    fun x y hx hy => evalBernV_addL_P (P := P2) hadd2_ev (hx.1.trans hy.1.symm) (hx.1 ▸ hn1) hx.2 hy.2 t1
  have hsc3_ev : ∀ k x, P3 x → evalBern3 (scale3 k x) t1 t2 t3 = (k : ℝ) * evalBern3 x t1 t2 t3 :=
    fun k x hx => evalBernV_scaleL_P (P := P2) hsc2_ev k x (hx.1 ▸ hn1) hx.2 t1
  let T0 := bernToPowerV add3 scale3 T
  have hT0 := bernToPowerV_len_mem hP3_add hP3_sc T (hsh.1 ▸ hn0) hsh.2
  have hsh0 : HasShape4 n0 n1 n2 n3 T0 := ⟨hT0.1.trans hsh.1, hT0.2⟩
  let T1 := T0.map (bernToPowerV add2 scale2)
  have hsh1 : HasShape4 n0 n1 n2 n3 T1 := by
    refine ⟨by simp [T1, hsh0.1], fun c hc => ?_⟩
    simp only [T1, List.mem_map] at hc; obtain ⟨c', hc', rfl⟩ := hc
    have hcsh := hsh0.2 c' hc'
    have hb := bernToPowerV_len_mem hP2_add hP2_sc c' (hcsh.1 ▸ hn1) hcsh.2
    exact ⟨hb.1.trans hcsh.1, hb.2⟩
  let T2 := T1.map (·.map (bernToPowerV add1 scale1))
  have hsh2 : HasShape4 n0 n1 n2 n3 T2 := by
    refine ⟨by simp [T2, hsh1.1], fun c hc => ?_⟩
    simp only [T2, List.mem_map] at hc; obtain ⟨c', hc', rfl⟩ := hc
    have hcsh := hsh1.2 c' hc'
    refine ⟨by simp [hcsh.1], fun p hp => ?_⟩
    simp only [List.mem_map] at hp; obtain ⟨p', hp', rfl⟩ := hp
    have hpsh := hcsh.2 p' hp'
    have hb := bernToPowerV_len_mem hP1_add hP1_sc p' (hpsh.1 ▸ hn2) hpsh.2
    exact ⟨hb.1.trans hpsh.1, hb.2⟩
  have hsh3 : HasShape4 n0 n1 n2 n3 (bernToPower4D T) := by
    unfold bernToPower4D
    change HasShape4 n0 n1 n2 n3 (T2.map (·.map (·.map (bernToPowerV add0 scale0))))
    refine ⟨by simp [hsh2.1], fun c hc => ?_⟩
    simp only [List.mem_map] at hc; obtain ⟨c', hc', rfl⟩ := hc
    have hcsh := hsh2.2 c' hc'
    refine ⟨by simp [hcsh.1], fun p hp => ?_⟩
    simp only [List.mem_map] at hp; obtain ⟨p', hp', rfl⟩ := hp
    have hpsh := hcsh.2 p' hp'
    refine ⟨by simp [hpsh.1], fun r hr => ?_⟩
    simp only [List.mem_map] at hr; obtain ⟨r', hr', rfl⟩ := hr
    have hrsh := hpsh.2 r' hr'
    have hb := bernToPowerV_len_mem (add := add0) (scale := scale0) (P := fun _ => True)
      (fun _ _ _ _ => trivial) (fun _ _ _ => trivial)
      r' (hrsh ▸ hn3) (fun _ _ => trivial)
    exact hb.1.trans hrsh
  refine ⟨hsh3, ?_⟩
  unfold bernToPower4D evalPower4
  change evalPowerV (fun c => evalPower3 c t1 t2 t3) (T2.map (·.map (·.map (bernToPowerV add0 scale0)))) t0 = evalBern4 T t0 t1 t2 t3
  rw [evalPowerV_map (g := fun c => evalPowerV (fun p => evalPowerV (fun r => evalBern1 r t3) p t2) c t1) (fun c hc => by
    have hcsh := hsh2.2 c hc
    unfold evalPower3
    rw [evalPowerV_map (g := fun p => evalPowerV (fun r => evalBern1 r t3) p t2) (fun p hp => by
      have hpsh := hcsh.2 p hp
      unfold evalPower2
      exact evalPowerV_map (g := fun r => evalBern1 r t3) (fun r hr => by
        have hrsh := hpsh.2 r hr
        exact evalPowerV_bernToPowerV_P (P := fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ => trivial)
          (fun a b _ _ => by dsimp only [add0]; push_cast; ring)
          (fun k a _ => by dsimp only [scale0]; push_cast; ring)
          r (hrsh ▸ hn3) (fun _ _ => trivial) t3) t2) t1]) t0]
  change evalPowerV (fun c => evalPowerV (fun p => evalPowerV (fun r => evalBern1 r t3) p t2) c t1)
    (T1.map (·.map (bernToPowerV add1 scale1))) t0 = evalBern4 T t0 t1 t2 t3
  rw [evalPowerV_map (g := fun c => evalPowerV (fun p => evalBern2 p t2 t3) c t1) (fun c hc => by
    have hcsh := hsh1.2 c hc
    exact evalPowerV_map (g := fun p => evalBern2 p t2 t3) (fun p hp => by
      have hpsh := hcsh.2 p hp
      exact evalPowerV_bernToPowerV_P hP1_add hP1_sc hadd1_ev hsc1_ev p (hpsh.1 ▸ hn2) hpsh.2 t2) t1) t0]
  change evalPowerV (fun c => evalPowerV (fun p => evalBern2 p t2 t3) c t1)
    (T0.map (bernToPowerV add2 scale2)) t0 = evalBern4 T t0 t1 t2 t3
  rw [evalPowerV_map (g := fun c => evalBern3 c t1 t2 t3) (fun c hc => by
    have hcsh := hsh0.2 c hc
    exact evalPowerV_bernToPowerV_P hP2_add hP2_sc hadd2_ev hsc2_ev c (hcsh.1 ▸ hn1) hcsh.2 t1) t0]
  exact evalPowerV_bernToPowerV_P hP3_add hP3_sc hadd3_ev hsc3_ev T (hsh.1 ▸ hn0) hsh.2 t0

/-- Master soundness lemma bridging a pure-kernel 4D De Casteljau + sparse-power certificate to `0 ≤ evalSparse4`. -/
theorem cert_sparse_nonneg {n0 n1 n2 n3 : Nat} {T : List (List (List (List Int)))}
    {tr : DC4Tree} {sp : List Mono4}
    (hn0 : n0 ≤ 5) (hn1 : n1 ≤ 5) (hn2 : n2 ≤ 5) (hn3 : n3 ≤ 5)
    (hsh : hasShape4Bool n0 n1 n2 n3 T = true)
    (hpow : toSparse4 (bernToPower4D T) = sp)
    (htr : checkDC4Tree tr T = true)
    {t0 t1 t2 t3 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1)
    (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) (h30 : 0 ≤ t3) (h31 : t3 ≤ 1) :
    0 ≤ evalSparse4 sp t0 t1 t2 t3 := by
  have hshP := hasShape4_of_bool hsh
  have hbern := checkDC4Tree_sound tr hn0 hn1 hn2 hn3 T hshP htr h00 h01 h10 h11 h20 h21 h30 h31
  have ⟨hshPow, hEqPow⟩ := evalPower4_bernToPower4D hn0 hn1 hn2 hn3 hshP t0 t1 t2 t3
  rw [← hpow, evalSparse4_toSparse4 hn0 hn1 hn2 hn3 hshPow, hEqPow]
  exact hbern

private lemma cert_poly_nonneg {n0 n1 n2 n3 : Nat} {T : List (List (List (List Int)))}
    {tr : DC4Tree} {sp : List Mono4} {den : Int} {val t0 t1 t2 t3 : ℝ}
    (hn0 : n0 ≤ 5) (hn1 : n1 ≤ 5) (hn2 : n2 ≤ 5) (hn3 : n3 ≤ 5)
    (hden : (0 : ℝ) < (den : ℝ))
    (hsh : hasShape4Bool n0 n1 n2 n3 T = true)
    (hpow : toSparse4 (bernToPower4D T) = sp)
    (htr : checkDC4Tree tr T = true)
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1)
    (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) (h30 : 0 ≤ t3) (h31 : t3 ≤ 1)
    (heq : (den : ℝ) * val = evalSparse4 sp t0 t1 t2 t3) :
    0 ≤ val := by
  have hpos := cert_sparse_nonneg hn0 hn1 hn2 hn3 hsh hpow htr h00 h01 h10 h11 h20 h21 h30 h31
  rw [← heq] at hpos
  exact nonneg_of_mul_nonneg_right hpos hden

/-! #### Lower-bound polynomials & 22 certified positivity lemmas for Part 4 -/

def polyPB (u v h g : ℝ) : ℝ :=
  (11 / 200 : ℝ) * (u - (g + h / 2)) ^ 2 + (11 / 400 : ℝ) * (v - h) ^ 2 -
  (3 / 4 : ℝ) * u * v ^ 2 + (1 / 2 : ℝ) * (u ^ 2 + (1 / 2 : ℝ) * v ^ 2) ^ 2

def polyPB34 (u v h g : ℝ) : ℝ :=
  let ws := u + (26 / 25 : ℝ) * (h + g)
  (11 / 200 : ℝ) * (u - (g + h / 2)) ^ 2 + (11 / 400 : ℝ) * (v - h) ^ 2 -
  (3 / 4 : ℝ) * u * (v ^ 2 - ws ^ 2) + (1 / 2 : ℝ) * (u ^ 2 + (1 / 2 : ℝ) * v ^ 2 + (1 / 2 : ℝ) * ws ^ 2) ^ 2

def polyPA_sub (s w U d3 : ℝ) : ℝ :=
  (11 / 200 : ℝ) * (s + U) ^ 2 + (11 / 400 : ℝ) * (w - d3) ^ 2 -
  (3 / 4 : ℝ) * s * w ^ 2 + (1 / 2 : ℝ) * (s ^ 2 + (1 / 2 : ℝ) * w ^ 2) ^ 2

def polyPA_s12 (s w U d3 : ℝ) : ℝ :=
  (11 / 200 : ℝ) * (s + U) ^ 2 + (11 / 400 : ℝ) * (w - d3) ^ 2 -
  (3 / 4 : ℝ) * s * (w ^ 2 - s ^ 2) + (1 / 2 : ℝ) * ((3 / 2 : ℝ) * s ^ 2 + (1 / 2 : ℝ) * w ^ 2) ^ 2

def polyPA_s12_bigw (s w U : ℝ) : ℝ :=
  (11 / 200 : ℝ) * (s + U) ^ 2 + (11 / 400 : ℝ) * ((w - 2 * U) ^ 2 + s ^ 2) -
  (3 / 4 : ℝ) * s * (w ^ 2 - s ^ 2) + (1 / 2 : ℝ) * ((3 / 2 : ℝ) * s ^ 2 + (1 / 2 : ℝ) * w ^ 2) ^ 2

def polyPA_s12_hi (s w U : ℝ) : ℝ :=
  (11 / 200 : ℝ) * (s + U) ^ 2 + (11 / 800 : ℝ) * (w + s - 2 * U) ^ 2 -
  (3 / 4 : ℝ) * s * (w ^ 2 - s ^ 2) + (1 / 2 : ℝ) * ((3 / 2 : ℝ) * s ^ 2 + (1 / 2 : ℝ) * w ^ 2) ^ 2

private lemma piece_B_S1_nonneg {t0 t1 t2 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1) (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) :
    let h := (9 / 25 : ℝ) * t0
    let g := (9 / 50 : ℝ) * (1 - t0) * t1
    let q1 := (11 / 25 : ℝ) * g
    let q2 := (1 / 120 - q1) + (9 / 100 - (1 / 120 - q1)) * t2
    0 ≤ polyPB (q1 + q2) (q1 - q2) h g := by
  refine cert_poly_nonneg (den := den_B_S1) (by decide) (by decide) (by decide) (by decide) (by unfold den_B_S1; norm_num)
    ok_shape_B_S1 ok_pow_B_S1 ok_bern_B_S1 h00 h01 h10 h11 h20 h21 le_rfl (by norm_num) ?_
  simp only [den_B_S1, sparse_B_S1, evalSparse4, evalMono4, polyPB, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

set_option maxHeartbeats 1200000 in
private lemma piece_B_Int_1a_nonneg {t0 t1 t2 t3 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1)
    (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) (h30 : 0 ≤ t3) (h31 : t3 ≤ 1) :
    let h := (5 / 312 : ℝ) + (9 / 52 - 5 / 312) * t0 + (0 - 9 / 52) * t0 * t1
    let g := (0 : ℝ) + (0 - 0) * t0 + (9 / 52 - 0) * t0 * t1
    let qa := (13 / 25 : ℝ) * (h + g)
    let sg := (11 / 25 : ℝ) * g + qa - 1 / 120
    let q1 := (11 / 25 : ℝ) * g - sg * t2
    let q2 := qa - sg * (1 - t2) * t3
    0 ≤ polyPB (q1 + q2) (q1 - q2) h g := by
  refine cert_poly_nonneg (den := den_B_Int_1a) (by decide) (by decide) (by decide) (by decide) (by unfold den_B_Int_1a; norm_num)
    ok_shape_B_Int_1a ok_pow_B_Int_1a ok_bern_B_Int_1a h00 h01 h10 h11 h20 h21 h30 h31 ?_
  simp only [den_B_Int_1a, sparse_B_Int_1a, evalSparse4, evalMono4, polyPB, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

set_option maxHeartbeats 1200000 in
private lemma piece_B_Int_1b_nonneg {t0 t1 t2 t3 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1)
    (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) (h30 : 0 ≤ t3) (h31 : t3 ≤ 1) :
    let h := (5 / 312 : ℝ) + (0 - 5 / 312) * t0 + (0 - 0) * t0 * t1
    let g := (0 : ℝ) + (9 / 52 - 0) * t0 + (5 / 576 - 9 / 52) * t0 * t1
    let qa := (13 / 25 : ℝ) * (h + g)
    let sg := (11 / 25 : ℝ) * g + qa - 1 / 120
    let q1 := (11 / 25 : ℝ) * g - sg * t2
    let q2 := qa - sg * (1 - t2) * t3
    0 ≤ polyPB (q1 + q2) (q1 - q2) h g := by
  refine cert_poly_nonneg (den := den_B_Int_1b) (by decide) (by decide) (by decide) (by decide) (by unfold den_B_Int_1b; norm_num)
    ok_shape_B_Int_1b ok_pow_B_Int_1b ok_bern_B_Int_1b h00 h01 h10 h11 h20 h21 h30 h31 ?_
  simp only [den_B_Int_1b, sparse_B_Int_1b, evalSparse4, evalMono4, polyPB, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

set_option maxHeartbeats 1200000 in
private lemma piece_B_Int_2a_nonneg {t0 t1 t2 t3 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1)
    (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) (h30 : 0 ≤ t3) (h31 : t3 ≤ 1) :
    let h := (9 / 52 : ℝ) + (9 / 25 - 9 / 52) * t0 + (0 - 9 / 25) * t0 * t1
    let g := (0 : ℝ) + (0 - 0) * t0 + (9 / 50 - 0) * t0 * t1
    let sg := (11 / 25 : ℝ) * g + 9 / 100 - 1 / 120
    let q1 := (11 / 25 : ℝ) * g - sg * t2
    let q2 := (9 / 100 : ℝ) - sg * (1 - t2) * t3
    0 ≤ polyPB (q1 + q2) (q1 - q2) h g := by
  refine cert_poly_nonneg (den := den_B_Int_2a) (by decide) (by decide) (by decide) (by decide) (by unfold den_B_Int_2a; norm_num)
    ok_shape_B_Int_2a ok_pow_B_Int_2a ok_bern_B_Int_2a h00 h01 h10 h11 h20 h21 h30 h31 ?_
  simp only [den_B_Int_2a, sparse_B_Int_2a, evalSparse4, evalMono4, polyPB, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

set_option maxHeartbeats 1600000 in
private lemma piece_B_Int_2b_nonneg {t0 t1 t2 t3 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1)
    (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) (h30 : 0 ≤ t3) (h31 : t3 ≤ 1) :
    let h := (9 / 52 : ℝ) + (0 - 9 / 52) * t0 + (0 - 0) * t0 * t1
    let g := (0 : ℝ) + (9 / 50 - 0) * t0 + (9 / 52 - 9 / 50) * t0 * t1
    let sg := (11 / 25 : ℝ) * g + 9 / 100 - 1 / 120
    let q1 := (11 / 25 : ℝ) * g - sg * t2
    let q2 := (9 / 100 : ℝ) - sg * (1 - t2) * t3
    0 ≤ polyPB (q1 + q2) (q1 - q2) h g := by
  refine cert_poly_nonneg (den := den_B_Int_2b) (by decide) (by decide) (by decide) (by decide) (by unfold den_B_Int_2b; norm_num)
    ok_shape_B_Int_2b ok_pow_B_Int_2b ok_bern_B_Int_2b h00 h01 h10 h11 h20 h21 h30 h31 ?_
  simp only [den_B_Int_2b, sparse_B_Int_2b, evalSparse4, evalMono4, polyPB, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

private lemma piece_B_S2_nonneg {t0 t1 t2 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1) (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) :
    let h := (9 / 52 : ℝ) * t0
    let g := (9 / 52 : ℝ) * (1 - t0) * t1
    let q2 := (13 / 25 : ℝ) * (h + g)
    let q1 := (1 / 120 - q2) + (9 / 100 - (1 / 120 - q2)) * t2
    0 ≤ polyPB (q1 + q2) (q1 - q2) h g := by
  refine cert_poly_nonneg (den := den_B_S2) (by decide) (by decide) (by decide) (by decide) (by unfold den_B_S2; norm_num)
    ok_shape_B_S2 ok_pow_B_S2 ok_bern_B_S2 h00 h01 h10 h11 h20 h21 le_rfl (by norm_num) ?_
  simp only [den_B_S2, sparse_B_S2, evalSparse4, evalMono4, polyPB, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

set_option maxHeartbeats 2000000 in
private lemma piece_B_S34_nonneg {t0 t1 t2 t3 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1)
    (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) (h30 : 0 ≤ t3) (h31 : t3 ≤ 1) :
    let h := (49 / 312 : ℝ) * t0
    let g := (49 / 312 : ℝ) * (1 - t0) * t1
    let qa := (13 / 25 : ℝ) * (h + g)
    let u := (1 / 120 : ℝ) + (9 / 100 - qa - 1 / 120) * t2
    let v := -(9 / 50 - u) + 2 * (9 / 50 - u) * t3
    0 ≤ polyPB34 u v h g := by
  refine cert_poly_nonneg (den := den_B_S34) (by decide) (by decide) (by decide) (by decide) (by unfold den_B_S34; norm_num)
    ok_shape_B_S34 ok_pow_B_S34 ok_bern_B_S34 h00 h01 h10 h11 h20 h21 h30 h31 ?_
  simp only [den_B_S34, sparse_B_S34, evalSparse4, evalMono4, polyPB34, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

private lemma piece_A1a_IS34_nonneg {t0 t1 t2 t3 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1)
    (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) (h30 : 0 ≤ t3) (h31 : t3 ≤ 1) :
    let U := (5 / 468 : ℝ) + (3 / 50 - 5 / 468) * t2
    let s := (1 / 45 : ℝ) + ((52 / 25 : ℝ) * U - 1 / 45) * t0
    let w := ((52 / 25 : ℝ) * U - s) * t1
    0 ≤ polyPA_sub s w U (2 * U * t3) := by
  refine cert_poly_nonneg (den := den_A1a_IS34) (by decide) (by decide) (by decide) (by decide) (by unfold den_A1a_IS34; norm_num)
    ok_shape_A1a_IS34 ok_pow_A1a_IS34 ok_bern_A1a_IS34 h00 h01 h10 h11 h20 h21 h30 h31 ?_
  simp only [den_A1a_IS34, sparse_A1a_IS34, evalSparse4, evalMono4, polyPA_sub, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

private lemma piece_A1a_S34_1_nonneg {t0 t1 t2 t3 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1)
    (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) (h30 : 0 ≤ t3) (h31 : t3 ≤ 1) :
    let U := (3 / 50 : ℝ) * t2
    let s := (1 / 45 : ℝ) + (9 / 100 - 1 / 45) * t0
    0 ≤ polyPA_sub s (s * t1) U (2 * U * t3) := by
  refine cert_poly_nonneg (den := den_A1a_S34_1) (by decide) (by decide) (by decide) (by decide) (by unfold den_A1a_S34_1; norm_num)
    ok_shape_A1a_S34_1 ok_pow_A1a_S34_1 ok_bern_A1a_S34_1 h00 h01 h10 h11 h20 h21 h30 h31 ?_
  simp only [den_A1a_S34_1, sparse_A1a_S34_1, evalSparse4, evalMono4, polyPA_sub, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

private lemma piece_A1a_S34_2_nonneg {t0 t1 t2 t3 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1)
    (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) (h30 : 0 ≤ t3) (h31 : t3 ≤ 1) :
    let U := (3 / 50 : ℝ) * t2
    let s := (9 / 100 : ℝ) + (9 / 100 : ℝ) * t0
    0 ≤ polyPA_sub s ((9 / 50 - s) * t1) U (2 * U * t3) := by
  refine cert_poly_nonneg (den := den_A1a_S34_2) (by decide) (by decide) (by decide) (by decide) (by unfold den_A1a_S34_2; norm_num)
    ok_shape_A1a_S34_2 ok_pow_A1a_S34_2 ok_bern_A1a_S34_2 h00 h01 h10 h11 h20 h21 h30 h31 ?_
  simp only [den_A1a_S34_2, sparse_A1a_S34_2, evalSparse4, evalMono4, polyPA_sub, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

private lemma piece_A1a_S12_lo_nonneg {t0 t1 t2 t3 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1)
    (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) (h30 : 0 ≤ t3) (h31 : t3 ≤ 1) :
    let U := (1 / 90 : ℝ) + (3 / 50 - 1 / 90) * t2
    let s := (1 / 45 : ℝ) + (2 * U - 1 / 45) * t0
    0 ≤ polyPA_s12 s ((2 * U - s) * t1) U (2 * U * t3) := by
  refine cert_poly_nonneg (den := den_A1a_S12_lo) (by decide) (by decide) (by decide) (by decide) (by unfold den_A1a_S12_lo; norm_num)
    ok_shape_A1a_S12_lo ok_pow_A1a_S12_lo ok_bern_A1a_S12_lo h00 h01 h10 h11 h20 h21 h30 h31 ?_
  simp only [den_A1a_S12_lo, sparse_A1a_S12_lo, evalSparse4, evalMono4, polyPA_s12, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

private lemma piece_A1a_S12_bw1_nonneg {t0 t1 t2 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1) (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) :
    let s := (1 / 45 : ℝ) + (3 / 100 - 1 / 45) * t0
    let U := (3 / 50 : ℝ) * t2
    let w := (s + 2 * U) + (9 / 50 - 2 * s - 2 * U) * t1
    0 ≤ polyPA_s12_bigw s w U := by
  refine cert_poly_nonneg (den := den_A1a_S12_bw1) (by decide) (by decide) (by decide) (by decide) (by unfold den_A1a_S12_bw1; norm_num)
    ok_shape_A1a_S12_bw1 ok_pow_A1a_S12_bw1 ok_bern_A1a_S12_bw1 h00 h01 h10 h11 h20 h21 le_rfl (by norm_num) ?_
  simp only [den_A1a_S12_bw1, sparse_A1a_S12_bw1, evalSparse4, evalMono4, polyPA_s12_bigw, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

private lemma piece_A1a_S12_bw2_nonneg {t0 t1 t2 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1) (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) :
    let s := (3 / 100 : ℝ) + (9 / 100 - 3 / 100) * t0
    let U := (9 / 100 - s) * t2
    let w := (s + 2 * U) + (9 / 50 - 2 * s - 2 * U) * t1
    0 ≤ polyPA_s12_bigw s w U := by
  refine cert_poly_nonneg (den := den_A1a_S12_bw2) (by decide) (by decide) (by decide) (by decide) (by unfold den_A1a_S12_bw2; norm_num)
    ok_shape_A1a_S12_bw2 ok_pow_A1a_S12_bw2 ok_bern_A1a_S12_bw2 h00 h01 h10 h11 h20 h21 le_rfl (by norm_num) ?_
  simp only [den_A1a_S12_bw2, sparse_A1a_S12_bw2, evalSparse4, evalMono4, polyPA_s12_bigw, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

private lemma piece_A1a_mid1_nonneg {t0 t1 t2 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1) (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) :
    let s := (1 / 45 : ℝ) + (3 / 50 - 1 / 45) * t0
    let U := (s / 2) * t2
    0 ≤ polyPA_s12_hi s ((s + 2 * U) * t1) U := by
  refine cert_poly_nonneg (den := den_A1a_mid1) (by decide) (by decide) (by decide) (by decide) (by unfold den_A1a_mid1; norm_num)
    ok_shape_A1a_mid1 ok_pow_A1a_mid1 ok_bern_A1a_mid1 h00 h01 h10 h11 h20 h21 le_rfl (by norm_num) ?_
  simp only [den_A1a_mid1, sparse_A1a_mid1, evalSparse4, evalMono4, polyPA_s12_hi, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

private lemma piece_A1a_mid2_nonneg {t0 t1 t2 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1) (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) :
    let s := (3 / 50 : ℝ) + (9 / 100 - 3 / 50) * t0
    let U := (s / 2) * t2
    0 ≤ polyPA_s12_hi s ((9 / 50 - s) * t1) U := by
  refine cert_poly_nonneg (den := den_A1a_mid2) (by decide) (by decide) (by decide) (by decide) (by unfold den_A1a_mid2; norm_num)
    ok_shape_A1a_mid2 ok_pow_A1a_mid2 ok_bern_A1a_mid2 h00 h01 h10 h11 h20 h21 le_rfl (by norm_num) ?_
  simp only [den_A1a_mid2, sparse_A1a_mid2, evalSparse4, evalMono4, polyPA_s12_hi, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

private lemma piece_A1a_mid3_nonneg {t0 t1 t2 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1) (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) :
    let s := (1 / 45 : ℝ) + (3 / 100 - 1 / 45) * t0
    let U := (s / 2) + (3 / 50 - s / 2) * t2
    0 ≤ polyPA_s12_hi s ((2 * U - s) + (2 * s) * t1) U := by
  refine cert_poly_nonneg (den := den_A1a_mid3) (by decide) (by decide) (by decide) (by decide) (by unfold den_A1a_mid3; norm_num)
    ok_shape_A1a_mid3 ok_pow_A1a_mid3 ok_bern_A1a_mid3 h00 h01 h10 h11 h20 h21 le_rfl (by norm_num) ?_
  simp only [den_A1a_mid3, sparse_A1a_mid3, evalSparse4, evalMono4, polyPA_s12_hi, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

private lemma piece_A1a_mid4_nonneg {t0 t1 t2 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1) (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) :
    let s := (3 / 100 : ℝ) + (3 / 50 - 3 / 100) * t0
    let U := (s / 2) + (9 / 100 - s - s / 2) * t2
    0 ≤ polyPA_s12_hi s ((2 * U - s) + (2 * s) * t1) U := by
  refine cert_poly_nonneg (den := den_A1a_mid4) (by decide) (by decide) (by decide) (by decide) (by unfold den_A1a_mid4; norm_num)
    ok_shape_A1a_mid4 ok_pow_A1a_mid4 ok_bern_A1a_mid4 h00 h01 h10 h11 h20 h21 le_rfl (by norm_num) ?_
  simp only [den_A1a_mid4, sparse_A1a_mid4, evalSparse4, evalMono4, polyPA_s12_hi, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

private lemma piece_A1a_mid5_nonneg {t0 t1 t2 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1) (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) :
    let s := (3 / 100 : ℝ) + (3 / 50 - 3 / 100) * t0
    let U := (9 / 100 - s) + (3 / 50 - (9 / 100 - s)) * t2
    0 ≤ polyPA_s12_hi s ((2 * U - s) + (9 / 50 - 2 * U) * t1) U := by
  refine cert_poly_nonneg (den := den_A1a_mid5) (by decide) (by decide) (by decide) (by decide) (by unfold den_A1a_mid5; norm_num)
    ok_shape_A1a_mid5 ok_pow_A1a_mid5 ok_bern_A1a_mid5 h00 h01 h10 h11 h20 h21 le_rfl (by norm_num) ?_
  simp only [den_A1a_mid5, sparse_A1a_mid5, evalSparse4, evalMono4, polyPA_s12_hi, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

private lemma piece_A1a_mid6_nonneg {t0 t1 t2 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1) (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) :
    let s := (3 / 50 : ℝ) + (9 / 100 - 3 / 50) * t0
    let U := (s / 2) + (3 / 50 - s / 2) * t2
    0 ≤ polyPA_s12_hi s ((2 * U - s) + (9 / 50 - 2 * U) * t1) U := by
  refine cert_poly_nonneg (den := den_A1a_mid6) (by decide) (by decide) (by decide) (by decide) (by unfold den_A1a_mid6; norm_num)
    ok_shape_A1a_mid6 ok_pow_A1a_mid6 ok_bern_A1a_mid6 h00 h01 h10 h11 h20 h21 le_rfl (by norm_num) ?_
  simp only [den_A1a_mid6, sparse_A1a_mid6, evalSparse4, evalMono4, polyPA_s12_hi, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

private lemma piece_A1b_nonneg {t0 t1 t2 t3 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1)
    (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) (h30 : 0 ≤ t3) (h31 : t3 ≤ 1) :
    let s := (1 / 45 : ℝ) + (9 / 50 - 1 / 45) * t0
    let U := (3 / 50 : ℝ) + (6 / 50 : ℝ) * t2
    0 ≤ polyPA_sub s ((9 / 50 - s) * t1) U ((9 / 50 - U) * t3) := by
  refine cert_poly_nonneg (den := den_A1b) (by decide) (by decide) (by decide) (by decide) (by unfold den_A1b; norm_num)
    ok_shape_A1b ok_pow_A1b ok_bern_A1b h00 h01 h10 h11 h20 h21 h30 h31 ?_
  simp only [den_A1b, sparse_A1b, evalSparse4, evalMono4, polyPA_sub, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

private lemma piece_A2a_nonneg {t0 t1 t2 t3 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1)
    (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) (h30 : 0 ≤ t3) (h31 : t3 ≤ 1) :
    let s := (1 / 45 : ℝ) * t0
    let U := (1 / 45 : ℝ) + (3 / 50 - 1 / 45) * t2
    0 ≤ polyPA_sub s ((9 / 50 - s) * t1) U (2 * U * t3) := by
  refine cert_poly_nonneg (den := den_A2a) (by decide) (by decide) (by decide) (by decide) (by unfold den_A2a; norm_num)
    ok_shape_A2a ok_pow_A2a ok_bern_A2a h00 h01 h10 h11 h20 h21 h30 h31 ?_
  simp only [den_A2a, sparse_A2a, evalSparse4, evalMono4, polyPA_sub, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

private lemma piece_A2b_nonneg {t0 t1 t2 t3 : ℝ}
    (h00 : 0 ≤ t0) (h01 : t0 ≤ 1) (h10 : 0 ≤ t1) (h11 : t1 ≤ 1)
    (h20 : 0 ≤ t2) (h21 : t2 ≤ 1) (h30 : 0 ≤ t3) (h31 : t3 ≤ 1) :
    let s := (1 / 45 : ℝ) * t0
    let U := (3 / 50 : ℝ) + (6 / 50 : ℝ) * t2
    0 ≤ polyPA_sub s ((9 / 50 - s) * t1) U ((9 / 50 - U) * t3) := by
  refine cert_poly_nonneg (den := den_A2b) (by decide) (by decide) (by decide) (by decide) (by unfold den_A2b; norm_num)
    ok_shape_A2b ok_pow_A2b ok_bern_A2b h00 h01 h10 h11 h20 h21 h30 h31 ?_
  simp only [den_A2b, sparse_A2b, evalSparse4, evalMono4, polyPA_sub, pow_zero, pow_one, mul_one, add_zero]
  push_cast; ring

/-! #### Part 4 Master Theorem: Complete Giant Origin Center Ball -/

private lemma unit_param {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = a + (b - a) * t := by
  by_cases hab : a = b
  · exact ⟨0, le_rfl, by norm_num, by linarith⟩
  · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (hax.trans hxb) hab)
    refine ⟨(x - a) / (b - a), div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith), ?_⟩
    field_simp [hpos.ne']; ring

private lemma tri_param {x0 y0 x1 y1 x2 y2 x y w0 w1 w2 : ℝ}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hwsum : w0 + w1 + w2 = 1)
    (hx : x = w0 * x0 + w1 * x1 + w2 * x2) (hy : y = w0 * y0 + w1 * y1 + w2 * y2) :
    ∃ t1 t2 : ℝ, 0 ≤ t1 ∧ t1 ≤ 1 ∧ 0 ≤ t2 ∧ t2 ≤ 1 ∧
      x = x0 + (x1 - x0) * t1 + (x2 - x1) * t1 * t2 ∧
      y = y0 + (y1 - y0) * t1 + (y2 - y1) * t1 * t2 := by
  by_cases h12 : w1 + w2 = 0
  · refine ⟨0, 0, le_rfl, by norm_num, le_rfl, by norm_num, ?_, ?_⟩
    · have hw1' : w1 = 0 := by linarith
      have hw2' : w2 = 0 := by linarith
      have hw0' : w0 = 1 := by linarith
      rw [hx, hw0', hw1', hw2']; ring
    · have hw1' : w1 = 0 := by linarith
      have hw2' : w2 = 0 := by linarith
      have hw0' : w0 = 1 := by linarith
      rw [hy, hw0', hw1', hw2']; ring
  · have hpos : 0 < w1 + w2 := lt_of_le_of_ne (by linarith) (Ne.symm h12)
    refine ⟨w1 + w2, w2 / (w1 + w2), hpos.le, by linarith,
      div_nonneg hw2 hpos.le, (div_le_one hpos).mpr (by linarith), ?_, ?_⟩
    · have hm : (w1 + w2) * (w2 / (w1 + w2)) = w2 := mul_div_cancel₀ w2 hpos.ne'
      rw [hx]; linear_combination (x2 - x1) * (-hm) + x0 * hwsum
    · have hm : (w1 + w2) * (w2 / (w1 + w2)) = w2 := mul_div_cancel₀ w2 hpos.ne'
      rw [hy]; linear_combination (y2 - y1) * (-hm) + y0 * hwsum

private lemma gap_param {c1 c2 q1 q2 : ℝ}
    (hq1 : q1 ≤ c1) (hq2 : q2 ≤ c2) (hsum : 1 / 120 ≤ q1 + q2) :
    ∃ t3 t4 : ℝ, 0 ≤ t3 ∧ t3 ≤ 1 ∧ 0 ≤ t4 ∧ t4 ≤ 1 ∧
      q1 = c1 - (c1 + c2 - 1 / 120) * t3 ∧
      q2 = c2 - (c1 + c2 - 1 / 120) * (1 - t3) * t4 := by
  let S := c1 + c2 - 1 / 120
  have hS : 0 ≤ S := by dsimp only [S]; linarith
  obtain ⟨t3, ht30, ht31, hq1_eq⟩ := unit_param (a := 0) (b := S) (x := c1 - q1)
    (by linarith) (by dsimp only [S]; linarith)
  have hrem : c2 - q2 ≤ S * (1 - t3) := by dsimp only [S] at hq1_eq ⊢; linarith
  obtain ⟨t4, ht40, ht41, hq2_eq⟩ := unit_param (a := 0) (b := S * (1 - t3)) (x := c2 - q2)
    (by linarith) hrem
  refine ⟨t3, t4, ht30, ht31, ht40, ht41, ?_, ?_⟩
  · dsimp only [S] at hq1_eq ⊢; linarith
  · dsimp only [S] at hq2_eq ⊢; linarith

private lemma polyPB_le_centerPort {u v w h g d3 : ℝ} (hu : 0 ≤ u) :
    polyPB u v h g ≤ centerPort u v w h g d3 := by
  unfold polyPB centerPort
  have h1 : 0 ≤ (11 / 400 : ℝ) * (w - d3) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 4 : ℝ) * u * w ^ 2 := by positivity
  have h3 : (u ^ 2 + (1 / 2 : ℝ) * v ^ 2) ^ 2 ≤ (u ^ 2 + (1 / 2 : ℝ) * v ^ 2 + (1 / 2 : ℝ) * w ^ 2) ^ 2 := by
    nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w]
  linarith

private lemma polyPB34_le_centerPort {u v w h g d3 : ℝ}
    (hw2 : w ^ 2 = (u + (26 / 25 : ℝ) * (h + g)) ^ 2) :
    polyPB34 u v h g ≤ centerPort u v w h g d3 := by
  unfold polyPB34 centerPort
  dsimp only
  rw [← hw2]
  have h1 : 0 ≤ (11 / 400 : ℝ) * (w - d3) ^ 2 := by positivity
  linarith

private lemma polyPA_sub_le_centerPort {s v w h g d3 : ℝ} (hs : 0 ≤ s) :
    polyPA_sub s w (g + h / 2) d3 ≤ centerPort (-s) v w h g d3 := by
  unfold polyPA_sub centerPort
  have h1 : (-s - (g + h / 2)) ^ 2 = (s + (g + h / 2)) ^ 2 := by ring
  have h2 : 0 ≤ (11 / 400 : ℝ) * (v - h) ^ 2 := by positivity
  have h3 : 0 ≤ (3 / 4 : ℝ) * s * v ^ 2 := by positivity
  have h4 : (s ^ 2 + (1 / 2 : ℝ) * w ^ 2) ^ 2 ≤ ((-s) ^ 2 + (1 / 2 : ℝ) * v ^ 2 + (1 / 2 : ℝ) * w ^ 2) ^ 2 := by
    have : (-s) ^ 2 = s ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg s, sq_nonneg v, sq_nonneg w]
  rw [h1]; linarith

private lemma polyPA_s12_le_centerPort {s v w h g d3 : ℝ} (hs : 0 ≤ s) (hv : s ^ 2 ≤ v ^ 2) :
    polyPA_s12 s w (g + h / 2) d3 ≤ centerPort (-s) v w h g d3 := by
  unfold polyPA_s12 centerPort
  have h1 : (-s - (g + h / 2)) ^ 2 = (s + (g + h / 2)) ^ 2 := by ring
  have h2 : 0 ≤ (11 / 400 : ℝ) * (v - h) ^ 2 := by positivity
  have h3 : (3 / 4 : ℝ) * s * s ^ 2 ≤ (3 / 4 : ℝ) * s * v ^ 2 :=
    mul_le_mul_of_nonneg_left hv (by positivity)
  have h4 : ((3 / 2 : ℝ) * s ^ 2 + (1 / 2 : ℝ) * w ^ 2) ^ 2 ≤
      ((-s) ^ 2 + (1 / 2 : ℝ) * v ^ 2 + (1 / 2 : ℝ) * w ^ 2) ^ 2 := by
    have : (-s) ^ 2 = s ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg s, sq_nonneg v, sq_nonneg w]
  rw [h1]; linarith

private lemma polyPA_s12_bigw_le_centerPort {s v w h g d3 : ℝ} (hs : 0 ≤ s) (hv : s ^ 2 ≤ v ^ 2)
    (hdist : (w - 2 * (g + h / 2)) ^ 2 + s ^ 2 ≤ (w - d3) ^ 2 + (v - h) ^ 2) :
    polyPA_s12_bigw s w (g + h / 2) ≤ centerPort (-s) v w h g d3 := by
  unfold polyPA_s12_bigw centerPort
  have h1 : (-s - (g + h / 2)) ^ 2 = (s + (g + h / 2)) ^ 2 := by ring
  have h3 : (3 / 4 : ℝ) * s * s ^ 2 ≤ (3 / 4 : ℝ) * s * v ^ 2 :=
    mul_le_mul_of_nonneg_left hv (by positivity)
  have h4 : ((3 / 2 : ℝ) * s ^ 2 + (1 / 2 : ℝ) * w ^ 2) ^ 2 ≤
      ((-s) ^ 2 + (1 / 2 : ℝ) * v ^ 2 + (1 / 2 : ℝ) * w ^ 2) ^ 2 := by
    have : (-s) ^ 2 = s ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg s, sq_nonneg v, sq_nonneg w]
  rw [h1]; linarith

private lemma polyPA_s12_hi_le_centerPort {s v w h g d3 : ℝ} (hs : 0 ≤ s) (hv : s ^ 2 ≤ v ^ 2)
    (hdist : (1 / 2 : ℝ) * (w + s - 2 * (g + h / 2)) ^ 2 ≤ (w - d3) ^ 2 + (v - h) ^ 2) :
    polyPA_s12_hi s w (g + h / 2) ≤ centerPort (-s) v w h g d3 := by
  unfold polyPA_s12_hi centerPort
  have h1 : (-s - (g + h / 2)) ^ 2 = (s + (g + h / 2)) ^ 2 := by ring
  have h3 : (3 / 4 : ℝ) * s * s ^ 2 ≤ (3 / 4 : ℝ) * s * v ^ 2 :=
    mul_le_mul_of_nonneg_left hv (by positivity)
  have h4 : ((3 / 2 : ℝ) * s ^ 2 + (1 / 2 : ℝ) * w ^ 2) ^ 2 ≤
      ((-s) ^ 2 + (1 / 2 : ℝ) * v ^ 2 + (1 / 2 : ℝ) * w ^ 2) ^ 2 := by
    have : (-s) ^ 2 = s ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg s, sq_nonneg v, sq_nonneg w]
  rw [h1]; linarith

set_option maxHeartbeats 1200000 in
/-- **Part 4 Master Theorem (Giant Origin Center Ball):**
Everywhere on `h + 2 d2 + 3 d3 ≤ 9/25`, `‖p - 1/4‖_∞ ≤ 9/100`, `p ∈ InS1Adapt h d2 d3`,
we have `3 / 32 ≤ Phi4 (muOfGaps h d2 d3) p M` for all `UnitGap M`! -/
theorem part4_giant_origin_center_ball {h d2 d3 : ℝ} {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hh : 0 ≤ h) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3)
    (hrad : h + 2 * d2 + 3 * d3 ≤ 9 / 25)
    (hp : InS1Adapt h d2 d3 p) (hball : ∀ j : Fin 4, |p j - 1 / 4| ≤ 9 / 100) (hg : UnitGap M) :
    (3 / 32 : ℝ) ≤ Phi4 (muOfGaps h d2 d3) p M := by
  have hred := center_ball_dual_reduction hh hd2 hd3 hrad hp.1 hball hg
  dsimp only at hred
  suffices hport : 0 ≤ centerPort ((p 0 - 1 / 4) + (p 1 - 1 / 4))
      ((p 0 - 1 / 4) - (p 1 - 1 / 4)) ((p 2 - 1 / 4) - (p 3 - 1 / 4)) h (d2 + d3 / 2) d3 by
    linarith
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.1.2
  let q : Fin 4 → ℝ := fun j => p j - 1 / 4
  let u := q 0 + q 1
  let v := q 0 - q 1
  let w := q 2 - q 3
  let g := d2 + d3 / 2
  let U := g + h / 2
  change 0 ≤ centerPort u v w h g d3
  have hq_bd : ∀ j : Fin 4, -(9 / 100 : ℝ) ≤ q j ∧ q j ≤ 9 / 100 := fun j => abs_le.mp (hball j)
  have hq0 := hq_bd 0; have hq1 := hq_bd 1; have hq2 := hq_bd 2; have hq3 := hq_bd 3
  have hqsum : q 0 + q 1 + q 2 + q 3 = 0 := by dsimp only [q]; linarith
  have hg0 : 0 ≤ g := by dsimp only [g]; linarith
  have hU0 : 0 ≤ U := by dsimp only [U, g]; linarith
  have hU_hi : U ≤ 9 / 50 := by dsimp only [U, g]; linarith
  have hd3_le_2U : d3 ≤ 2 * U := by dsimp only [U, g]; linarith
  have hd3_le_rem : d3 ≤ 9 / 50 - U := by dsimp only [U, g]; linarith
  have h_hg_2 : h + 2 * g ≤ 9 / 25 := by dsimp only [g]; linarith
  have hc1_eq : c1Of d2 d3 = 1 / 4 + 11 / 25 * g := by
    unfold c1Of; dsimp only [g]; exact min_eq_left (by linarith)
  have ha_eq : aOf h d2 d3 = 1 / 4 + 13 / 25 * (h + g) := by
    unfold aOf; rw [min_eq_left (by linarith)]; dsimp only [g]; ring
  by_cases hu0 : 0 ≤ u
  · -- ================= BRANCH B: u ≥ 0 =================
    by_cases hu_sm : u ≤ 1 / 120
    · exact center_ball_inner_B hh hd2 hd3 hrad hp hu0 hu_sm
    · push Not at hu_sm
      have hu_ge : 1 / 120 ≤ u := hu_sm.le
      rcases hp.2 with ⟨hInt0, hInt1, _, _⟩ | hS1 | hS2 | hS3 | hS4
      · -- Branch B, Interior: q 0 ≤ (11/25) g, q 1 ≤ min((13/25)(h+g), 9/100)
        rw [hc1_eq] at hInt0; rw [ha_eq] at hInt1
        have hq0_le : q 0 ≤ 11 / 25 * g := by dsimp only [q]; linarith
        have hq1_le : q 1 ≤ 13 / 25 * (h + g) := by dsimp only [q]; linarith
        refine le_trans ?_ (polyPB_le_centerPort hu0)
        by_cases hhg : h + g ≤ 9 / 52
        · -- Sub-region Int-1: h + g ≤ 9/52, split across diagonal AC
          obtain ⟨t2, t3, ht20, ht21, ht30, ht31, hq0_p, hq1_p⟩ :=
            gap_param hq0_le hq1_le (by dsimp only [u] at hu_ge; linarith)
          by_cases hdiag : 1 ≤ (312 / 5 : ℝ) * h + (52 / 9 : ℝ) * g
          · -- Triangle ABC (B_Int_1a)
            obtain ⟨t0, t1, ht00, ht01, ht10, ht11, hh_p, hg_p⟩ :=
              tri_param (x0 := 5 / 312) (y0 := 0) (x1 := 9 / 52) (y1 := 0) (x2 := 0) (y2 := 9 / 52)
                (x := h) (y := g)
                (w0 := (9 / 52 - h - g) / (49 / 312))
                (w1 := (5 / 49 : ℝ) * ((312 / 5 : ℝ) * h + (52 / 9 : ℝ) * g - 1))
                (w2 := g / (9 / 52))
                (div_nonneg (by linarith) (by norm_num)) (by linarith)
                (div_nonneg hg0 (by norm_num)) (by ring) (by ring) (by ring)
            have hres := piece_B_Int_1a_nonneg ht00 ht01 ht10 ht11 ht20 ht21 ht30 ht31
            dsimp only at hres
            have hu_id : u = (11 / 25 * g - (11 / 25 * g + 13 / 25 * (h + g) - 1 / 120) * t2) +
                (13 / 25 * (h + g) - (11 / 25 * g + 13 / 25 * (h + g) - 1 / 120) * (1 - t2) * t3) := by
              dsimp only [u]; linarith
            have hv_id : v = (11 / 25 * g - (11 / 25 * g + 13 / 25 * (h + g) - 1 / 120) * t2) -
                (13 / 25 * (h + g) - (11 / 25 * g + 13 / 25 * (h + g) - 1 / 120) * (1 - t2) * t3) := by
              dsimp only [v]; linarith
            rw [hu_id, hv_id, hh_p, hg_p]; exact hres
          · -- Triangle ACD (B_Int_1b)
            push Not at hdiag
            have hS_pos : 1 / 120 ≤ 13 / 25 * h + 24 / 25 * g := by dsimp only [u] at hu_ge; linarith
            obtain ⟨t0, t1, ht00, ht01, ht10, ht11, hh_p, hg_p⟩ :=
              tri_param (x0 := 5 / 312) (y0 := 0) (x1 := 0) (y1 := 9 / 52) (x2 := 0) (y2 := 5 / 576)
                (x := h) (y := g)
                (w0 := (312 / 5 : ℝ) * h)
                (w1 := (25 / 24 : ℝ) * (13 / 25 * h + 24 / 25 * g - 1 / 120) / (9 / 52 - 5 / 576))
                (w2 := (9 / 52 : ℝ) * (1 - (312 / 5 : ℝ) * h - (52 / 9 : ℝ) * g) / (9 / 52 - 5 / 576))
                (by linarith) (div_nonneg (by linarith) (by norm_num))
                (div_nonneg (by linarith) (by norm_num)) (by ring) (by ring) (by ring)
            have hres := piece_B_Int_1b_nonneg ht00 ht01 ht10 ht11 ht20 ht21 ht30 ht31
            dsimp only at hres
            have hu_id : u = (11 / 25 * g - (11 / 25 * g + 13 / 25 * (h + g) - 1 / 120) * t2) +
                (13 / 25 * (h + g) - (11 / 25 * g + 13 / 25 * (h + g) - 1 / 120) * (1 - t2) * t3) := by
              dsimp only [u]; linarith
            have hv_id : v = (11 / 25 * g - (11 / 25 * g + 13 / 25 * (h + g) - 1 / 120) * t2) -
                (13 / 25 * (h + g) - (11 / 25 * g + 13 / 25 * (h + g) - 1 / 120) * (1 - t2) * t3) := by
              dsimp only [v]; linarith
            rw [hu_id, hv_id, hh_p, hg_p]; exact hres
        · -- Sub-region Int-2: h + g ≥ 9/52, split across diagonal EG
          push Not at hhg
          obtain ⟨t2, t3, ht20, ht21, ht30, ht31, hq0_p, hq1_p⟩ :=
            gap_param hq0_le hq1.2 (by dsimp only [u] at hu_ge; linarith)
          by_cases hdiag : 1 ≤ (52 / 9 : ℝ) * h + (50 / 9 : ℝ) * g
          · -- Triangle EFG (B_Int_2a)
            obtain ⟨t0, t1, ht00, ht01, ht10, ht11, hh_p, hg_p⟩ :=
              tri_param (x0 := 9 / 52) (y0 := 0) (x1 := 9 / 25) (y1 := 0) (x2 := 0) (y2 := 9 / 50)
                (x := h) (y := g)
                (w0 := (9 / 25 - 2 * g - h) / (9 / 25 - 9 / 52))
                (w1 := (9 / 52 : ℝ) * ((52 / 9 : ℝ) * h + (50 / 9 : ℝ) * g - 1) / (9 / 25 - 9 / 52))
                (w2 := (50 / 9 : ℝ) * g)
                (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num))
                (by linarith) (by ring) (by ring) (by ring)
            have hres := piece_B_Int_2a_nonneg ht00 ht01 ht10 ht11 ht20 ht21 ht30 ht31
            dsimp only at hres
            have hu_id : u = (11 / 25 * g - (11 / 25 * g + 9 / 100 - 1 / 120) * t2) +
                (9 / 100 - (11 / 25 * g + 9 / 100 - 1 / 120) * (1 - t2) * t3) := by dsimp only [u]; linarith
            have hv_id : v = (11 / 25 * g - (11 / 25 * g + 9 / 100 - 1 / 120) * t2) -
                (9 / 100 - (11 / 25 * g + 9 / 100 - 1 / 120) * (1 - t2) * t3) := by dsimp only [v]; linarith
            rw [hu_id, hv_id, hh_p, hg_p]; exact hres
          · -- Triangle EGH (B_Int_2b)
            push Not at hdiag
            obtain ⟨t0, t1, ht00, ht01, ht10, ht11, hh_p, hg_p⟩ :=
              tri_param (x0 := 9 / 52) (y0 := 0) (x1 := 0) (y1 := 9 / 50) (x2 := 0) (y2 := 9 / 52)
                (x := h) (y := g)
                (w0 := (52 / 9 : ℝ) * h)
                (w1 := (h + g - 9 / 52) / (9 / 50 - 9 / 52))
                (w2 := (9 / 50 : ℝ) * (1 - (52 / 9 : ℝ) * h - (50 / 9 : ℝ) * g) / (9 / 50 - 9 / 52))
                (by linarith) (div_nonneg (by linarith) (by norm_num))
                (div_nonneg (by linarith) (by norm_num)) (by ring) (by ring) (by ring)
            have hres := piece_B_Int_2b_nonneg ht00 ht01 ht10 ht11 ht20 ht21 ht30 ht31
            dsimp only at hres
            have hu_id : u = (11 / 25 * g - (11 / 25 * g + 9 / 100 - 1 / 120) * t2) +
                (9 / 100 - (11 / 25 * g + 9 / 100 - 1 / 120) * (1 - t2) * t3) := by dsimp only [u]; linarith
            have hv_id : v = (11 / 25 * g - (11 / 25 * g + 9 / 100 - 1 / 120) * t2) -
                (9 / 100 - (11 / 25 * g + 9 / 100 - 1 / 120) * (1 - t2) * t3) := by dsimp only [v]; linarith
            rw [hu_id, hv_id, hh_p, hg_p]; exact hres
      · -- Branch B, Slice S1 (q 0 = (11/25) g) -> B_S1
        rw [hc1_eq] at hS1
        have hq0_eq : q 0 = 11 / 25 * g := by dsimp only [q]; linarith
        refine le_trans ?_ (polyPB_le_centerPort hu0)
        obtain ⟨t0, ht00, ht01, hh_p⟩ := unit_param (a := 0) (b := 9 / 25) (x := h) hh (by linarith)
        have hh_eq : h = 9 / 25 * t0 := by linarith
        obtain ⟨t1, ht10, ht11, hg_p⟩ := unit_param (a := 0) (b := 9 / 50 * (1 - t0)) (x := g) hg0 (by linarith)
        have hg_eq : g = 9 / 50 * (1 - t0) * t1 := by linarith
        obtain ⟨t2, ht20, ht21, hq1_p⟩ := unit_param (a := 1 / 120 - q 0) (b := 9 / 100) (x := q 1)
          (by dsimp only [u] at hu_ge; linarith) hq1.2
        have hres := piece_B_S1_nonneg ht00 ht01 ht10 ht11 ht20 ht21
        dsimp only at hres
        have hu_id : u = q 0 + ((1 / 120 - q 0) + (9 / 100 - (1 / 120 - q 0)) * t2) := by dsimp only [u]; linarith
        have hv_id : v = q 0 - ((1 / 120 - q 0) + (9 / 100 - (1 / 120 - q 0)) * t2) := by dsimp only [v]; linarith
        rw [hu_id, hv_id, hq0_eq, hh_eq, hg_eq]; exact hres
      · -- Branch B, Slice S2 (q 1 = (13/25)(h+g)) -> B_S2
        rw [ha_eq] at hS2
        have hq1_eq : q 1 = 13 / 25 * (h + g) := by dsimp only [q]; linarith
        refine le_trans ?_ (polyPB_le_centerPort hu0)
        have hhg_le : h + g ≤ 9 / 52 := by linarith [hq1.2]
        obtain ⟨t0, ht00, ht01, hh_p⟩ := unit_param (a := 0) (b := 9 / 52) (x := h) hh (by linarith)
        have hh_eq : h = 9 / 52 * t0 := by linarith
        obtain ⟨t1, ht10, ht11, hg_p⟩ := unit_param (a := 0) (b := 9 / 52 * (1 - t0)) (x := g) hg0 (by linarith)
        have hg_eq : g = 9 / 52 * (1 - t0) * t1 := by linarith
        obtain ⟨t2, ht20, ht21, hq0_p⟩ := unit_param (a := 1 / 120 - q 1) (b := 9 / 100) (x := q 0)
          (by dsimp only [u] at hu_ge; linarith) hq0.2
        have hres := piece_B_S2_nonneg ht00 ht01 ht10 ht11 ht20 ht21
        dsimp only at hres
        have hu_id : u = ((1 / 120 - q 1) + (9 / 100 - (1 / 120 - q 1)) * t2) + q 1 := by dsimp only [u]; linarith
        have hv_id : v = ((1 / 120 - q 1) + (9 / 100 - (1 / 120 - q 1)) * t2) - q 1 := by dsimp only [v]; linarith
        rw [hu_id, hv_id, hq1_eq, hh_eq, hg_eq]; exact hres
      · -- Branch B, Slice S3 (q 2 = (13/25)(h+g)) -> B_S34
        rw [ha_eq] at hS3
        have hq2_eq : q 2 = 13 / 25 * (h + g) := by dsimp only [q]; linarith
        have hw2 : w ^ 2 = (u + 26 / 25 * (h + g)) ^ 2 := by
          have : w = u + 26 / 25 * (h + g) := by dsimp only [w, u]; linarith
          rw [this]
        refine le_trans ?_ (polyPB34_le_centerPort hw2)
        have hu_hi : u ≤ 9 / 100 - 13 / 25 * (h + g) := by dsimp only [u]; linarith [hq3.1]
        have hhg_le : h + g ≤ 49 / 312 := by linarith
        obtain ⟨t0, ht00, ht01, hh_p⟩ := unit_param (a := 0) (b := 49 / 312) (x := h) hh (by linarith)
        have hh_eq : h = 49 / 312 * t0 := by linarith
        obtain ⟨t1, ht10, ht11, hg_p⟩ := unit_param (a := 0) (b := 49 / 312 * (1 - t0)) (x := g) hg0 (by linarith)
        have hg_eq : g = 49 / 312 * (1 - t0) * t1 := by linarith
        obtain ⟨t2, ht20, ht21, hu_p⟩ := unit_param (a := 1 / 120) (b := 9 / 100 - 13 / 25 * (h + g)) (x := u) hu_ge hu_hi
        obtain ⟨t3, ht30, ht31, hv_p⟩ := unit_param (a := -(9 / 50 - u)) (b := 9 / 50 - u) (x := v)
          (by dsimp only [u, v]; linarith [hq0.1, hq1.2]) (by dsimp only [u, v]; linarith [hq0.2, hq1.1])
        have hv_eq : v = -(9 / 50 - u) + 2 * (9 / 50 - u) * t3 := by linarith
        have hres := piece_B_S34_nonneg ht00 ht01 ht10 ht11 ht20 ht21 ht30 ht31
        dsimp only at hres
        rw [hv_eq, hu_p, hh_eq, hg_eq]; exact hres
      · -- Branch B, Slice S4 (q 3 = (13/25)(h+g)) -> B_S34
        rw [ha_eq] at hS4
        have hq3_eq : q 3 = 13 / 25 * (h + g) := by dsimp only [q]; linarith
        have hw2 : w ^ 2 = (u + 26 / 25 * (h + g)) ^ 2 := by
          have : w = -(u + 26 / 25 * (h + g)) := by dsimp only [w, u]; linarith
          rw [this]; ring
        refine le_trans ?_ (polyPB34_le_centerPort hw2)
        have hu_hi : u ≤ 9 / 100 - 13 / 25 * (h + g) := by dsimp only [u]; linarith [hq2.1]
        have hhg_le : h + g ≤ 49 / 312 := by linarith
        obtain ⟨t0, ht00, ht01, hh_p⟩ := unit_param (a := 0) (b := 49 / 312) (x := h) hh (by linarith)
        have hh_eq : h = 49 / 312 * t0 := by linarith
        obtain ⟨t1, ht10, ht11, hg_p⟩ := unit_param (a := 0) (b := 49 / 312 * (1 - t0)) (x := g) hg0 (by linarith)
        have hg_eq : g = 49 / 312 * (1 - t0) * t1 := by linarith
        obtain ⟨t2, ht20, ht21, hu_p⟩ := unit_param (a := 1 / 120) (b := 9 / 100 - 13 / 25 * (h + g)) (x := u) hu_ge hu_hi
        obtain ⟨t3, ht30, ht31, hv_p⟩ := unit_param (a := -(9 / 50 - u)) (b := 9 / 50 - u) (x := v)
          (by dsimp only [u, v]; linarith [hq0.1, hq1.2]) (by dsimp only [u, v]; linarith [hq0.2, hq1.1])
        have hv_eq : v = -(9 / 50 - u) + 2 * (9 / 50 - u) * t3 := by linarith
        have hres := piece_B_S34_nonneg ht00 ht01 ht10 ht11 ht20 ht21 ht30 ht31
        dsimp only at hres
        rw [hv_eq, hu_p, hh_eq, hg_eq]; exact hres
  · -- ================= BRANCH A: u < 0 (s = -u > 0, W = |w| ≥ 0) =================
    push Not at hu0
    let s := -u
    let W := |w|
    have hs0 : 0 ≤ s := by dsimp only [s]; linarith
    have hs_hi : s ≤ 9 / 50 := by dsimp only [s, u]; linarith [hq2.2, hq3.2]
    have hW0 : 0 ≤ W := abs_nonneg w
    have hW_hi : W ≤ 9 / 50 - s := by
      dsimp only [W, w, s, u]
      exact abs_le.mpr ⟨by linarith [hq2.2, hq3.2], by linarith [hq2.2, hq3.2]⟩
    have hW_red : centerPort (-s) v W h g d3 ≤ centerPort u v w h g d3 := by
      have hu_eq : u = -s := by dsimp only [s]; ring
      have hWsq : W ^ 2 = w ^ 2 := sq_abs w
      have hW_ge : w ≤ W := le_abs_self w
      have hwd : (W - d3) ^ 2 ≤ (w - d3) ^ 2 := by nlinarith
      unfold centerPort; rw [hu_eq, hWsq]; linarith
    refine le_trans ?_ hW_red
    by_cases hs_sm : s ≤ 1 / 45
    · -- Case A-Small: 0 ≤ s ≤ 1/45
      by_cases hU_sm : U ≤ 1 / 45
      · exact center_ball_inner_A (by linarith) (by linarith) hU_sm hh hd3 hd3_le_2U
      · push Not at hU_sm
        refine le_trans ?_ (polyPA_sub_le_centerPort hs0)
        obtain ⟨t0, ht00, ht01, hs_p⟩ := unit_param (a := 0) (b := 1 / 45) (x := s) hs0 hs_sm
        have hs_eq : s = 1 / 45 * t0 := by linarith
        obtain ⟨t1, ht10, ht11, hW_p⟩ := unit_param (a := 0) (b := 9 / 50 - s) (x := W) hW0 hW_hi
        have hW_eq : W = (9 / 50 - s) * t1 := by linarith
        by_cases hU_mid : U ≤ 3 / 50
        · -- A2a
          obtain ⟨t2, ht20, ht21, hU_p⟩ := unit_param (a := 1 / 45) (b := 3 / 50) (x := U) hU_sm.le hU_mid
          obtain ⟨t3, ht30, ht31, hd3_p⟩ := unit_param (a := 0) (b := 2 * U) (x := d3) hd3 hd3_le_2U
          have hd3_eq : d3 = 2 * U * t3 := by linarith
          have hres := piece_A2a_nonneg ht00 ht01 ht10 ht11 ht20 ht21 ht30 ht31
          dsimp only at hres
          change 0 ≤ polyPA_sub s W U d3; rw [hW_eq, hs_eq, hd3_eq, hU_p]; exact hres
        · -- A2b
          push Not at hU_mid
          obtain ⟨t2, ht20, ht21, hU_p⟩ := unit_param (a := 3 / 50) (b := 9 / 50) (x := U) hU_mid.le hU_hi
          have hU_eq : U = 3 / 50 + 6 / 50 * t2 := by linarith
          obtain ⟨t3, ht30, ht31, hd3_p⟩ := unit_param (a := 0) (b := 9 / 50 - U) (x := d3) hd3 hd3_le_rem
          have hd3_eq : d3 = (9 / 50 - U) * t3 := by linarith
          have hres := piece_A2b_nonneg ht00 ht01 ht10 ht11 ht20 ht21 ht30 ht31
          dsimp only at hres
          change 0 ≤ polyPA_sub s W U d3; rw [hW_eq, hs_eq, hd3_eq, hU_eq]; exact hres
    · -- Case A-Large: 1/45 ≤ s ≤ 9/50
      push Not at hs_sm
      have hs_ge : 1 / 45 ≤ s := hs_sm.le
      by_cases hU_hi2 : 3 / 50 ≤ U
      · -- A1b: U ∈ [3/50, 9/50]
        refine le_trans ?_ (polyPA_sub_le_centerPort hs0)
        obtain ⟨t0, ht00, ht01, hs_p⟩ := unit_param (a := 1 / 45) (b := 9 / 50) (x := s) hs_ge hs_hi
        obtain ⟨t1, ht10, ht11, hW_p⟩ := unit_param (a := 0) (b := 9 / 50 - s) (x := W) hW0 hW_hi
        have hW_eq : W = (9 / 50 - s) * t1 := by linarith
        obtain ⟨t2, ht20, ht21, hU_p⟩ := unit_param (a := 3 / 50) (b := 9 / 50) (x := U) hU_hi2 hU_hi
        have hU_eq : U = 3 / 50 + 6 / 50 * t2 := by linarith
        obtain ⟨t3, ht30, ht31, hd3_p⟩ := unit_param (a := 0) (b := 9 / 50 - U) (x := d3) hd3 hd3_le_rem
        have hd3_eq : d3 = (9 / 50 - U) * t3 := by linarith
        have hres := piece_A1b_nonneg ht00 ht01 ht10 ht11 ht20 ht21 ht30 ht31
        dsimp only at hres
        change 0 ≤ polyPA_sub s W U d3; rw [hW_eq, hs_p, hd3_eq, hU_eq]; exact hres
      · -- Case A1a: 1/45 ≤ s ≤ 9/50 and 0 ≤ U ≤ 3/50
        push Not at hU_hi2
        have hU_le : U ≤ 3 / 50 := hU_hi2.le
        -- Reusable helper for Interior & S3/S4 with s + W ≤ (52/25) U (piece A1a_IS34)
        have hIS34 : s + W ≤ (52 / 25 : ℝ) * U → 0 ≤ centerPort (-s) v W h g d3 := fun hsumW => by
          refine le_trans ?_ (polyPA_sub_le_centerPort hs0)
          have hU_lo : 5 / 468 ≤ U := by linarith
          obtain ⟨t2, ht20, ht21, hU_p⟩ := unit_param (a := 5 / 468) (b := 3 / 50) (x := U) hU_lo hU_le
          obtain ⟨t0, ht00, ht01, hs_p⟩ := unit_param (a := 1 / 45) (b := 52 / 25 * U) (x := s) hs_ge (by linarith)
          obtain ⟨t1, ht10, ht11, hW_p⟩ := unit_param (a := 0) (b := 52 / 25 * U - s) (x := W) hW0 (by linarith)
          have hW_eq : W = (52 / 25 * U - s) * t1 := by linarith
          obtain ⟨t3, ht30, ht31, hd3_p⟩ := unit_param (a := 0) (b := 2 * U) (x := d3) hd3 hd3_le_2U
          have hd3_eq : d3 = 2 * U * t3 := by linarith
          have hres := piece_A1a_IS34_nonneg ht00 ht01 ht10 ht11 ht20 ht21 ht30 ht31
          dsimp only at hres
          change 0 ≤ polyPA_sub s W U d3; rw [hW_eq, hs_p, hd3_eq, hU_p]; exact hres
        -- Reusable helper for S3/S4 with W ≤ s (pieces A1a_S34_1 & A1a_S34_2)
        have hS34_ge : W ≤ s → 0 ≤ centerPort (-s) v W h g d3 := fun hWs => by
          refine le_trans ?_ (polyPA_sub_le_centerPort hs0)
          obtain ⟨t2, ht20, ht21, hU_p⟩ := unit_param (a := 0) (b := 3 / 50) (x := U) hU0 hU_le
          have hU_eq : U = 3 / 50 * t2 := by linarith
          obtain ⟨t3, ht30, ht31, hd3_p⟩ := unit_param (a := 0) (b := 2 * U) (x := d3) hd3 hd3_le_2U
          have hd3_eq : d3 = 2 * U * t3 := by linarith
          by_cases hs_mid : s ≤ 9 / 100
          · obtain ⟨t0, ht00, ht01, hs_p⟩ := unit_param (a := 1 / 45) (b := 9 / 100) (x := s) hs_ge hs_mid
            obtain ⟨t1, ht10, ht11, hW_p⟩ := unit_param (a := 0) (b := s) (x := W) hW0 hWs
            have hW_eq : W = s * t1 := by linarith
            have hres := piece_A1a_S34_1_nonneg ht00 ht01 ht10 ht11 ht20 ht21 ht30 ht31
            dsimp only at hres
            change 0 ≤ polyPA_sub s W U d3; rw [hW_eq, hs_p, hd3_eq, hU_eq]; exact hres
          · push Not at hs_mid
            obtain ⟨t0, ht00, ht01, hs_p⟩ := unit_param (a := 9 / 100) (b := 9 / 50) (x := s) hs_mid.le hs_hi
            have hs_eq : s = 9 / 100 + 9 / 100 * t0 := by linarith
            obtain ⟨t1, ht10, ht11, hW_p⟩ := unit_param (a := 0) (b := 9 / 50 - s) (x := W) hW0 hW_hi
            have hW_eq : W = (9 / 50 - s) * t1 := by linarith
            have hres := piece_A1a_S34_2_nonneg ht00 ht01 ht10 ht11 ht20 ht21 ht30 ht31
            dsimp only at hres
            change 0 ≤ polyPA_sub s W U d3; rw [hW_eq, hs_eq, hd3_eq, hU_eq]; exact hres
        -- Reusable helper for S1 & S2 (9 pieces: lo, bw1, bw2, mid1..mid6)
        have hS12 : s ≤ 9 / 100 → s ^ 2 ≤ v ^ 2 →
            (s + 2 * U ≤ W → (W - 2 * U) ^ 2 + s ^ 2 ≤ (W - d3) ^ 2 + (v - h) ^ 2) →
            (2 * U - s ≤ W → (1 / 2 : ℝ) * (W + s - 2 * U) ^ 2 ≤ (W - d3) ^ 2 + (v - h) ^ 2) →
            0 ≤ centerPort (-s) v W h g d3 := fun hs_rho hv2 hbig hmid => by
          by_cases hW_lo : W ≤ 2 * U - s
          · -- A1a_S12_lo
            refine le_trans ?_ (polyPA_s12_le_centerPort hs0 hv2)
            have hU_lo : 1 / 90 ≤ U := by linarith
            obtain ⟨t2, ht20, ht21, hU_p⟩ := unit_param (a := 1 / 90) (b := 3 / 50) (x := U) hU_lo hU_le
            obtain ⟨t0, ht00, ht01, hs_p⟩ := unit_param (a := 1 / 45) (b := 2 * U) (x := s) hs_ge (by linarith)
            obtain ⟨t1, ht10, ht11, hW_p⟩ := unit_param (a := 0) (b := 2 * U - s) (x := W) hW0 hW_lo
            have hW_eq : W = (2 * U - s) * t1 := by linarith
            obtain ⟨t3, ht30, ht31, hd3_p⟩ := unit_param (a := 0) (b := 2 * U) (x := d3) hd3 hd3_le_2U
            have hd3_eq : d3 = 2 * U * t3 := by linarith
            have hres := piece_A1a_S12_lo_nonneg ht00 ht01 ht10 ht11 ht20 ht21 ht30 ht31
            dsimp only at hres
            change 0 ≤ polyPA_s12 s W U d3; rw [hW_eq, hs_p, hd3_eq, hU_p]; exact hres
          · push Not at hW_lo
            by_cases hW_big : s + 2 * U ≤ W
            · -- Big-W region (bw1 / bw2)
              refine le_trans ?_ (polyPA_s12_bigw_le_centerPort hs0 hv2 (hbig hW_big))
              have hU_bw : U ≤ 9 / 100 - s := by linarith
              by_cases hs_3 : s ≤ 3 / 100
              · -- bw1
                obtain ⟨t0, ht00, ht01, hs_p⟩ := unit_param (a := 1 / 45) (b := 3 / 100) (x := s) hs_ge hs_3
                obtain ⟨t2, ht20, ht21, hU_p⟩ := unit_param (a := 0) (b := 3 / 50) (x := U) hU0 hU_le
                have hU_eq : U = 3 / 50 * t2 := by linarith
                obtain ⟨t1, ht10, ht11, hW_p⟩ := unit_param (a := s + 2 * U) (b := 9 / 50 - s) (x := W) hW_big hW_hi
                have hW_eq : W = (s + 2 * U) + (9 / 50 - 2 * s - 2 * U) * t1 := by linarith
                have hres := piece_A1a_S12_bw1_nonneg ht00 ht01 ht10 ht11 ht20 ht21
                dsimp only at hres
                change 0 ≤ polyPA_s12_bigw s W U; rw [hW_eq, hU_eq, hs_p]; exact hres
              · -- bw2
                push Not at hs_3
                obtain ⟨t0, ht00, ht01, hs_p⟩ := unit_param (a := 3 / 100) (b := 9 / 100) (x := s) hs_3.le hs_rho
                obtain ⟨t2, ht20, ht21, hU_p⟩ := unit_param (a := 0) (b := 9 / 100 - s) (x := U) hU0 hU_bw
                have hU_eq : U = (9 / 100 - s) * t2 := by linarith
                obtain ⟨t1, ht10, ht11, hW_p⟩ := unit_param (a := s + 2 * U) (b := 9 / 50 - s) (x := W) hW_big hW_hi
                have hW_eq : W = (s + 2 * U) + (9 / 50 - 2 * s - 2 * U) * t1 := by linarith
                have hres := piece_A1a_S12_bw2_nonneg ht00 ht01 ht10 ht11 ht20 ht21
                dsimp only at hres
                change 0 ≤ polyPA_s12_bigw s W U; rw [hW_eq, hU_eq, hs_p]; exact hres
            · -- Middle strip (mid1..mid6): 2 U - s ≤ W ≤ min(s + 2 U, 9/50 - s)
              push Not at hW_big
              refine le_trans ?_ (polyPA_s12_hi_le_centerPort hs0 hv2 (hmid hW_lo.le))
              by_cases hU_half : U ≤ s / 2
              · by_cases hs_6 : s ≤ 3 / 50
                · -- mid1
                  obtain ⟨t0, ht00, ht01, hs_p⟩ := unit_param (a := 1 / 45) (b := 3 / 50) (x := s) hs_ge hs_6
                  obtain ⟨t2, ht20, ht21, hU_p⟩ := unit_param (a := 0) (b := s / 2) (x := U) hU0 hU_half
                  have hU_eq : U = (s / 2) * t2 := by linarith
                  obtain ⟨t1, ht10, ht11, hW_p⟩ := unit_param (a := 0) (b := s + 2 * U) (x := W) hW0 hW_big.le
                  have hW_eq : W = (s + 2 * U) * t1 := by linarith
                  have hres := piece_A1a_mid1_nonneg ht00 ht01 ht10 ht11 ht20 ht21
                  dsimp only at hres
                  change 0 ≤ polyPA_s12_hi s W U; rw [hW_eq, hU_eq, hs_p]; exact hres
                · -- mid2
                  push Not at hs_6
                  obtain ⟨t0, ht00, ht01, hs_p⟩ := unit_param (a := 3 / 50) (b := 9 / 100) (x := s) hs_6.le hs_rho
                  obtain ⟨t2, ht20, ht21, hU_p⟩ := unit_param (a := 0) (b := s / 2) (x := U) hU0 hU_half
                  have hU_eq : U = (s / 2) * t2 := by linarith
                  obtain ⟨t1, ht10, ht11, hW_p⟩ := unit_param (a := 0) (b := 9 / 50 - s) (x := W) hW0 hW_hi
                  have hW_eq : W = (9 / 50 - s) * t1 := by linarith
                  have hres := piece_A1a_mid2_nonneg ht00 ht01 ht10 ht11 ht20 ht21
                  dsimp only at hres
                  change 0 ≤ polyPA_s12_hi s W U; rw [hW_eq, hU_eq, hs_p]; exact hres
              · push Not at hU_half
                by_cases hs_3 : s ≤ 3 / 100
                · -- mid3
                  obtain ⟨t0, ht00, ht01, hs_p⟩ := unit_param (a := 1 / 45) (b := 3 / 100) (x := s) hs_ge hs_3
                  obtain ⟨t2, ht20, ht21, hU_p⟩ := unit_param (a := s / 2) (b := 3 / 50) (x := U) hU_half.le hU_le
                  obtain ⟨t1, ht10, ht11, hW_p⟩ := unit_param (a := 2 * U - s) (b := 2 * U + s) (x := W) hW_lo.le (by linarith)
                  have hW_eq : W = (2 * U - s) + (2 * s) * t1 := by linarith
                  have hres := piece_A1a_mid3_nonneg ht00 ht01 ht10 ht11 ht20 ht21
                  dsimp only at hres
                  change 0 ≤ polyPA_s12_hi s W U; rw [hW_eq, hU_p, hs_p]; exact hres
                · push Not at hs_3
                  by_cases hs_6 : s ≤ 3 / 50
                  · obtain ⟨t0, ht00, ht01, hs_p⟩ := unit_param (a := 3 / 100) (b := 3 / 50) (x := s) hs_3.le hs_6
                    by_cases hU_rs : U ≤ 9 / 100 - s
                    · -- mid4
                      obtain ⟨t2, ht20, ht21, hU_p⟩ := unit_param (a := s / 2) (b := 9 / 100 - s) (x := U) hU_half.le hU_rs
                      obtain ⟨t1, ht10, ht11, hW_p⟩ := unit_param (a := 2 * U - s) (b := 2 * U + s) (x := W) hW_lo.le (by linarith)
                      have hW_eq : W = (2 * U - s) + (2 * s) * t1 := by linarith
                      have hres := piece_A1a_mid4_nonneg ht00 ht01 ht10 ht11 ht20 ht21
                      dsimp only at hres
                      change 0 ≤ polyPA_s12_hi s W U; rw [hW_eq, hU_p, hs_p]; exact hres
                    · -- mid5
                      push Not at hU_rs
                      obtain ⟨t2, ht20, ht21, hU_p⟩ := unit_param (a := 9 / 100 - s) (b := 3 / 50) (x := U) hU_rs.le hU_le
                      obtain ⟨t1, ht10, ht11, hW_p⟩ := unit_param (a := 2 * U - s) (b := 9 / 50 - s) (x := W) hW_lo.le hW_hi
                      have hW_eq : W = (2 * U - s) + (9 / 50 - 2 * U) * t1 := by linarith
                      have hres := piece_A1a_mid5_nonneg ht00 ht01 ht10 ht11 ht20 ht21
                      dsimp only at hres
                      change 0 ≤ polyPA_s12_hi s W U; rw [hW_eq, hU_p, hs_p]; exact hres
                  · -- mid6
                    push Not at hs_6
                    obtain ⟨t0, ht00, ht01, hs_p⟩ := unit_param (a := 3 / 50) (b := 9 / 100) (x := s) hs_6.le hs_rho
                    obtain ⟨t2, ht20, ht21, hU_p⟩ := unit_param (a := s / 2) (b := 3 / 50) (x := U) hU_half.le hU_le
                    obtain ⟨t1, ht10, ht11, hW_p⟩ := unit_param (a := 2 * U - s) (b := 9 / 50 - s) (x := W) hW_lo.le hW_hi
                    have hW_eq : W = (2 * U - s) + (9 / 50 - 2 * U) * t1 := by linarith
                    have hres := piece_A1a_mid6_nonneg ht00 ht01 ht10 ht11 ht20 ht21
                    dsimp only at hres
                    change 0 ≤ polyPA_s12_hi s W U; rw [hW_eq, hU_p, hs_p]; exact hres
        -- Now dispatch across all 5 faces of InS1Adapt for Case A1a!
        have haq_le_U : 2 * (13 / 25 * (h + g)) ≤ (52 / 25 : ℝ) * U := by dsimp only [U, g]; linarith
        rcases hp.2 with ⟨_, _, hInt2, hInt3⟩ | hS1 | hS2 | hS3 | hS4
        · -- Interior: q 2 ≤ aq, q 3 ≤ aq -> s + W ≤ 2 aq ≤ (52/25) U
          rw [ha_eq] at hInt2 hInt3
          apply hIS34
          have hW_aq : W ≤ 2 * (13 / 25 * (h + g)) - s := by
            dsimp only [W, w, s, u, q] at hInt2 hInt3 ⊢
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
        · -- Slice S1: q 0 = (11/25) g ≥ 0 -> v = s + 2 q 0 ≥ s
          rw [hc1_eq] at hS1
          have hq0_ge : 0 ≤ q 0 := by dsimp only [q]; linarith
          have hv_ge : s ≤ v := by dsimp only [v, s, u]; linarith
          have hhd3 : h + d3 ≤ 2 * U := by dsimp only [U, g]; linarith
          apply hS12 (by dsimp only [s, u]; linarith [hq1.1]) (by nlinarith only [hs0, hv_ge])
          · intro hWbig
            have hA : (W - 2 * U + h) ^ 2 ≤ (W - d3) ^ 2 := by nlinarith only [hWbig, hhd3, hh, hs0]
            by_cases hhs : h ≤ s
            · have hB : (s - h) ^ 2 ≤ (v - h) ^ 2 := by nlinarith only [hhs, hv_ge]
              nlinarith only [hA, hB, hWbig, hhs, hh, hs0]
            · nlinarith only [hA, hWbig, hhs, hh, hs0, sq_nonneg (v - h)]
          · intro hWmid
            have hcs : (1 / 2 : ℝ) * ((W - d3) + (v - h)) ^ 2 ≤ (W - d3) ^ 2 + (v - h) ^ 2 := by
              nlinarith only [sq_nonneg ((W - d3) - (v - h))]
            have hsum_ge : W + s - 2 * U ≤ (W - d3) + (v - h) := by linarith only [hv_ge, hhd3]
            nlinarith only [hcs, hsum_ge, hWmid]
        · -- Slice S2: q 1 = (13/25)(h+g) ≥ 0 -> v = -(s + 2 q 1) ≤ -s
          rw [ha_eq] at hS2
          have hq1_ge : 0 ≤ q 1 := by dsimp only [q]; linarith
          have hv_le : v ≤ -s := by dsimp only [v, s, u]; linarith
          apply hS12 (by dsimp only [s, u]; linarith [hq0.1]) (by nlinarith only [hs0, hv_le])
          · intro hWbig
            have h1 : (W - 2 * U) ^ 2 ≤ (W - d3) ^ 2 := by nlinarith only [hWbig, hs0, hd3_le_2U]
            have h2 : s ^ 2 ≤ (v - h) ^ 2 := by nlinarith only [hs0, hh, hv_le]
            linarith only [h1, h2]
          · intro hWmid
            have hcs : (1 / 2 : ℝ) * ((W - d3) + (h - v)) ^ 2 ≤ (W - d3) ^ 2 + (v - h) ^ 2 := by
              nlinarith only [sq_nonneg ((W - d3) - (h - v))]
            have hsum_ge : W + s - 2 * U ≤ (W - d3) + (h - v) := by linarith only [hv_le, hd3_le_2U, hh]
            nlinarith only [hcs, hsum_ge, hWmid]
        · -- Slice S3: q 2 = aq -> w = 2 aq - s
          rw [ha_eq] at hS3
          have hq2_eq : q 2 = 13 / 25 * (h + g) := by dsimp only [q]; linarith
          have hw_eq : w = 2 * (13 / 25 * (h + g)) - s := by dsimp only [w, s, u]; linarith
          by_cases hsq : s ≤ 13 / 25 * (h + g)
          · apply hIS34
            have hW_eq : W = 2 * (13 / 25 * (h + g)) - s := by dsimp only [W]; rw [hw_eq, abs_of_nonneg (by linarith)]
            linarith
          · apply hS34_ge
            dsimp only [W]; rw [hw_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · -- Slice S4: q 3 = aq -> w = s - 2 aq
          rw [ha_eq] at hS4
          have hq3_eq : q 3 = 13 / 25 * (h + g) := by dsimp only [q]; linarith
          have hw_eq : w = s - 2 * (13 / 25 * (h + g)) := by dsimp only [w, s, u]; linarith
          by_cases hsq : s ≤ 13 / 25 * (h + g)
          · apply hIS34
            have hW_eq : W = 2 * (13 / 25 * (h + g)) - s := by
              dsimp only [W]; rw [hw_eq, abs_of_nonpos (by linarith)]; ring
            linarith
          · apply hS34_ge
            dsimp only [W]; rw [hw_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Part 5: Proved-Sound Monomial-Absorption Verifier & All 12 Origin Corner Balls -/

open GaussianBAI.Certs.K4CornerBall

/-- Evaluate a single 5-variable integer monomial `c * x0^e0 * x1^e1 * x2^e2 * x3^e3 * x4^e4`. -/
def evalMono5 (m : Mono5) (x0 x1 x2 x3 x4 : ℝ) : ℝ :=
  (m.c : ℝ) * x0 ^ m.e0 * x1 ^ m.e1 * x2 ^ m.e2 * x3 ^ m.e3 * x4 ^ m.e4

/-- Evaluate a tagged monomial list as a real polynomial. -/
def evalTagged5 (ms : List (Mono5 × Nat)) (x0 x1 x2 x3 x4 : ℝ) : ℝ :=
  match ms with
  | [] => 0
  | (m, _) :: rest => evalMono5 m x0 x1 x2 x3 x4 + evalTagged5 rest x0 x1 x2 x3 x4

lemma pow_le_one_of_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (e : Nat) : x ^ e ≤ 1 := by
  induction e with
  | zero => simp
  | succ k ih => rw [pow_succ]; nlinarith [pow_nonneg h0 k]

lemma pow_le_self_of_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) {e : Nat} (he : 1 ≤ e) : x ^ e ≤ x := by
  cases e with
  | zero => omega
  | succ k => rw [pow_succ]; nlinarith [pow_nonneg h0 k, pow_le_one_of_Icc h0 h1 k]

lemma pow_le_sq_of_ge2 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) {e : Nat} (he : 2 ≤ e) : x ^ e ≤ x ^ 2 := by
  match e with
  | 0 | 1 => omega
  | k + 2 => rw [pow_add]; nlinarith [sq_nonneg x, pow_nonneg h0 k, pow_le_one_of_Icc h0 h1 k]

lemma mono_le_x {x0 x1 x2 x3 x4 : ℝ}
    (h00 : 0 ≤ x0) (h01 : x0 ≤ 1) (h10 : 0 ≤ x1) (h11 : x1 ≤ 1)
    (h20 : 0 ≤ x2) (h21 : x2 ≤ 1) (h30 : 0 ≤ x3) (h31 : x3 ≤ 1)
    (h40 : 0 ≤ x4) (h41 : x4 ≤ 1) (e0 e1 e2 e3 e4 : Nat) :
    (1 ≤ e0 → x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 ≤ x0) ∧
    (1 ≤ e1 → x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 ≤ x1) ∧
    (1 ≤ e2 → x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 ≤ x2) ∧
    (1 ≤ e3 → x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 ≤ x3) ∧
    (1 ≤ e4 → x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 ≤ x4) ∧
    (2 ≤ e0 → x0 ^ e0 * x1 ^ e1 * x2 ^ e2 * x3 ^ e3 * x4 ^ e4 ≤ x0 ^ 2) := by
  have p0 := pow_nonneg h00 e0; have q0 := pow_le_one_of_Icc h00 h01 e0
  have p1 := pow_nonneg h10 e1; have q1 := pow_le_one_of_Icc h10 h11 e1
  have p2 := pow_nonneg h20 e2; have q2 := pow_le_one_of_Icc h20 h21 e2
  have p3 := pow_nonneg h30 e3; have q3 := pow_le_one_of_Icc h30 h31 e3
  have p4 := pow_nonneg h40 e4; have q4 := pow_le_one_of_Icc h40 h41 e4
  have hmul : ∀ a b c d e A B C D E : ℝ, 0 ≤ a → a ≤ A → 0 ≤ b → b ≤ B → 0 ≤ c → c ≤ C →
      0 ≤ d → d ≤ D → 0 ≤ e → e ≤ E → a * b * c * d * e ≤ A * B * C * D * E := by
    intro a b c d e A B C D E ha hA hb hB hc hC hd hD he hE
    have h1 := mul_le_mul hA hB hb (ha.trans hA)
    have h2 := mul_le_mul h1 hC hc (mul_nonneg (ha.trans hA) (hb.trans hB))
    have h3 := mul_le_mul h2 hD hd (mul_nonneg (mul_nonneg (ha.trans hA) (hb.trans hB)) (hc.trans hC))
    exact mul_le_mul h3 hE he (mul_nonneg (mul_nonneg (mul_nonneg (ha.trans hA) (hb.trans hB)) (hc.trans hC)) (hd.trans hD))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa using hmul _ _ _ _ _ x0 1 1 1 1 p0 (pow_le_self_of_pos h00 h01 h) p1 q1 p2 q2 p3 q3 p4 q4
  · simpa using hmul _ _ _ _ _ 1 x1 1 1 1 p0 q0 p1 (pow_le_self_of_pos h10 h11 h) p2 q2 p3 q3 p4 q4
  · simpa using hmul _ _ _ _ _ 1 1 x2 1 1 p0 q0 p1 q1 p2 (pow_le_self_of_pos h20 h21 h) p3 q3 p4 q4
  · simpa using hmul _ _ _ _ _ 1 1 1 x3 1 p0 q0 p1 q1 p2 q2 p3 (pow_le_self_of_pos h30 h31 h) p4 q4
  · simpa using hmul _ _ _ _ _ 1 1 1 1 x4 p0 q0 p1 q1 p2 q2 p3 q3 p4 (pow_le_self_of_pos h40 h41 h)
  · simpa using hmul _ _ _ _ _ (x0 ^ 2) 1 1 1 1 p0 (pow_le_sq_of_ge2 h00 h01 h) p1 q1 p2 q2 p3 q3 p4 q4

/-- **Soundness of `checkTagged5Go`:** if `checkTagged5Go ms b0 b1 b2 b3 b4 bh2 = true`, then
`0 ≤ evalTagged5 ms x0 x1 x2 x3 x4 + b0*x0 + b1*x1 + b2*x2 + b3*x3 + b4*x4 + bh2*x0^2` on `[0, 1]^5`! -/
theorem checkTagged5Go_sound (ms : List (Mono5 × Nat)) :
    ∀ (b0 b1 b2 b3 b4 bh2 : ℤ),
      checkTagged5Go ms b0 b1 b2 b3 b4 bh2 = true →
      ∀ {x0 x1 x2 x3 x4 : ℝ},
        0 ≤ x0 → x0 ≤ 1 → 0 ≤ x1 → x1 ≤ 1 → 0 ≤ x2 → x2 ≤ 1 → 0 ≤ x3 → x3 ≤ 1 → 0 ≤ x4 → x4 ≤ 1 →
        0 ≤ evalTagged5 ms x0 x1 x2 x3 x4 +
            (b0 : ℝ) * x0 + (b1 : ℝ) * x1 + (b2 : ℝ) * x2 + (b3 : ℝ) * x3 + (b4 : ℝ) * x4 + (bh2 : ℝ) * x0 ^ 2 := by
  induction ms with
  | nil =>
    intro b0 b1 b2 b3 b4 bh2 hchk x0 x1 x2 x3 x4 h00 _ h10 _ h20 _ h30 _ h40 _
    simp only [checkTagged5Go, decide_eq_true_eq] at hchk
    obtain ⟨hb0, hb1, hb2, hb3, hb4, hbh2⟩ := hchk
    have r0 : (0 : ℝ) ≤ (b0 : ℝ) := by exact_mod_cast hb0
    have r1 : (0 : ℝ) ≤ (b1 : ℝ) := by exact_mod_cast hb1
    have r2 : (0 : ℝ) ≤ (b2 : ℝ) := by exact_mod_cast hb2
    have r3 : (0 : ℝ) ≤ (b3 : ℝ) := by exact_mod_cast hb3
    have r4 : (0 : ℝ) ≤ (b4 : ℝ) := by exact_mod_cast hb4
    have r5 : (0 : ℝ) ≤ (bh2 : ℝ) := by exact_mod_cast hbh2
    simp only [evalTagged5]
    positivity
  | cons hd rest ih =>
    rcases hd with ⟨m, tag⟩
    intro b0 b1 b2 b3 b4 bh2 hchk x0 x1 x2 x3 x4 h00 h01 h10 h11 h20 h21 h30 h31 h40 h41
    have hml := mono_le_x h00 h01 h10 h11 h20 h21 h30 h31 h40 h41 m.e0 m.e1 m.e2 m.e3 m.e4
    simp only [evalTagged5, evalMono5]
    match tag with
    | 10 =>
      simp only [checkTagged5Go] at hchk
      split_ifs at hchk with hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, _⟩ := hc
      have hrec := ih (b0 + m.c) b1 b2 b3 b4 bh2 hchk h00 h01 h10 h11 h20 h21 h30 h31 h40 h41
      rw [e0, e1, e2, e3, e4]; simp only [pow_zero, pow_one, mul_one]; push_cast at hrec; linarith
    | 11 =>
      simp only [checkTagged5Go] at hchk
      split_ifs at hchk with hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, _⟩ := hc
      have hrec := ih b0 (b1 + m.c) b2 b3 b4 bh2 hchk h00 h01 h10 h11 h20 h21 h30 h31 h40 h41
      rw [e0, e1, e2, e3, e4]; simp only [pow_zero, pow_one, mul_one]; push_cast at hrec; linarith
    | 12 =>
      simp only [checkTagged5Go] at hchk
      split_ifs at hchk with hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, _⟩ := hc
      have hrec := ih b0 b1 (b2 + m.c) b3 b4 bh2 hchk h00 h01 h10 h11 h20 h21 h30 h31 h40 h41
      rw [e0, e1, e2, e3, e4]; simp only [pow_zero, pow_one, mul_one]; push_cast at hrec; linarith
    | 13 =>
      simp only [checkTagged5Go] at hchk
      split_ifs at hchk with hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, _⟩ := hc
      have hrec := ih b0 b1 b2 (b3 + m.c) b4 bh2 hchk h00 h01 h10 h11 h20 h21 h30 h31 h40 h41
      rw [e0, e1, e2, e3, e4]; simp only [pow_zero, pow_one, mul_one]; push_cast at hrec; linarith
    | 14 =>
      simp only [checkTagged5Go] at hchk
      split_ifs at hchk with hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, _⟩ := hc
      have hrec := ih b0 b1 b2 b3 (b4 + m.c) bh2 hchk h00 h01 h10 h11 h20 h21 h30 h31 h40 h41
      rw [e0, e1, e2, e3, e4]; simp only [pow_zero, pow_one, mul_one]; push_cast at hrec; linarith
    | 15 =>
      simp only [checkTagged5Go] at hchk
      split_ifs at hchk with hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, _⟩ := hc
      have hrec := ih b0 b1 b2 b3 b4 (bh2 + m.c) hchk h00 h01 h10 h11 h20 h21 h30 h31 h40 h41
      rw [e0, e1, e2, e3, e4]; simp only [pow_zero, mul_one]; push_cast at hrec; linarith
    | 6 =>
      simp only [checkTagged5Go] at hchk
      split_ifs at hchk with hc
      have hrec := ih b0 b1 b2 b3 b4 bh2 hchk h00 h01 h10 h11 h20 h21 h30 h31 h40 h41
      have hcr : (0 : ℝ) ≤ (m.c : ℝ) := by exact_mod_cast hc
      have hnn : 0 ≤ (m.c : ℝ) * x0 ^ m.e0 * x1 ^ m.e1 * x2 ^ m.e2 * x3 ^ m.e3 * x4 ^ m.e4 := by positivity
      linarith
    | 0 =>
      simp only [checkTagged5Go] at hchk
      split_ifs at hchk with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hrec := ih (b0 + m.c) b1 b2 b3 b4 bh2 hchk h00 h01 h10 h11 h20 h21 h30 h31 h40 h41
      push_cast at hrec
      have hcr : (m.c : ℝ) ≤ 0 := by exact_mod_cast hc.1
      have hdom := hml.1 hc.2
      have hdiff : (m.c : ℝ) * x0 ≤ (m.c : ℝ) * (x0 ^ m.e0 * x1 ^ m.e1 * x2 ^ m.e2 * x3 ^ m.e3 * x4 ^ m.e4) := by
        nlinarith
      have hassoc : (m.c : ℝ) * (x0 ^ m.e0 * x1 ^ m.e1 * x2 ^ m.e2 * x3 ^ m.e3 * x4 ^ m.e4) =
          (m.c : ℝ) * x0 ^ m.e0 * x1 ^ m.e1 * x2 ^ m.e2 * x3 ^ m.e3 * x4 ^ m.e4 := by ring
      linarith
    | 1 =>
      simp only [checkTagged5Go] at hchk
      split_ifs at hchk with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hrec := ih b0 (b1 + m.c) b2 b3 b4 bh2 hchk h00 h01 h10 h11 h20 h21 h30 h31 h40 h41
      push_cast at hrec
      have hcr : (m.c : ℝ) ≤ 0 := by exact_mod_cast hc.1
      have hdom := hml.2.1 hc.2
      have hdiff : (m.c : ℝ) * x1 ≤ (m.c : ℝ) * (x0 ^ m.e0 * x1 ^ m.e1 * x2 ^ m.e2 * x3 ^ m.e3 * x4 ^ m.e4) := by
        nlinarith
      have hassoc : (m.c : ℝ) * (x0 ^ m.e0 * x1 ^ m.e1 * x2 ^ m.e2 * x3 ^ m.e3 * x4 ^ m.e4) =
          (m.c : ℝ) * x0 ^ m.e0 * x1 ^ m.e1 * x2 ^ m.e2 * x3 ^ m.e3 * x4 ^ m.e4 := by ring
      linarith
    | 2 =>
      simp only [checkTagged5Go] at hchk
      split_ifs at hchk with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hrec := ih b0 b1 (b2 + m.c) b3 b4 bh2 hchk h00 h01 h10 h11 h20 h21 h30 h31 h40 h41
      push_cast at hrec
      have hcr : (m.c : ℝ) ≤ 0 := by exact_mod_cast hc.1
      have hdom := hml.2.2.1 hc.2
      have hdiff : (m.c : ℝ) * x2 ≤ (m.c : ℝ) * (x0 ^ m.e0 * x1 ^ m.e1 * x2 ^ m.e2 * x3 ^ m.e3 * x4 ^ m.e4) := by
        nlinarith
      have hassoc : (m.c : ℝ) * (x0 ^ m.e0 * x1 ^ m.e1 * x2 ^ m.e2 * x3 ^ m.e3 * x4 ^ m.e4) =
          (m.c : ℝ) * x0 ^ m.e0 * x1 ^ m.e1 * x2 ^ m.e2 * x3 ^ m.e3 * x4 ^ m.e4 := by ring
      linarith
    | 3 =>
      simp only [checkTagged5Go] at hchk
      split_ifs at hchk with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hrec := ih b0 b1 b2 (b3 + m.c) b4 bh2 hchk h00 h01 h10 h11 h20 h21 h30 h31 h40 h41
      push_cast at hrec
      have hcr : (m.c : ℝ) ≤ 0 := by exact_mod_cast hc.1
      have hdom := hml.2.2.2.1 hc.2
      have hdiff : (m.c : ℝ) * x3 ≤ (m.c : ℝ) * (x0 ^ m.e0 * x1 ^ m.e1 * x2 ^ m.e2 * x3 ^ m.e3 * x4 ^ m.e4) := by
        nlinarith
      have hassoc : (m.c : ℝ) * (x0 ^ m.e0 * x1 ^ m.e1 * x2 ^ m.e2 * x3 ^ m.e3 * x4 ^ m.e4) =
          (m.c : ℝ) * x0 ^ m.e0 * x1 ^ m.e1 * x2 ^ m.e2 * x3 ^ m.e3 * x4 ^ m.e4 := by ring
      linarith
    | 4 =>
      simp only [checkTagged5Go] at hchk
      split_ifs at hchk with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hrec := ih b0 b1 b2 b3 (b4 + m.c) bh2 hchk h00 h01 h10 h11 h20 h21 h30 h31 h40 h41
      push_cast at hrec
      have hcr : (m.c : ℝ) ≤ 0 := by exact_mod_cast hc.1
      have hdom := hml.2.2.2.2.1 hc.2
      have hdiff : (m.c : ℝ) * x4 ≤ (m.c : ℝ) * (x0 ^ m.e0 * x1 ^ m.e1 * x2 ^ m.e2 * x3 ^ m.e3 * x4 ^ m.e4) := by
        nlinarith
      have hassoc : (m.c : ℝ) * (x0 ^ m.e0 * x1 ^ m.e1 * x2 ^ m.e2 * x3 ^ m.e3 * x4 ^ m.e4) =
          (m.c : ℝ) * x0 ^ m.e0 * x1 ^ m.e1 * x2 ^ m.e2 * x3 ^ m.e3 * x4 ^ m.e4 := by ring
      linarith
    | 5 =>
      simp only [checkTagged5Go] at hchk
      split_ifs at hchk with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hrec := ih b0 b1 b2 b3 b4 (bh2 + m.c) hchk h00 h01 h10 h11 h20 h21 h30 h31 h40 h41
      push_cast at hrec
      have hcr : (m.c : ℝ) ≤ 0 := by exact_mod_cast hc.1
      have hdom := hml.2.2.2.2.2 hc.2
      have hdiff : (m.c : ℝ) * x0 ^ 2 ≤ (m.c : ℝ) * (x0 ^ m.e0 * x1 ^ m.e1 * x2 ^ m.e2 * x3 ^ m.e3 * x4 ^ m.e4) := by
        nlinarith
      have hassoc : (m.c : ℝ) * (x0 ^ m.e0 * x1 ^ m.e1 * x2 ^ m.e2 * x3 ^ m.e3 * x4 ^ m.e4) =
          (m.c : ℝ) * x0 ^ m.e0 * x1 ^ m.e1 * x2 ^ m.e2 * x3 ^ m.e3 * x4 ^ m.e4 := by ring
      linarith
    | 7 | 8 | 9 | 16 | _ + 17 =>
      simp only [checkTagged5Go] at hchk; cases hchk

theorem checkTagged5_sound {ms : List (Mono5 × Nat)} (hchk : checkTagged5 ms = true)
    {x0 x1 x2 x3 x4 : ℝ}
    (h00 : 0 ≤ x0) (h01 : x0 ≤ 1) (h10 : 0 ≤ x1) (h11 : x1 ≤ 1)
    (h20 : 0 ≤ x2) (h21 : x2 ≤ 1) (h30 : 0 ≤ x3) (h31 : x3 ≤ 1)
    (h40 : 0 ≤ x4) (h41 : x4 ≤ 1) :
    0 ≤ evalTagged5 ms x0 x1 x2 x3 x4 := by
  have h := checkTagged5Go_sound ms 0 0 0 0 0 0 hchk h00 h01 h10 h11 h20 h21 h30 h31 h40 h41
  simpa using h

/-- Rank-1 corner dual polynomial numerator `Wbar^2 * (L_rank1 - 3/32)` for any pair `(i, j)`. -/
def cornerPNum (i j : Fin 4) (h d2 d3 : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  let muMean := (h + 2 * d2 + 3 * d3) / 4
  let mt : Fin 4 → ℝ := fun m => muOfGaps h d2 d3 m - muMean
  let W : Fin 4 → ℝ := fun m => if m = i ∨ m = j then 39 / 100 else 11 / 100
  let Wbar := ∑ m : Fin 4, p m * W m
  let Nw : Fin 4 → ℝ := fun m => p m * W m - (11 / 100 : ℝ) * (p m - 1 / 4 - mt m)
  let fbar : Fin 4 → ℝ := fun m => (11 / 100 : ℝ) * (p m - 1 / 4 - mt m)
  let sumPW2 := ∑ m : Fin 4, p m * W m ^ 2
  let t1 := Wbar ^ 3 - Wbar * ∑ m : Fin 4, p m * W m * Nw m
  let t2 := Wbar ^ 2 * (-∑ m : Fin 4, fbar m * mt m)
  let t3 := Wbar ^ 2 * (-(50 / 11 : ℝ) * ∑ m : Fin 4, fbar m ^ 2)
  let t4 := -(1 / 2 : ℝ) * ∑ m : Fin 4,
    (p m * W m ^ 2 * (Wbar ^ 2 - 2 * Wbar * Nw m) + Nw m ^ 2 * sumPW2 - Wbar ^ 2 * fbar m ^ 2) / W m
  t1 + t2 + t3 + t4 - (3 / 32 : ℝ) * Wbar ^ 2

/-- **Rank-1 Corner Dual Soundness Lemma:**
For any `i ≠ j : Fin 4`, if `0 < Wbar`, `∀ m, 0 < Nw m`, and `0 ≤ cornerPNum i j h d2 d3 p`,
then `3 / 32 ≤ Phi4 (muOfGaps h d2 d3) p M`! -/
theorem rank1_corner_dual_sound {i j : Fin 4} (hij : i ≠ j) {h d2 d3 : ℝ}
    {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ} (hp : Simplex p) (hg : UnitGap M)
    (hNw : ∀ m : Fin 4,
      0 < p m * (if m = i ∨ m = j then (39 / 100 : ℝ) else 11 / 100) -
          (11 / 100 : ℝ) * (p m - 1 / 4 - (muOfGaps h d2 d3 m - (h + 2 * d2 + 3 * d3) / 4)))
    (hP : 0 ≤ cornerPNum i j h d2 d3 p) :
    (3 / 32 : ℝ) ≤ Phi4 (muOfGaps h d2 d3) p M := by
  let muMean := (h + 2 * d2 + 3 * d3) / 4
  let mt : Fin 4 → ℝ := fun m => muOfGaps h d2 d3 m - muMean
  let lam : Fin 4 → ℝ := fun m => if m = i ∨ m = j then 1 / 2 else 0
  let W : Fin 4 → ℝ := fun m => if m = i ∨ m = j then 39 / 100 else 11 / 100
  let Wbar := ∑ m : Fin 4, p m * W m
  let Nw : Fin 4 → ℝ := fun m => p m * W m - (11 / 100 : ℝ) * (p m - 1 / 4 - mt m)
  let fbar : Fin 4 → ℝ := fun m => (11 / 100 : ℝ) * (p m - 1 / 4 - mt m)
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.2
  have hmt_sum : ∑ m : Fin 4, mt m = 0 := by
    simp only [Fin.sum_univ_four, mt, muOfGaps, muMean, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
  have hNw_sum : ∑ m : Fin 4, Nw m = Wbar := by
    dsimp only [Nw, Wbar]
    simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hp.2, hmt_sum]
    ring
  have hWbar_pos : 0 < Wbar := by
    rw [← hNw_sum]; exact sum_pos (fun m _ => hNw m) ⟨0, mem_univ 0⟩
  have hlam : Simplex lam := by
    refine ⟨fun m => by dsimp only [lam]; split_ifs <;> norm_num, ?_⟩
    have : ∑ m : Fin 4, (if m = i ∨ m = j then (1 / 2 : ℝ) else 0) = 1 := by
      fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_four] <;> norm_num
    exact this
  have hW_eq : ∀ m : Fin 4, dualW lam m = W m := by
    intro m; unfold dualW; dsimp only [lam, W]; split_ifs <;> norm_num
  let F : Fin 4 → Fin 4 → ℝ := fun r s => W r * ((if r = s then (1 : ℝ) else 0) - Nw s / Wbar)
  have hFrow : ∀ r : Fin 4, ∑ s : Fin 4, F r s = 0 := by
    intro r
    dsimp only [F]
    rw [← mul_sum, sum_sub_distrib, ← sum_div, hNw_sum, div_self hWbar_pos.ne']
    have h1 : ∑ s : Fin 4, (if r = s then (1 : ℝ) else 0) = 1 := by
      simp [sum_ite_eq]
    rw [h1]; ring
  have hFoff : ∀ r s : Fin 4, r ≠ s → F r s ≤ 0 := by
    intro r s hrs
    simp only [F, hrs, ite_false, zero_sub]
    have hWr : 0 < W r := by dsimp only [W]; split_ifs <;> norm_num
    have hNws : 0 < Nw s := hNw s
    nlinarith [div_pos hNws hWbar_pos]
  have hfbar_eq : ∀ s : Fin 4, ∑ r : Fin 4, p r * F r s = fbar s := by
    intro s
    have h1 : ∀ r : Fin 4, p r * F r s = (if r = s then p s * W s else 0) - (p r * W r) * (Nw s / Wbar) := by
      intro r; dsimp only [F]; split_ifs with hrs
      · subst hrs; ring
      · ring
    simp_rw [h1, sum_sub_distrib, ← sum_mul]
    have h2 : ∑ r : Fin 4, (if r = s then p s * W s else 0) = p s * W s := by simp
    rw [h2]; change p s * W s - Wbar * (Nw s / Wbar) = fbar s
    rw [mul_div_cancel₀ _ hWbar_pos.ne']
    dsimp only [Nw, fbar]; ring
  have hpd := primal_dual_sound (mu := mt) (p := p) (lam := lam) (M := fun r s => M r s - muMean) (F := F)
    hp (fun r s hrs => by have := hg r s hrs; linarith) hlam hFoff hFrow
  rw [Phi4_shift (muOfGaps h d2 d3) p M muMean hp] at hpd
  -- Exact identity: Wbar^2 * (dualLB4 lam F mt p - 3/32) = cornerPNum i j h d2 d3 p!
  have hid : Wbar ^ 2 * (dualLB4 lam F mt p - 3 / 32) = cornerPNum i j h d2 d3 p := by
    unfold dualLB4 dualC dualQ cornerPNum
    simp_rw [hfbar_eq, hW_eq]
    -- Match each of the 4 terms cleanly
    have ht1 : Wbar ^ 2 * (∑ r : Fin 4, p r * F r r) =
        Wbar ^ 3 - Wbar * ∑ m : Fin 4, p m * W m * Nw m := by
      have hfr : ∀ r : Fin 4, p r * F r r = p r * W r - p r * W r * Nw r / Wbar := by
        intro r; simp only [F, ite_true]; ring
      simp_rw [hfr, sum_sub_distrib, ← sum_div]
      change Wbar ^ 2 * (Wbar - (∑ m : Fin 4, p m * W m * Nw m) / Wbar) = _
      field_simp [hWbar_pos.ne']
    have ht4 :
        Wbar ^ 2 * (-(1 / 2 : ℝ) * (∑ r : Fin 4, p r * ∑ s : Fin 4, F r s ^ 2 / W s) +
          ∑ s : Fin 4, (1 / (2 * W s)) * fbar s ^ 2) =
        -(1 / 2 : ℝ) * ∑ m : Fin 4,
          (p m * W m ^ 2 * (Wbar ^ 2 - 2 * Wbar * Nw m) + Nw m ^ 2 * (∑ r : Fin 4, p r * W r ^ 2) -
            Wbar ^ 2 * fbar m ^ 2) / W m := by
      have hcomm : (∑ r : Fin 4, p r * ∑ s : Fin 4, F r s ^ 2 / W s) =
          ∑ m : Fin 4, (∑ r : Fin 4, p r * F r m ^ 2) / W m := by
        simp_rw [mul_sum]; rw [sum_comm]
        refine sum_congr rfl fun m _ => ?_; rw [sum_div]
        refine sum_congr rfl fun r _ => by ring
      have hrm : ∀ m : Fin 4, Wbar ^ 2 * (∑ r : Fin 4, p r * F r m ^ 2) =
          p m * W m ^ 2 * (Wbar ^ 2 - 2 * Wbar * Nw m) + Nw m ^ 2 * (∑ r : Fin 4, p r * W r ^ 2) := by
        intro m
        have hterm : ∀ r : Fin 4, Wbar ^ 2 * (p r * F r m ^ 2) =
            (if r = m then p m * W m ^ 2 * (Wbar ^ 2 - 2 * Wbar * Nw m) else 0) +
            Nw m ^ 2 * (p r * W r ^ 2) := by
          intro r; dsimp only [F]; split_ifs with hrm'
          · subst hrm'; field_simp [hWbar_pos.ne']; ring
          · field_simp [hWbar_pos.ne']; ring
        rw [mul_sum]
        simp_rw [hterm, sum_add_distrib, ← mul_sum]
        simp
      have hcomb : ∀ m : Fin 4,
          Wbar ^ 2 * ((∑ r : Fin 4, p r * F r m ^ 2) / W m) - Wbar ^ 2 * ((1 / (2 * W m)) * fbar m ^ 2 * 2) =
          (p m * W m ^ 2 * (Wbar ^ 2 - 2 * Wbar * Nw m) + Nw m ^ 2 * (∑ r : Fin 4, p r * W r ^ 2) -
            Wbar ^ 2 * fbar m ^ 2) / W m := by
        intro m
        have hWm : W m ≠ 0 := by dsimp only [W]; split_ifs <;> norm_num
        rw [← mul_div_assoc, hrm m]
        field_simp [hWm]
      have hfinal :
          -(1 / 2 : ℝ) * (∑ m : Fin 4, Wbar ^ 2 * ((∑ r : Fin 4, p r * F r m ^ 2) / W m)) +
          ∑ m : Fin 4, Wbar ^ 2 * (1 / (2 * W m) * fbar m ^ 2) =
          -(1 / 2 : ℝ) * ∑ m : Fin 4,
            (Wbar ^ 2 * ((∑ r : Fin 4, p r * F r m ^ 2) / W m) - Wbar ^ 2 * ((1 / (2 * W m)) * fbar m ^ 2 * 2)) := by
        simp_rw [sum_sub_distrib, mul_sub, mul_sum]; congr 1
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun m _ => by ring
      have h1 : Wbar ^ 2 * (-(1 / 2 : ℝ) * ∑ m : Fin 4, (∑ r : Fin 4, p r * F r m ^ 2) / W m) =
          -(1 / 2 : ℝ) * ∑ m : Fin 4, Wbar ^ 2 * ((∑ r : Fin 4, p r * F r m ^ 2) / W m) := by
        rw [mul_left_comm, mul_sum]
      have h2 : Wbar ^ 2 * ∑ s : Fin 4, (1 / (2 * W s)) * fbar s ^ 2 =
          ∑ s : Fin 4, Wbar ^ 2 * ((1 / (2 * W s)) * fbar s ^ 2) := mul_sum _ _ _
      rw [hcomm, mul_add, h1, h2]
      simpa only [hcomb] using hfinal
    have hsp1 : (∑ r : Fin 4, p r * (F r r - (1 / 2 : ℝ) * ∑ s : Fin 4, F r s ^ 2 / W s)) =
        (∑ r : Fin 4, p r * F r r) - (1 / 2 : ℝ) * (∑ r : Fin 4, p r * ∑ s : Fin 4, F r s ^ 2 / W s) := by
      simp_rw [mul_sub, sum_sub_distrib, mul_left_comm (p _) (1 / 2 : ℝ), ← mul_sum]
    have hsp2 : (∑ s : Fin 4, (50 / 11 - 1 / (2 * W s)) * fbar s ^ 2) =
        (50 / 11 : ℝ) * (∑ s : Fin 4, fbar s ^ 2) - ∑ s : Fin 4, (1 / (2 * W s)) * fbar s ^ 2 := by
      simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]
    change Wbar ^ 2 *
      ((∑ r : Fin 4, p r * (F r r - (1 / 2 : ℝ) * ∑ s : Fin 4, F r s ^ 2 / W s)) -
        ∑ s : Fin 4, fbar s * mt s -
        ∑ s : Fin 4, (50 / 11 - 1 / (2 * W s)) * fbar s ^ 2 - 3 / 32) =
      (Wbar ^ 3 - Wbar * ∑ m : Fin 4, p m * W m * Nw m) +
      Wbar ^ 2 * (-∑ m : Fin 4, fbar m * mt m) +
      Wbar ^ 2 * (-(50 / 11 : ℝ) * ∑ m : Fin 4, fbar m ^ 2) +
      -(1 / 2 : ℝ) * ∑ m : Fin 4,
        (p m * W m ^ 2 * (Wbar ^ 2 - 2 * Wbar * Nw m) + Nw m ^ 2 * (∑ r : Fin 4, p r * W r ^ 2) -
          Wbar ^ 2 * fbar m ^ 2) / W m -
      3 / 32 * Wbar ^ 2
    rw [hsp1, hsp2]
    linarith only [ht1, ht4]
  have hge0 : 0 ≤ dualLB4 lam F mt p - 3 / 32 := by
    have hsq : 0 < Wbar ^ 2 := sq_pos_of_pos hWbar_pos
    nlinarith
  linarith

/-- Helper: exact polynomial match for a single corner `(i, j)` evaluated at rescaled coordinates `(x0..x4) ∈ [0, 1]^5`. -/
private lemma corner_poly_nonneg_of_eq {i j : Fin 4} {h d2 d3 : ℝ} {p : Fin 4 → ℝ}
    {scale : Int} {poly : List (Mono5 × Nat)} {x0 x1 x2 x3 x4 : ℝ}
    (heq : (scale : ℝ) * cornerPNum i j h d2 d3 p = evalTagged5 poly x0 x1 x2 x3 x4)
    (hscale : (0 : ℝ) < (scale : ℝ))
    (hchk : checkTagged5 poly = true)
    (hx00 : 0 ≤ x0) (hx01 : x0 ≤ 1) (hx10 : 0 ≤ x1) (hx11 : x1 ≤ 1)
    (hx20 : 0 ≤ x2) (hx21 : x2 ≤ 1) (hx30 : 0 ≤ x3) (hx31 : x3 ≤ 1)
    (hx40 : 0 ≤ x4) (hx41 : x4 ≤ 1) :
    0 ≤ cornerPNum i j h d2 d3 p := by
  have hpos := checkTagged5_sound hchk hx00 hx01 hx10 hx11 hx20 hx21 hx30 hx31 hx40 hx41
  rw [← heq] at hpos
  exact nonneg_of_mul_nonneg_right hpos hscale

private lemma corner_eq_0_1 (x0 x1 x2 x3 x4 : ℝ) :
    (cornerScale_0_1 : ℝ) * cornerPNum 0 1 (x0 / 5) (x1 / 20) (x2 / 10)
      ![1 / 4 + 11 / 25 * (x1 / 20 + (x2 / 10) / 2),
        1 - (1 / 4 + 11 / 25 * (x1 / 20 + (x2 / 10) / 2)) - x3 / 20 - x4 / 20,
        x3 / 20, x4 / 20] = evalTagged5 cornerPoly_0_1 x0 x1 x2 x3 x4 := by
  simp only [cornerScale_0_1, cornerPoly_0_1, cornerPNum, evalTagged5, evalMono5, Fin.sum_univ_four,
    muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num [Fin.ext_iff]; ring

private lemma corner_eq_0_2 (x0 x1 x2 x3 x4 : ℝ) :
    (cornerScale_0_2 : ℝ) * cornerPNum 0 2 (x0 / 5) (x1 / 20) (x2 / 10)
      ![1 / 4 + 11 / 25 * (x1 / 20 + (x2 / 10) / 2),
        x3 / 20,
        1 - (1 / 4 + 11 / 25 * (x1 / 20 + (x2 / 10) / 2)) - x3 / 20 - x4 / 20,
        x4 / 20] = evalTagged5 cornerPoly_0_2 x0 x1 x2 x3 x4 := by
  simp only [cornerScale_0_2, cornerPoly_0_2, cornerPNum, evalTagged5, evalMono5, Fin.sum_univ_four,
    muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num [Fin.ext_iff]; ring

private lemma corner_eq_0_3 (x0 x1 x2 x3 x4 : ℝ) :
    (cornerScale_0_3 : ℝ) * cornerPNum 0 3 (x0 / 5) (x1 / 20) (x2 / 10)
      ![1 / 4 + 11 / 25 * (x1 / 20 + (x2 / 10) / 2),
        x3 / 20, x4 / 20,
        1 - (1 / 4 + 11 / 25 * (x1 / 20 + (x2 / 10) / 2)) - x3 / 20 - x4 / 20] =
      evalTagged5 cornerPoly_0_3 x0 x1 x2 x3 x4 := by
  simp only [cornerScale_0_3, cornerPoly_0_3, cornerPNum, evalTagged5, evalMono5, Fin.sum_univ_four,
    muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num [Fin.ext_iff]; ring

private lemma corner_eq_1_0 (x0 x1 x2 x3 x4 : ℝ) :
    (cornerScale_1_0 : ℝ) * cornerPNum 1 0 (x0 / 5) (x1 / 20) (x2 / 10)
      ![1 - (1 / 4 + 13 / 25 * (x0 / 5 + x1 / 20 + (x2 / 10) / 2)) - x3 / 20 - x4 / 20,
        1 / 4 + 13 / 25 * (x0 / 5 + x1 / 20 + (x2 / 10) / 2),
        x3 / 20, x4 / 20] = evalTagged5 cornerPoly_1_0 x0 x1 x2 x3 x4 := by
  simp only [cornerScale_1_0, cornerPoly_1_0, cornerPNum, evalTagged5, evalMono5, Fin.sum_univ_four,
    muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num [Fin.ext_iff]; ring

private lemma corner_eq_1_2 (x0 x1 x2 x3 x4 : ℝ) :
    (cornerScale_1_2 : ℝ) * cornerPNum 1 2 (x0 / 5) (x1 / 20) (x2 / 10)
      ![x3 / 20,
        1 / 4 + 13 / 25 * (x0 / 5 + x1 / 20 + (x2 / 10) / 2),
        1 - (1 / 4 + 13 / 25 * (x0 / 5 + x1 / 20 + (x2 / 10) / 2)) - x3 / 20 - x4 / 20,
        x4 / 20] = evalTagged5 cornerPoly_1_2 x0 x1 x2 x3 x4 := by
  simp only [cornerScale_1_2, cornerPoly_1_2, cornerPNum, evalTagged5, evalMono5, Fin.sum_univ_four,
    muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num [Fin.ext_iff]; ring

private lemma corner_eq_1_3 (x0 x1 x2 x3 x4 : ℝ) :
    (cornerScale_1_3 : ℝ) * cornerPNum 1 3 (x0 / 5) (x1 / 20) (x2 / 10)
      ![x3 / 20,
        1 / 4 + 13 / 25 * (x0 / 5 + x1 / 20 + (x2 / 10) / 2),
        x4 / 20,
        1 - (1 / 4 + 13 / 25 * (x0 / 5 + x1 / 20 + (x2 / 10) / 2)) - x3 / 20 - x4 / 20] =
      evalTagged5 cornerPoly_1_3 x0 x1 x2 x3 x4 := by
  simp only [cornerScale_1_3, cornerPoly_1_3, cornerPNum, evalTagged5, evalMono5, Fin.sum_univ_four,
    muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num [Fin.ext_iff]; ring

private lemma corner_eq_2_0 (x0 x1 x2 x3 x4 : ℝ) :
    (cornerScale_2_0 : ℝ) * cornerPNum 2 0 (x0 / 5) (x1 / 20) (x2 / 10)
      ![1 - (1 / 4 + 13 / 25 * (x0 / 5 + x1 / 20 + (x2 / 10) / 2)) - x3 / 20 - x4 / 20,
        x3 / 20,
        1 / 4 + 13 / 25 * (x0 / 5 + x1 / 20 + (x2 / 10) / 2),
        x4 / 20] = evalTagged5 cornerPoly_2_0 x0 x1 x2 x3 x4 := by
  simp only [cornerScale_2_0, cornerPoly_2_0, cornerPNum, evalTagged5, evalMono5, Fin.sum_univ_four,
    muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num [Fin.ext_iff]; ring

private lemma corner_eq_2_1 (x0 x1 x2 x3 x4 : ℝ) :
    (cornerScale_2_1 : ℝ) * cornerPNum 2 1 (x0 / 5) (x1 / 20) (x2 / 10)
      ![x3 / 20,
        1 - (1 / 4 + 13 / 25 * (x0 / 5 + x1 / 20 + (x2 / 10) / 2)) - x3 / 20 - x4 / 20,
        1 / 4 + 13 / 25 * (x0 / 5 + x1 / 20 + (x2 / 10) / 2),
        x4 / 20] = evalTagged5 cornerPoly_2_1 x0 x1 x2 x3 x4 := by
  simp only [cornerScale_2_1, cornerPoly_2_1, cornerPNum, evalTagged5, evalMono5, Fin.sum_univ_four,
    muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num [Fin.ext_iff]; ring

private lemma corner_eq_2_3 (x0 x1 x2 x3 x4 : ℝ) :
    (cornerScale_2_3 : ℝ) * cornerPNum 2 3 (x0 / 5) (x1 / 20) (x2 / 10)
      ![x3 / 20, x4 / 20,
        1 / 4 + 13 / 25 * (x0 / 5 + x1 / 20 + (x2 / 10) / 2),
        1 - (1 / 4 + 13 / 25 * (x0 / 5 + x1 / 20 + (x2 / 10) / 2)) - x3 / 20 - x4 / 20] =
      evalTagged5 cornerPoly_2_3 x0 x1 x2 x3 x4 := by
  simp only [cornerScale_2_3, cornerPoly_2_3, cornerPNum, evalTagged5, evalMono5, Fin.sum_univ_four,
    muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num [Fin.ext_iff]; ring

private lemma corner_eq_3_0 (x0 x1 x2 x3 x4 : ℝ) :
    (cornerScale_3_0 : ℝ) * cornerPNum 3 0 (x0 / 5) (x1 / 20) (x2 / 10)
      ![1 - (1 / 4 + 13 / 25 * (x0 / 5 + x1 / 20 + (x2 / 10) / 2)) - x3 / 20 - x4 / 20,
        x3 / 20, x4 / 20,
        1 / 4 + 13 / 25 * (x0 / 5 + x1 / 20 + (x2 / 10) / 2)] =
      evalTagged5 cornerPoly_3_0 x0 x1 x2 x3 x4 := by
  simp only [cornerScale_3_0, cornerPoly_3_0, cornerPNum, evalTagged5, evalMono5, Fin.sum_univ_four,
    muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num [Fin.ext_iff]; ring

private lemma corner_eq_3_1 (x0 x1 x2 x3 x4 : ℝ) :
    (cornerScale_3_1 : ℝ) * cornerPNum 3 1 (x0 / 5) (x1 / 20) (x2 / 10)
      ![x3 / 20,
        1 - (1 / 4 + 13 / 25 * (x0 / 5 + x1 / 20 + (x2 / 10) / 2)) - x3 / 20 - x4 / 20,
        x4 / 20,
        1 / 4 + 13 / 25 * (x0 / 5 + x1 / 20 + (x2 / 10) / 2)] =
      evalTagged5 cornerPoly_3_1 x0 x1 x2 x3 x4 := by
  simp only [cornerScale_3_1, cornerPoly_3_1, cornerPNum, evalTagged5, evalMono5, Fin.sum_univ_four,
    muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num [Fin.ext_iff]; ring

private lemma corner_eq_3_2 (x0 x1 x2 x3 x4 : ℝ) :
    (cornerScale_3_2 : ℝ) * cornerPNum 3 2 (x0 / 5) (x1 / 20) (x2 / 10)
      ![x3 / 20, x4 / 20,
        1 - (1 / 4 + 13 / 25 * (x0 / 5 + x1 / 20 + (x2 / 10) / 2)) - x3 / 20 - x4 / 20,
        1 / 4 + 13 / 25 * (x0 / 5 + x1 / 20 + (x2 / 10) / 2)] =
      evalTagged5 cornerPoly_3_2 x0 x1 x2 x3 x4 := by
  simp only [cornerScale_3_2, cornerPoly_3_2, cornerPNum, evalTagged5, evalMono5, Fin.sum_univ_four,
    muOfGaps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num [Fin.ext_iff]; ring

set_option maxHeartbeats 1200000 in
/-- **Part 5 Master Theorem (All 12 Origin Corner Balls):**
For EVERY ordered pair `i ≠ j : Fin 4`, EVERY gap vector `(h, d2, d3) ∈ [0, 1/5] × [0, 1/20] × [0, 1/10]`,
and EVERY `p ∈ Δ_4` on Slice `i` (`p i = c_i(μ)`) whose two non-`{i, j}` weights are `≤ 1/20`,
`3 / 32 ≤ Phi4 (muOfGaps h d2 d3) p M`! -/
theorem part5_all_12_corner_balls {i j : Fin 4} (hij : i ≠ j) {h d2 d3 : ℝ}
    {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 5) (hd20 : 0 ≤ d2) (hd21 : d2 ≤ 1 / 20)
    (hd30 : 0 ≤ d3) (hd31 : d3 ≤ 1 / 10)
    (hp : Simplex p) (hg : UnitGap M)
    (hpi : p i = if i = 0 then c1Of d2 d3 else aOf h d2 d3)
    (hoth : ∀ m : Fin 4, m ≠ i → m ≠ j → p m ≤ 1 / 20) :
    (3 / 32 : ℝ) ≤ Phi4 (muOfGaps h d2 d3) p M := by
  have hc1_eq : c1Of d2 d3 = 1 / 4 + 11 / 25 * (d2 + d3 / 2) := by
    unfold c1Of; exact min_eq_left (by linarith)
  have ha_eq : aOf h d2 d3 = 1 / 4 + 13 / 25 * (h + d2 + d3 / 2) := by
    unfold aOf; exact min_eq_left (by linarith)
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.2
  have hpi_bd : 1 / 4 ≤ p i ∧ p i ≤ 203 / 500 := by
    by_cases hi0 : i = 0
    · rw [hi0]; simp only [hi0, ite_true, hc1_eq] at hpi; constructor <;> linarith
    · simp only [hi0, ite_false, ha_eq] at hpi; constructor <;> linarith
  have hpj_ge : 1 / 4 ≤ p j := by
    have hrest : ∑ m ∈ univ.erase i |>.erase j, p m ≤ 1 / 10 := by
      have hcard : ((univ.erase i).erase j).card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
            card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      calc
        ∑ m ∈ (univ.erase i).erase j, p m ≤ ∑ _m ∈ (univ.erase i).erase j, (1 / 20 : ℝ) :=
          sum_le_sum fun m hm => by
            simp only [mem_erase, mem_univ, and_true] at hm
            exact hoth m hm.2 hm.1
        _ = (2 : ℝ) * (1 / 20 : ℝ) := by rw [sum_const, hcard, nsmul_eq_mul]; norm_num
        _ = 1 / 10 := by norm_num
    have hsplit : p i + p j + ∑ m ∈ (univ.erase i).erase j, p m = 1 := by
      rw [← hp.2]
      have h1 := add_sum_erase univ p (mem_univ i)
      have h2 := add_sum_erase (univ.erase i) p (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
      linarith
    linarith
  have hNw : ∀ m : Fin 4,
      0 < p m * (if m = i ∨ m = j then (39 / 100 : ℝ) else 11 / 100) -
          (11 / 100 : ℝ) * (p m - 1 / 4 - (muOfGaps h d2 d3 m - (h + 2 * d2 + 3 * d3) / 4)) := by
    intro m
    have hmt_lo : -(3 / 20 : ℝ) ≤ muOfGaps h d2 d3 m - (h + 2 * d2 + 3 * d3) / 4 := by
      match m with
      | 0 => simp only [muOfGaps, Matrix.cons_val_zero]; linarith
      | 1 => simp only [muOfGaps, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
      | 2 => simp only [muOfGaps, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; linarith
      | 3 => simp only [muOfGaps, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; linarith
    split_ifs with hm
    · have hpm : 1 / 4 ≤ p m := by rcases hm with rfl | rfl; exact hpi_bd.1; exact hpj_ge
      linarith
    · linarith
  apply rank1_corner_dual_sound hij hp hg hNw
  have hx0_0 : 0 ≤ 5 * h := by linarith
  have hx0_1 : 5 * h ≤ 1 := by linarith
  have hx1_0 : 0 ≤ 20 * d2 := by linarith
  have hx1_1 : 20 * d2 ≤ 1 := by linarith
  have hx2_0 : 0 ≤ 10 * d3 := by linarith
  have hx2_1 : 10 * d3 ≤ 1 := by linarith
  have hh_eq : h = (5 * h) / 5 := by ring
  have hd2_eq : d2 = (20 * d2) / 20 := by ring
  have hd3_eq : d3 = (10 * d3) / 10 := by ring
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact False.elim (hij rfl)
  | 0, 1 =>
    simp only [↓reduceIte, hc1_eq] at hpi
    have hpv : p = ![1 / 4 + 11 / 25 * ((20 * d2) / 20 + ((10 * d3) / 10) / 2),
        1 - (1 / 4 + 11 / 25 * ((20 * d2) / 20 + ((10 * d3) / 10) / 2)) - (20 * p 2) / 20 - (20 * p 3) / 20,
        (20 * p 2) / 20, (20 * p 3) / 20] := by
      ext m; fin_cases m <;> simp <;> linarith
    have heq : (cornerScale_0_1 : ℝ) * cornerPNum 0 1 h d2 d3 p =
        evalTagged5 cornerPoly_0_1 (5 * h) (20 * d2) (10 * d3) (20 * p 2) (20 * p 3) := by
      conv_lhs => rw [hh_eq, hd2_eq, hd3_eq, hpv]
      exact corner_eq_0_1 _ _ _ _ _
    exact corner_poly_nonneg_of_eq heq (by unfold cornerScale_0_1; norm_num) ok_corner_0_1
      hx0_0 hx0_1 hx1_0 hx1_1 hx2_0 hx2_1 (by linarith [hp.1 2]) (by linarith [hoth 2 (by decide) (by decide)])
      (by linarith [hp.1 3]) (by linarith [hoth 3 (by decide) (by decide)])
  | 0, 2 =>
    simp only [↓reduceIte, hc1_eq] at hpi
    have hpv : p = ![1 / 4 + 11 / 25 * ((20 * d2) / 20 + ((10 * d3) / 10) / 2),
        (20 * p 1) / 20,
        1 - (1 / 4 + 11 / 25 * ((20 * d2) / 20 + ((10 * d3) / 10) / 2)) - (20 * p 1) / 20 - (20 * p 3) / 20,
        (20 * p 3) / 20] := by
      ext m; fin_cases m <;> simp <;> linarith
    have heq : (cornerScale_0_2 : ℝ) * cornerPNum 0 2 h d2 d3 p =
        evalTagged5 cornerPoly_0_2 (5 * h) (20 * d2) (10 * d3) (20 * p 1) (20 * p 3) := by
      conv_lhs => rw [hh_eq, hd2_eq, hd3_eq, hpv]
      exact corner_eq_0_2 _ _ _ _ _
    exact corner_poly_nonneg_of_eq heq (by unfold cornerScale_0_2; norm_num) ok_corner_0_2
      hx0_0 hx0_1 hx1_0 hx1_1 hx2_0 hx2_1 (by linarith [hp.1 1]) (by linarith [hoth 1 (by decide) (by decide)])
      (by linarith [hp.1 3]) (by linarith [hoth 3 (by decide) (by decide)])
  | 0, 3 =>
    simp only [↓reduceIte, hc1_eq] at hpi
    have hpv : p = ![1 / 4 + 11 / 25 * ((20 * d2) / 20 + ((10 * d3) / 10) / 2),
        (20 * p 1) / 20, (20 * p 2) / 20,
        1 - (1 / 4 + 11 / 25 * ((20 * d2) / 20 + ((10 * d3) / 10) / 2)) - (20 * p 1) / 20 - (20 * p 2) / 20] := by
      ext m; fin_cases m <;> simp <;> linarith
    have heq : (cornerScale_0_3 : ℝ) * cornerPNum 0 3 h d2 d3 p =
        evalTagged5 cornerPoly_0_3 (5 * h) (20 * d2) (10 * d3) (20 * p 1) (20 * p 2) := by
      conv_lhs => rw [hh_eq, hd2_eq, hd3_eq, hpv]
      exact corner_eq_0_3 _ _ _ _ _
    exact corner_poly_nonneg_of_eq heq (by unfold cornerScale_0_3; norm_num) ok_corner_0_3
      hx0_0 hx0_1 hx1_0 hx1_1 hx2_0 hx2_1 (by linarith [hp.1 1]) (by linarith [hoth 1 (by decide) (by decide)])
      (by linarith [hp.1 2]) (by linarith [hoth 2 (by decide) (by decide)])
  | 1, 0 =>
    simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, ha_eq] at hpi
    have hpv : p = ![1 - (1 / 4 + 13 / 25 * ((5 * h) / 5 + (20 * d2) / 20 + ((10 * d3) / 10) / 2)) - (20 * p 2) / 20 - (20 * p 3) / 20,
        1 / 4 + 13 / 25 * ((5 * h) / 5 + (20 * d2) / 20 + ((10 * d3) / 10) / 2),
        (20 * p 2) / 20, (20 * p 3) / 20] := by
      ext m; fin_cases m <;> simp <;> linarith
    have heq : (cornerScale_1_0 : ℝ) * cornerPNum 1 0 h d2 d3 p =
        evalTagged5 cornerPoly_1_0 (5 * h) (20 * d2) (10 * d3) (20 * p 2) (20 * p 3) := by
      conv_lhs => rw [hh_eq, hd2_eq, hd3_eq, hpv]
      exact corner_eq_1_0 _ _ _ _ _
    exact corner_poly_nonneg_of_eq heq (by unfold cornerScale_1_0; norm_num) ok_corner_1_0
      hx0_0 hx0_1 hx1_0 hx1_1 hx2_0 hx2_1 (by linarith [hp.1 2]) (by linarith [hoth 2 (by decide) (by decide)])
      (by linarith [hp.1 3]) (by linarith [hoth 3 (by decide) (by decide)])
  | 1, 2 =>
    simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, ha_eq] at hpi
    have hpv : p = ![(20 * p 0) / 20,
        1 / 4 + 13 / 25 * ((5 * h) / 5 + (20 * d2) / 20 + ((10 * d3) / 10) / 2),
        1 - (1 / 4 + 13 / 25 * ((5 * h) / 5 + (20 * d2) / 20 + ((10 * d3) / 10) / 2)) - (20 * p 0) / 20 - (20 * p 3) / 20,
        (20 * p 3) / 20] := by
      ext m; fin_cases m <;> simp <;> linarith
    have heq : (cornerScale_1_2 : ℝ) * cornerPNum 1 2 h d2 d3 p =
        evalTagged5 cornerPoly_1_2 (5 * h) (20 * d2) (10 * d3) (20 * p 0) (20 * p 3) := by
      conv_lhs => rw [hh_eq, hd2_eq, hd3_eq, hpv]
      exact corner_eq_1_2 _ _ _ _ _
    exact corner_poly_nonneg_of_eq heq (by unfold cornerScale_1_2; norm_num) ok_corner_1_2
      hx0_0 hx0_1 hx1_0 hx1_1 hx2_0 hx2_1 (by linarith [hp.1 0]) (by linarith [hoth 0 (by decide) (by decide)])
      (by linarith [hp.1 3]) (by linarith [hoth 3 (by decide) (by decide)])
  | 1, 3 =>
    simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, ha_eq] at hpi
    have hpv : p = ![(20 * p 0) / 20,
        1 / 4 + 13 / 25 * ((5 * h) / 5 + (20 * d2) / 20 + ((10 * d3) / 10) / 2),
        (20 * p 2) / 20,
        1 - (1 / 4 + 13 / 25 * ((5 * h) / 5 + (20 * d2) / 20 + ((10 * d3) / 10) / 2)) - (20 * p 0) / 20 - (20 * p 2) / 20] := by
      ext m; fin_cases m <;> simp <;> linarith
    have heq : (cornerScale_1_3 : ℝ) * cornerPNum 1 3 h d2 d3 p =
        evalTagged5 cornerPoly_1_3 (5 * h) (20 * d2) (10 * d3) (20 * p 0) (20 * p 2) := by
      conv_lhs => rw [hh_eq, hd2_eq, hd3_eq, hpv]
      exact corner_eq_1_3 _ _ _ _ _
    exact corner_poly_nonneg_of_eq heq (by unfold cornerScale_1_3; norm_num) ok_corner_1_3
      hx0_0 hx0_1 hx1_0 hx1_1 hx2_0 hx2_1 (by linarith [hp.1 0]) (by linarith [hoth 0 (by decide) (by decide)])
      (by linarith [hp.1 2]) (by linarith [hoth 2 (by decide) (by decide)])
  | 2, 0 =>
    simp only [show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, ha_eq] at hpi
    have hpv : p = ![1 - (1 / 4 + 13 / 25 * ((5 * h) / 5 + (20 * d2) / 20 + ((10 * d3) / 10) / 2)) - (20 * p 1) / 20 - (20 * p 3) / 20,
        (20 * p 1) / 20,
        1 / 4 + 13 / 25 * ((5 * h) / 5 + (20 * d2) / 20 + ((10 * d3) / 10) / 2),
        (20 * p 3) / 20] := by
      ext m; fin_cases m <;> simp <;> linarith
    have heq : (cornerScale_2_0 : ℝ) * cornerPNum 2 0 h d2 d3 p =
        evalTagged5 cornerPoly_2_0 (5 * h) (20 * d2) (10 * d3) (20 * p 1) (20 * p 3) := by
      conv_lhs => rw [hh_eq, hd2_eq, hd3_eq, hpv]
      exact corner_eq_2_0 _ _ _ _ _
    exact corner_poly_nonneg_of_eq heq (by unfold cornerScale_2_0; norm_num) ok_corner_2_0
      hx0_0 hx0_1 hx1_0 hx1_1 hx2_0 hx2_1 (by linarith [hp.1 1]) (by linarith [hoth 1 (by decide) (by decide)])
      (by linarith [hp.1 3]) (by linarith [hoth 3 (by decide) (by decide)])
  | 2, 1 =>
    simp only [show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, ha_eq] at hpi
    have hpv : p = ![(20 * p 0) / 20,
        1 - (1 / 4 + 13 / 25 * ((5 * h) / 5 + (20 * d2) / 20 + ((10 * d3) / 10) / 2)) - (20 * p 0) / 20 - (20 * p 3) / 20,
        1 / 4 + 13 / 25 * ((5 * h) / 5 + (20 * d2) / 20 + ((10 * d3) / 10) / 2),
        (20 * p 3) / 20] := by
      ext m; fin_cases m <;> simp <;> linarith
    have heq : (cornerScale_2_1 : ℝ) * cornerPNum 2 1 h d2 d3 p =
        evalTagged5 cornerPoly_2_1 (5 * h) (20 * d2) (10 * d3) (20 * p 0) (20 * p 3) := by
      conv_lhs => rw [hh_eq, hd2_eq, hd3_eq, hpv]
      exact corner_eq_2_1 _ _ _ _ _
    exact corner_poly_nonneg_of_eq heq (by unfold cornerScale_2_1; norm_num) ok_corner_2_1
      hx0_0 hx0_1 hx1_0 hx1_1 hx2_0 hx2_1 (by linarith [hp.1 0]) (by linarith [hoth 0 (by decide) (by decide)])
      (by linarith [hp.1 3]) (by linarith [hoth 3 (by decide) (by decide)])
  | 2, 3 =>
    simp only [show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, ha_eq] at hpi
    have hpv : p = ![(20 * p 0) / 20, (20 * p 1) / 20,
        1 / 4 + 13 / 25 * ((5 * h) / 5 + (20 * d2) / 20 + ((10 * d3) / 10) / 2),
        1 - (1 / 4 + 13 / 25 * ((5 * h) / 5 + (20 * d2) / 20 + ((10 * d3) / 10) / 2)) - (20 * p 0) / 20 - (20 * p 1) / 20] := by
      ext m; fin_cases m <;> simp <;> linarith
    have heq : (cornerScale_2_3 : ℝ) * cornerPNum 2 3 h d2 d3 p =
        evalTagged5 cornerPoly_2_3 (5 * h) (20 * d2) (10 * d3) (20 * p 0) (20 * p 1) := by
      conv_lhs => rw [hh_eq, hd2_eq, hd3_eq, hpv]
      exact corner_eq_2_3 _ _ _ _ _
    exact corner_poly_nonneg_of_eq heq (by unfold cornerScale_2_3; norm_num) ok_corner_2_3
      hx0_0 hx0_1 hx1_0 hx1_1 hx2_0 hx2_1 (by linarith [hp.1 0]) (by linarith [hoth 0 (by decide) (by decide)])
      (by linarith [hp.1 1]) (by linarith [hoth 1 (by decide) (by decide)])
  | 3, 0 =>
    simp only [show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte, ha_eq] at hpi
    have hpv : p = ![1 - (1 / 4 + 13 / 25 * ((5 * h) / 5 + (20 * d2) / 20 + ((10 * d3) / 10) / 2)) - (20 * p 1) / 20 - (20 * p 2) / 20,
        (20 * p 1) / 20, (20 * p 2) / 20,
        1 / 4 + 13 / 25 * ((5 * h) / 5 + (20 * d2) / 20 + ((10 * d3) / 10) / 2)] := by
      ext m; fin_cases m <;> simp <;> linarith
    have heq : (cornerScale_3_0 : ℝ) * cornerPNum 3 0 h d2 d3 p =
        evalTagged5 cornerPoly_3_0 (5 * h) (20 * d2) (10 * d3) (20 * p 1) (20 * p 2) := by
      conv_lhs => rw [hh_eq, hd2_eq, hd3_eq, hpv]
      exact corner_eq_3_0 _ _ _ _ _
    exact corner_poly_nonneg_of_eq heq (by unfold cornerScale_3_0; norm_num) ok_corner_3_0
      hx0_0 hx0_1 hx1_0 hx1_1 hx2_0 hx2_1 (by linarith [hp.1 1]) (by linarith [hoth 1 (by decide) (by decide)])
      (by linarith [hp.1 2]) (by linarith [hoth 2 (by decide) (by decide)])
  | 3, 1 =>
    simp only [show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte, ha_eq] at hpi
    have hpv : p = ![(20 * p 0) / 20,
        1 - (1 / 4 + 13 / 25 * ((5 * h) / 5 + (20 * d2) / 20 + ((10 * d3) / 10) / 2)) - (20 * p 0) / 20 - (20 * p 2) / 20,
        (20 * p 2) / 20,
        1 / 4 + 13 / 25 * ((5 * h) / 5 + (20 * d2) / 20 + ((10 * d3) / 10) / 2)] := by
      ext m; fin_cases m <;> simp <;> linarith
    have heq : (cornerScale_3_1 : ℝ) * cornerPNum 3 1 h d2 d3 p =
        evalTagged5 cornerPoly_3_1 (5 * h) (20 * d2) (10 * d3) (20 * p 0) (20 * p 2) := by
      conv_lhs => rw [hh_eq, hd2_eq, hd3_eq, hpv]
      exact corner_eq_3_1 _ _ _ _ _
    exact corner_poly_nonneg_of_eq heq (by unfold cornerScale_3_1; norm_num) ok_corner_3_1
      hx0_0 hx0_1 hx1_0 hx1_1 hx2_0 hx2_1 (by linarith [hp.1 0]) (by linarith [hoth 0 (by decide) (by decide)])
      (by linarith [hp.1 2]) (by linarith [hoth 2 (by decide) (by decide)])
  | 3, 2 =>
    simp only [show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte, ha_eq] at hpi
    have hpv : p = ![(20 * p 0) / 20, (20 * p 1) / 20,
        1 - (1 / 4 + 13 / 25 * ((5 * h) / 5 + (20 * d2) / 20 + ((10 * d3) / 10) / 2)) - (20 * p 0) / 20 - (20 * p 1) / 20,
        1 / 4 + 13 / 25 * ((5 * h) / 5 + (20 * d2) / 20 + ((10 * d3) / 10) / 2)] := by
      ext m; fin_cases m <;> simp <;> linarith
    have heq : (cornerScale_3_2 : ℝ) * cornerPNum 3 2 h d2 d3 p =
        evalTagged5 cornerPoly_3_2 (5 * h) (20 * d2) (10 * d3) (20 * p 0) (20 * p 1) := by
      conv_lhs => rw [hh_eq, hd2_eq, hd3_eq, hpv]
      exact corner_eq_3_2 _ _ _ _ _
    exact corner_poly_nonneg_of_eq heq (by unfold cornerScale_3_2; norm_num) ok_corner_3_2
      hx0_0 hx0_1 hx1_0 hx1_1 hx2_0 hx2_1 (by linarith [hp.1 0]) (by linarith [hoth 0 (by decide) (by decide)])
      (by linarith [hp.1 1]) (by linarith [hoth 1 (by decide) (by decide)])

end K4

end GaussianBAI
end