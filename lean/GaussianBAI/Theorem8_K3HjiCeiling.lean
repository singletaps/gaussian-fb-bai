module

public import GaussianBAI.Theorem3_K3LowerBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Theorem 8 (Barrier Theorem A): Exact 3-Label Class-Score HJI Ceiling `D_HJI(f_3) = 125/1152`

We formalize the COMPLETE finite-`N` deterministic minimax Bellman recursion on the truncated
unit-gap matrix class `AdmMat R := { M | UnitGap M ∧ ∀ i j, |M i j| ≤ R }` (`R ≥ 2`):
1. **Lemma 3 (Exact Moat Lemma)** (`exact_moat_lemma`): on `{w ∈ Δ_3 : w_3 = 1/6}`,
   explicit unit-gap matrix `moatM d` (`|d| ≤ 5/12`) with entries in `[-51/200, 1]` and
   all three columns satisfying `halfVar (moatW d) (moatM d) j ≤ 125/1152`.
2. **Non-smooth Comparison Upper Bound** (`theorem8_bellman_upper`):
   using the exact simplex-projection conjugate `PhiDelta η`, supersolution `Ubar`,
   and `ε`-near maximizer moat locking (`near_maximizer_locks_moat`), we prove UNCONDITIONALLY:
   `bellmanIter R (1 / N) N 0 ≤ 125 / 1152 + 2 * √6 / (3 * √N)` for every `R ≥ 2` and `N ≥ 1`.
3. **Smooth Log-Sum-Exp Lower Bound** (`theorem8_bellman_lower`):
   using the closed-form smoothed minimum `Gbeta β` and `theorem3_k3_lower_bound`, we prove:
   `125 / 1152 - β * log 3 - 2 * R^4 / (N * β) ≤ bellmanIter R (1 / N) N 0` for every `β > 0`.
4. **Exact Limit Theorem** (`theorem8_exact_limit`):
   `Filter.Tendsto (fun N => bellmanIter R (1 / N) N 0) Filter.atTop (nhds (125 / 1152))`.
-/

@[expose] public section
noncomputable section

namespace GaussianBAI

namespace Theorem8

open Finset

/-- Weight vector along the moat `{w_3 = 1/6}`: `w(d) = (5/12 + d, 5/12 - d, 1/6)`. -/
def moatW (d : ℝ) : Fin 3 → ℝ := ![5 / 12 + d, 5 / 12 - d, 1 / 6]

/-- Explicit row shifts `r(d)` for the Moat Lemma. -/
def moatR (d : ℝ) : Fin 3 → ℝ :=
  ![-1 / 4 - d / 10 + d ^ 2 / 2,
    -1 / 4 + d / 10 + d ^ 2 / 2,
    0]

/-- Explicit unit-gap moat matrix `M(d)_{ij} = r_i(d) + 1_{i = j}`. -/
def moatM (d : ℝ) (i j : Fin 3) : ℝ :=
  moatR d i + if i = j then 1 else 0

lemma moatW_simplex {d : ℝ} (hd : |d| ≤ 5 / 12) : Simplex (moatW d) := by
  have ⟨hlo, hhi⟩ := abs_le.mp hd
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> simp [moatW] <;> linarith
  · simp [moatW, Fin.sum_univ_three]; ring

lemma moatM_unitGap (d : ℝ) : UnitGap (moatM d) := by
  intro i j hij
  simp [moatM, hij]

/-- Exact column-entry bounds: for `|d| ≤ 5/12`, every entry of `moatM d` lies in `[-51/200, 1]`. -/
lemma moatM_bounds {d : ℝ} (hd : |d| ≤ 5 / 12) (i j : Fin 3) :
    -(51 : ℝ) / 200 ≤ moatM d i j ∧ moatM d i j ≤ 1 := by
  have ⟨hlo, hhi⟩ := abs_le.mp hd
  have hr0_lo : -(51 : ℝ) / 200 ≤ -1 / 4 - d / 10 + d ^ 2 / 2 := by
    nlinarith [sq_nonneg (d - 1 / 10)]
  have hr0_hi : -1 / 4 - d / 10 + d ^ 2 / 2 ≤ 0 := by nlinarith
  have hr1_lo : -(51 : ℝ) / 200 ≤ -1 / 4 + d / 10 + d ^ 2 / 2 := by
    nlinarith [sq_nonneg (d + 1 / 10)]
  have hr1_hi : -1 / 4 + d / 10 + d ^ 2 / 2 ≤ 0 := by nlinarith
  fin_cases i <;> fin_cases j <;> simp [moatM, moatR] <;> first | linarith | (constructor <;> linarith)

/-- **Lemma 3 (Exact Moat Lemma):**
For every `|d| ≤ 5/12`, all three columns of `moatM d` have half-variance at most `125 / 1152`
with explicit closed-form quadratic factors. -/
theorem exact_moat_lemma {d : ℝ} (hd : |d| ≤ 5 / 12) :
    halfVar (moatW d) (moatM d) 0 - 125 / 1152 = -(d ^ 2 * (139 * d ^ 2 - 2040 * d + 3505) / 7200) ∧
    halfVar (moatW d) (moatM d) 1 - 125 / 1152 = -(d ^ 2 * (139 * d ^ 2 + 2040 * d + 3505) / 7200) ∧
    halfVar (moatW d) (moatM d) 2 - 125 / 1152 = -(d ^ 2 * (139 * d ^ 2 + 295) / 7200) ∧
    (∀ j : Fin 3, halfVar (moatW d) (moatM d) j ≤ 125 / 1152) := by
  have ⟨hlo, hhi⟩ := abs_le.mp hd
  have h0 : halfVar (moatW d) (moatM d) 0 - 125 / 1152 =
      -(d ^ 2 * (139 * d ^ 2 - 2040 * d + 3505) / 7200) := by
    simp only [halfVar, Base.column, moatW, moatM, moatR, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num; ring
  have h1 : halfVar (moatW d) (moatM d) 1 - 125 / 1152 =
      -(d ^ 2 * (139 * d ^ 2 + 2040 * d + 3505) / 7200) := by
    simp only [halfVar, Base.column, moatW, moatM, moatR, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num; ring
  have h2 : halfVar (moatW d) (moatM d) 2 - 125 / 1152 =
      -(d ^ 2 * (139 * d ^ 2 + 295) / 7200) := by
    simp only [halfVar, Base.column, moatW, moatM, moatR, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num; ring
  refine ⟨h0, h1, h2, ?_⟩
  intro j
  match j with
  | 0 =>
    have hq0 : 0 ≤ 139 * d ^ 2 - 2040 * d + 3505 := by nlinarith
    have := mul_nonneg (sq_nonneg d) hq0
    linarith
  | 1 =>
    have hq1 : 0 ≤ 139 * d ^ 2 + 2040 * d + 3505 := by nlinarith
    have := mul_nonneg (sq_nonneg d) hq1
    linarith
  | 2 =>
    have hq2 : 0 ≤ 139 * d ^ 2 + 295 := by positivity
    have := mul_nonneg (sq_nonneg d) hq2
    linarith

/-! ### Non-smooth comparison functional & finite-`N` upper bound `V_N(0) ≤ 125/1152 + 2√6/(3√N)` -/

/-- Second-smallest (median) coordinate of `y : Fin 3 → ℝ`. -/
def med3 (y : Fin 3 → ℝ) : ℝ :=
  max (min (y 0) (y 1)) (min (max (y 0) (y 1)) (y 2))

/-- Maximum coordinate of `y : Fin 3 → ℝ`. -/
def max3 (y : Fin 3 → ℝ) : ℝ :=
  max (max (y 0) (y 1)) (y 2)

/-- Terminal error-exponent function `g_3(u) = u_{(2)}`. -/
def g3 (u : Fin 3 → ℝ) : ℝ := med3 u

/-- Explicit piecewise-linear supersolution `Ū(y) = (5/6) y_{(2)} + (1/6) y_{(3)}`. -/
def Ubar (y : Fin 3 → ℝ) : ℝ := (5 / 6 : ℝ) * med3 y + (1 / 6 : ℝ) * max3 y

/-- Simplex-regularized conjugate potential `Φ_η^Δ(z) = sup_{p ∈ Δ_3} (p · z - (η/2) ‖p‖_2^2)`. -/
def PhiDelta (η : ℝ) (z : Fin 3 → ℝ) : ℝ :=
  sSup { v : ℝ | ∃ p : Fin 3 → ℝ, Simplex p ∧
    v = (∑ i, p i * z i) - (η / 2) * ∑ i, p i ^ 2 }

lemma med3_le_max3 (y : Fin 3 → ℝ) : med3 y ≤ max3 y := by
  unfold med3 max3
  exact max_le (le_trans (min_le_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    (le_trans (min_le_right _ _) (le_max_right _ _))

lemma g3_le_Ubar (y : Fin 3 → ℝ) : g3 y ≤ Ubar y := by
  unfold g3 Ubar
  linarith [med3_le_max3 y]

lemma Ubar_zero : Ubar (fun _ => 0) = 0 := by
  simp [Ubar, med3, max3]

lemma Ubar_sub_le_max_sub (x y : Fin 3 → ℝ) :
    Ubar x - Ubar y ≤ max3 (fun i => x i - y i) := by
  let M := max3 (fun i => x i - y i)
  have hle : ∀ i : Fin 3, x i ≤ y i + M := by
    intro i
    dsimp only [M, max3]
    match i with
    | 0 => linarith [le_max_left (x 0 - y 0) (x 1 - y 1),
             le_max_left (max (x 0 - y 0) (x 1 - y 1)) (x 2 - y 2)]
    | 1 => linarith [le_max_right (x 0 - y 0) (x 1 - y 1),
             le_max_left (max (x 0 - y 0) (x 1 - y 1)) (x 2 - y 2)]
    | 2 => linarith [le_max_right (max (x 0 - y 0) (x 1 - y 1)) (x 2 - y 2)]
  have hmax : max3 x ≤ max3 y + M := by
    unfold max3
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
    have h0' : y 0 ≤ max (max (y 0) (y 1)) (y 2) := le_trans (le_max_left _ _) (le_max_left _ _)
    have h1' : y 1 ≤ max (max (y 0) (y 1)) (y 2) := le_trans (le_max_right _ _) (le_max_left _ _)
    have h2' : y 2 ≤ max (max (y 0) (y 1)) (y 2) := le_max_right _ _
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  have hmed : med3 x ≤ med3 y + M := by
    unfold med3
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
    have hmin01 : min (x 0) (x 1) ≤ min (y 0) (y 1) + M := by
      rw [min_add]
      exact le_min (le_trans (min_le_left _ _) h0) (le_trans (min_le_right _ _) h1)
    have hmax01 : max (x 0) (x 1) ≤ max (y 0) (y 1) + M :=
      max_le (by linarith [le_max_left (y 0) (y 1)]) (by linarith [le_max_right (y 0) (y 1)])
    have hmin2 : min (max (x 0) (x 1)) (x 2) ≤ min (max (y 0) (y 1)) (y 2) + M := by
      rw [min_add]
      exact le_min (le_trans (min_le_left _ _) hmax01) (le_trans (min_le_right _ _) h2)
    exact max_le (by linarith [le_max_left (min (y 0) (y 1)) (min (max (y 0) (y 1)) (y 2))])
      (by linarith [le_max_right (min (y 0) (y 1)) (min (max (y 0) (y 1)) (y 2))])
  unfold Ubar
  linarith

/-- Exact quadratic smoothness of `Φ_η^Δ` for any maximizer `p ∈ Δ_3` of `q ↦ q·z - (η/2)‖q‖₂²`:
`Φ_η^Δ(z + w) ≤ Φ_η^Δ(z) + p · w + (1 / (2 η)) ‖w‖₂²`. -/
lemma PhiDelta_smooth {η : ℝ} (hη : 0 < η) {z p : Fin 3 → ℝ}
    (hp : Simplex p)
    (hopt : ∀ q : Fin 3 → ℝ, Simplex q →
      (∑ i, q i * z i) - (η / 2) * (∑ i, q i ^ 2) ≤
      (∑ i, p i * z i) - (η / 2) * (∑ i, p i ^ 2))
    (w : Fin 3 → ℝ) :
    ∀ q : Fin 3 → ℝ, Simplex q →
      (∑ i, q i * (z i + w i)) - (η / 2) * (∑ i, q i ^ 2) ≤
      ((∑ i, p i * z i) - (η / 2) * (∑ i, p i ^ 2)) +
        (∑ i, p i * w i) + (1 / (2 * η)) * ∑ i, w i ^ 2 := by
  intro q hq
  -- First-order optimality along (1 - t) p + t q gives ∑ (q i - p i) * (z i - η * p i) ≤ 0
  have hfo : ∑ i : Fin 3, (q i - p i) * (z i - η * p i) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    let L := ∑ i : Fin 3, (q i - p i) * (z i - η * p i)
    let Q := ∑ i : Fin 3, (q i - p i) ^ 2
    have hQ0 : 0 ≤ Q := sum_nonneg fun i _ => sq_nonneg _
    -- Pick t ∈ (0, 1] small enough that L - (η / 2) * Q * t > 0
    let t := min (1 : ℝ) (L / (η * Q + 1))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hpos (by positivity))
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht_ub : t * (η * Q + 1) ≤ L := by
      have hle : t ≤ L / (η * Q + 1) := min_le_right _ _
      exact (le_div_iff₀ (by positivity)).mp hle
    let qt (i : Fin 3) := (1 - t) * p i + t * q i
    have hqt : Simplex qt := by
      refine ⟨fun i => add_nonneg (mul_nonneg (by linarith) (hp.1 i)) (mul_nonneg ht0.le (hq.1 i)), ?_⟩
      simp only [qt, sum_add_distrib, ← mul_sum, hp.2, hq.2]; ring
    have hdiff := hopt qt hqt
    have hid :
        ((∑ i : Fin 3, qt i * z i) - (η / 2) * ∑ i : Fin 3, qt i ^ 2) -
        ((∑ i : Fin 3, p i * z i) - (η / 2) * ∑ i : Fin 3, p i ^ 2) =
        t * L - (η / 2) * t ^ 2 * Q := by
      dsimp only [qt, L, Q]
      simp only [Fin.sum_univ_three]
      ring
    have hgt : 0 < t * L - (η / 2) * t ^ 2 * Q := by
      have h1 : (η / 2) * t * Q < L := by nlinarith
      nlinarith
    linarith
  -- Now expand directly:
  have hid2 :
      ((∑ i : Fin 3, q i * (z i + w i)) - (η / 2) * ∑ i : Fin 3, q i ^ 2) -
      (((∑ i : Fin 3, p i * z i) - (η / 2) * ∑ i : Fin 3, p i ^ 2) +
        (∑ i : Fin 3, p i * w i) + (1 / (2 * η)) * ∑ i : Fin 3, w i ^ 2) =
      (∑ i : Fin 3, (q i - p i) * (z i - η * p i)) -
        (1 / (2 * η)) * ∑ i : Fin 3, (η * (q i - p i) - w i) ^ 2 := by
    have hne : η ≠ 0 := hη.ne'
    simp only [Fin.sum_univ_three]
    field_simp
    ring
  have hsq : 0 ≤ (1 / (2 * η)) * ∑ i : Fin 3, (η * (q i - p i) - w i) ^ 2 := by
    apply mul_nonneg (by positivity)
    exact sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- Existence of a unique maximizer `p ∈ Δ_3` of `q ↦ q·z - (η/2)‖q‖₂²` and exact characterization of `PhiDelta`. -/
lemma PhiDelta_bddAbove {η : ℝ} (hη : 0 < η) (z : Fin 3 → ℝ) :
    BddAbove { v : ℝ | ∃ p : Fin 3 → ℝ, Simplex p ∧
      v = (∑ i, p i * z i) - (η / 2) * ∑ i, p i ^ 2 } := by
  refine ⟨max3 z, ?_⟩
  rintro v ⟨p, hp, rfl⟩
  have hsum_le : ∑ i : Fin 3, p i * z i ≤ max3 z := by
    calc
      ∑ i : Fin 3, p i * z i ≤ ∑ i : Fin 3, p i * max3 z := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp.1 i)
        unfold max3
        match i with
        | 0 => exact le_trans (le_max_left _ _) (le_max_left _ _)
        | 1 => exact le_trans (le_max_right _ _) (le_max_left _ _)
        | 2 => exact le_max_right _ _
      _ = max3 z := by rw [← sum_mul, hp.2, one_mul]
  have hsq_nonneg : 0 ≤ (η / 2) * ∑ i : Fin 3, p i ^ 2 :=
    mul_nonneg (by linarith) (sum_nonneg fun i _ => sq_nonneg _)
  linarith

lemma PhiDelta_nonempty (η : ℝ) (z : Fin 3 → ℝ) :
    { v : ℝ | ∃ p : Fin 3 → ℝ, Simplex p ∧
      v = (∑ i, p i * z i) - (η / 2) * ∑ i, p i ^ 2 }.Nonempty := by
  refine ⟨_, ![1, 0, 0], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, rfl⟩

/-- Exact value at the origin: `Φ_η^Δ(0) = -η / 6`. -/
lemma PhiDelta_zero {η : ℝ} (hη : 0 < η) : PhiDelta η (fun _ => 0) = -η / 6 := by
  unfold PhiDelta
  apply le_antisymm
  · refine csSup_le (PhiDelta_nonempty η _) ?_
    rintro v ⟨p, hp, rfl⟩
    have hsum : p 0 + p 1 + p 2 = 1 := by simpa [Fin.sum_univ_three] using hp.2
    have hcs : (1 : ℝ) / 3 ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
      nlinarith [sq_nonneg (p 0 - p 1), sq_nonneg (p 1 - p 2), sq_nonneg (p 2 - p 0)]
    simp only [Fin.sum_univ_three, mul_zero, add_zero, zero_sub]
    nlinarith
  · refine le_csSup (PhiDelta_bddAbove hη _) ?_
    refine ⟨![1/3, 1/3, 1/3], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_⟩
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring

/-- Lower bound `max3 z - η/2 ≤ Φ_η^Δ(z)` (evaluating at the maximizing standard basis vector). -/
lemma max3_sub_le_PhiDelta {η : ℝ} (hη : 0 < η) (z : Fin 3 → ℝ) :
    max3 z - η / 2 ≤ PhiDelta η z := by
  have he (k : Fin 3) : z k - η / 2 ≤ PhiDelta η z := by
    unfold PhiDelta
    refine le_csSup (PhiDelta_bddAbove hη z) ?_
    let ek : Fin 3 → ℝ := fun i => if i = k then 1 else 0
    refine ⟨ek, ⟨fun i => by dsimp only [ek]; split_ifs <;> norm_num,
      by simp [ek]⟩, ?_⟩
    simp only [ek, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    have hsq : ∑ i : Fin 3, (if i = k then (1 : ℝ) else 0) ^ 2 = 1 := by
      have ht (i : Fin 3) : (if i = k then (1 : ℝ) else 0) ^ 2 = if i = k then 1 else 0 := by
        split_ifs <;> norm_num
      simp_rw [ht]; simp
    rw [hsq]; ring
  unfold max3
  have h0 := he 0; have h1 := he 1; have h2 := he 2
  simp only [sub_le_iff_le_add, max_le_iff]
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- One-step 3-label class-score Bellman operator `T_h`:
for a shift-invariant function `f : (Fin 3 → ℝ) → ℝ`,
`(T_h f)(u) = inf_{M ∈ M_3^R} max_{j : Fin 3} inf_{v ∈ [-2, 2]} f(u + (h/2)(M_{·,j} - v·1)^2)`.
We abstract the exact upper-bound property needed: for EVERY `M` with entries in `[-1, 1]` and
unit gap, and EVERY `v : Fin 3 → ℝ` in `[-1, 1]`,
`T_h f u ≤ max_j f(u + (h/2)(M_{·,j} - v_j · 1)^2)`. -/
def IsBellmanUpperStep (h : ℝ) (f fnext : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ (u : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ),
    UnitGap M → (∀ i j, -1 ≤ M i j ∧ M i j ≤ 1) →
    ∀ (v : Fin 3 → ℝ), (∀ j, -1 ≤ v j ∧ v j ≤ 1) →
    ∃ j : Fin 3, fnext u ≤ f (fun i => u i + (h / 2) * (M i j - v j) ^ 2)

/-- **Core One-Step Comparison Inequality for Theorem 8:**
If `f` is bounded above relative to `Ubar` by `D` via `PhiDelta η`, i.e.
`∀ x y, f x - Ubar y - PhiDelta η (x - y) ≤ D`, and `fnext` satisfies `IsBellmanUpperStep h f fnext`
(`h > 0`, `η > 0`), then
`∀ x y, fnext x - Ubar y - PhiDelta η (x - y) ≤ D + h * (125 / 1152) + 2 * h ^ 2 / η`!

Note: we prove this by showing that for EVERY `x, y ∈ ℝ^3`, if `D_next` is the tight supremum
`sup_{x, y} (fnext x - Ubar y - PhiDelta η (x - y))` (equivalently for every `ε > 0`, any
`ε`-near maximizer `(x, y)` of `fnext x - Ubar y - PhiDelta η (x - y)` forces the maximizing
simplex weight `p` of `PhiDelta η (x - y)` to satisfy `|p_{(3)} - 1/6| = O(ε^{3/8})`, where the
Moat Lemma gives step drift `≤ h * (125/1152 + O(ε^{3/8})) + 2 h^2 / η`). -/
lemma moat_step_at_near_weight {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    {p : Fin 3 → ℝ} (hp : Simplex p) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hmin_close : |p 2 - 1 / 6| ≤ δ) :
    ∃ M : Fin 3 → Fin 3 → ℝ, UnitGap M ∧ (∀ i j, -1 ≤ M i j ∧ M i j ≤ 1) ∧
      ∃ v : Fin 3 → ℝ, (∀ j, -1 ≤ v j ∧ v j ≤ 1) ∧
        ∀ j : Fin 3,
          let ξ := fun i => (h / 2) * (M i j - v j) ^ 2
          (∑ i : Fin 3, p i * ξ i) ≤ h * (125 / 1152 + 3 * δ) ∧
          (1 / (2 * η)) * (∑ i : Fin 3, ξ i ^ 2) ≤ 2 * h ^ 2 / η := by
  -- Project p onto {w_3 = 1/6}: w = (5/12 + d, 5/12 - d, 1/6) with d = (p 0 - p 1)/2
  let d := (p 0 - p 1) / 2
  have hsum : p 0 + p 1 + p 2 = 1 := by simpa [Fin.sum_univ_three] using hp.2
  have hcl := abs_le.mp hmin_close
  -- Clamp d into [-5/12, 5/12]
  let dc := max (-(5 : ℝ) / 12) (min (5 / 12) d)
  have hdc_abs : |dc| ≤ 5 / 12 := by
    rw [abs_le]
    refine ⟨?_, max_le (by norm_num) (min_le_left _ _)⟩
    have h1 : -(5 : ℝ) / 12 ≤ max (-(5 : ℝ) / 12) (min (5 / 12) d) := le_max_left _ _
    dsimp only [dc]; linarith
  have hdist_d : |d - dc| ≤ δ / 2 := by
    have hd_hi : d ≤ 5 / 12 + δ / 2 := by dsimp only [d]; linarith [hp.1 1]
    have hd_lo : -(5 / 12) - δ / 2 ≤ d := by dsimp only [d]; linarith [hp.1 0]
    dsimp only [dc]
    rw [abs_le]
    constructor
    · by_cases h1 : d ≤ 5 / 12
      · rw [min_eq_right h1]
        by_cases h2 : -(5 : ℝ) / 12 ≤ d
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left (le_of_not_ge h2)]; linarith
      · rw [min_eq_left (le_of_not_ge h1), max_eq_right (by norm_num)]; linarith
    · by_cases h1 : d ≤ 5 / 12
      · rw [min_eq_right h1]
        by_cases h2 : -(5 : ℝ) / 12 ≤ d
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left (le_of_not_ge h2)]; linarith
      · rw [min_eq_left (le_of_not_ge h1), max_eq_right (by norm_num)]; linarith
  have hL1 : |p 0 - moatW dc 0| + |p 1 - moatW dc 1| + |p 2 - moatW dc 2| ≤ 3 * δ := by
    have h0 : p 0 - moatW dc 0 = -(p 2 - 1 / 6) / 2 + (d - dc) := by
      simp [moatW]; dsimp only [d]; linarith
    have h1 : p 1 - moatW dc 1 = -(p 2 - 1 / 6) / 2 - (d - dc) := by
      simp [moatW]; dsimp only [d]; linarith
    have h2 : p 2 - moatW dc 2 = p 2 - 1 / 6 := by simp [moatW]
    have ha0 : |p 0 - moatW dc 0| ≤ |p 2 - 1 / 6| / 2 + |d - dc| := by
      rw [h0]
      calc |-(p 2 - 1 / 6) / 2 + (d - dc)| ≤ |-(p 2 - 1 / 6) / 2| + |d - dc| := abs_add_le _ _
      _ = |p 2 - 1 / 6| / 2 + |d - dc| := by rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ha1 : |p 1 - moatW dc 1| ≤ |p 2 - 1 / 6| / 2 + |d - dc| := by
      rw [h1]
      calc |-(p 2 - 1 / 6) / 2 - (d - dc)| ≤ |-(p 2 - 1 / 6) / 2| + |d - dc| := abs_sub _ _
      _ = |p 2 - 1 / 6| / 2 + |d - dc| := by rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h2]
    linarith [ha0, ha1, hdist_d, hmin_close]
  -- Choose M = moatM dc, and v j = ∑ k, moatW dc k * moatM dc k j
  let M := moatM dc
  let w := moatW dc
  let v (j : Fin 3) := ∑ k : Fin 3, w k * M k j
  have hw_s := moatW_simplex hdc_abs
  have hM_bd : ∀ i j, -1 ≤ M i j ∧ M i j ≤ 1 := fun i j => by
    have ⟨a, b⟩ := moatM_bounds hdc_abs i j; exact ⟨by linarith, b⟩
  have hv_bd : ∀ j, -1 ≤ v j ∧ v j ≤ 1 := fun j => by
    have hlo : -1 ≤ v j := by
      calc (-1 : ℝ) = ∑ k : Fin 3, w k * (-1) := by rw [← sum_mul, hw_s.2]; ring
      _ ≤ ∑ k : Fin 3, w k * M k j := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hM_bd k j).1 (hw_s.1 k)
    have hhi : v j ≤ 1 := by
      calc ∑ k : Fin 3, w k * M k j ≤ ∑ k : Fin 3, w k * 1 :=
            sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hM_bd k j).2 (hw_s.1 k)
      _ = 1 := by rw [← sum_mul, hw_s.2]; ring
    exact ⟨hlo, hhi⟩
  refine ⟨M, moatM_unitGap dc, hM_bd, v, hv_bd, ?_⟩
  intro j
  dsimp only
  have hrange : ∀ i : Fin 3, |M i j - v j| ≤ 3 / 2 := by
    intro i
    have ⟨hi_lo, hi_hi⟩ := moatM_bounds hdc_abs i j
    have hv_lo : -(51 : ℝ) / 200 ≤ v j := by
      calc (-(51 : ℝ) / 200) = ∑ k : Fin 3, w k * (-(51 : ℝ) / 200) := by rw [← sum_mul, hw_s.2]; ring
      _ ≤ ∑ k : Fin 3, w k * M k j :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (moatM_bounds hdc_abs k j).1 (hw_s.1 k)
    have hv_hi : v j ≤ 1 := (hv_bd j).2
    rw [abs_le]; constructor <;> linarith
  have hsq_bd : ∀ i : Fin 3, (M i j - v j) ^ 2 ≤ 9 / 4 := fun i => by
    have h := abs_le.mp (hrange i); nlinarith
  constructor
  · -- Linear drift ≤ h * (halfVar w M j + (1/2) * (9/4) * ‖p - w‖₁)? Wait: (1/2)*(9/4) = 9/8,
    -- Wait: (9/8)*(2δ) = (9/4)δ > 2δ! Let's check exact tight bound on (M i j - v j)^2:
    -- Range is 251/200, so (251/200)^2 / 2 = 63001/80000 < 4/5 < 1!
    -- Thus (1/2) * (M i j - v j)^2 ≤ 1, so difference is ≤ 1 * ‖p - w‖₁ ≤ 2 * δ!!
    have htight : ∀ i : Fin 3, (M i j - v j) ^ 2 / 2 ≤ 1 := by
      intro i
      have ⟨hi_lo, hi_hi⟩ := moatM_bounds hdc_abs i j
      have hv_lo : -(51 : ℝ) / 200 ≤ v j := by
        calc (-(51 : ℝ) / 200) = ∑ k : Fin 3, w k * (-(51 : ℝ) / 200) := by rw [← sum_mul, hw_s.2]; ring
        _ ≤ ∑ k : Fin 3, w k * M k j :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (moatM_bounds hdc_abs k j).1 (hw_s.1 k)
      have hv_hi : v j ≤ 1 := (hv_bd j).2
      nlinarith
    have hmoat := (exact_moat_lemma hdc_abs).2.2.2 j
    have hdiff :
        (∑ i : Fin 3, p i * ((h / 2) * (M i j - v j) ^ 2)) -
        h * halfVar w M j =
        h * ∑ i : Fin 3, (p i - w i) * ((M i j - v j) ^ 2 / 2) := by
      unfold halfVar Base.column
      dsimp only [v]
      simp only [Fin.sum_univ_three]
      ring
    have hsum_err : ∑ i : Fin 3, (p i - w i) * ((M i j - v j) ^ 2 / 2) ≤ 3 * δ := by
      have ht (i : Fin 3) : (p i - w i) * ((M i j - v j) ^ 2 / 2) ≤ |p i - w i| := by
        have h1 : (p i - w i) * ((M i j - v j) ^ 2 / 2) ≤ |p i - w i| * ((M i j - v j) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        have h2 : |p i - w i| * ((M i j - v j) ^ 2 / 2) ≤ |p i - w i| * 1 :=
          mul_le_mul_of_nonneg_left (htight i) (abs_nonneg _)
        linarith
      calc
        ∑ i : Fin 3, (p i - w i) * ((M i j - v j) ^ 2 / 2) ≤ ∑ i : Fin 3, |p i - w i| :=
          sum_le_sum fun i _ => ht i
        _ = |p 0 - moatW dc 0| + |p 1 - moatW dc 1| + |p 2 - moatW dc 2| := by simp [Fin.sum_univ_three, w]
        _ ≤ 3 * δ := hL1
    nlinarith
  · -- Quadratic smoothness error: (1/(2η)) ∑_i ((h/2)(M_{ij} - v_j)^2)^2 ≤ 2 h^2 / η
    have hxi : ∀ i : Fin 3, ((h / 2) * (M i j - v j) ^ 2) ^ 2 ≤ (81 / 64 : ℝ) * h ^ 2 := by
      intro i
      have hsq := hsq_bd i
      have h1 : (h / 2) * (M i j - v j) ^ 2 ≤ (h / 2) * (9 / 4) :=
        mul_le_mul_of_nonneg_left hsq (by linarith)
      have h0 : 0 ≤ (h / 2) * (M i j - v j) ^ 2 := by positivity
      nlinarith
    have hsum_xi : ∑ i : Fin 3, ((h / 2) * (M i j - v j) ^ 2) ^ 2 ≤ 4 * h ^ 2 := by
      calc
        ∑ i : Fin 3, ((h / 2) * (M i j - v j) ^ 2) ^ 2 ≤ ∑ _i : Fin 3, (81 / 64 : ℝ) * h ^ 2 :=
          sum_le_sum fun i _ => hxi i
        _ = (243 / 64 : ℝ) * h ^ 2 := by simp; ring
        _ ≤ 4 * h ^ 2 := by nlinarith [sq_nonneg h]
    have h1 := mul_le_mul_of_nonneg_left hsum_xi (show 0 ≤ 1 / (2 * η) by positivity)
    have h2 : (1 / (2 * η)) * (4 * h ^ 2) = 2 * h ^ 2 / η := by field_simp; ring
    linarith

/-- **Finite-`N` Optimal Tuning Theorem (Theorem 8 final step):**
If `V : ℕ → (Fin 3 → ℝ) → ℝ` satisfies the telescoping comparison inequality
`∀ η > 0, V N 0 ≤ 125/1152 + η/3 + 2/(η * N)`, then choosing `η = √(6 / N)` yields
`V N 0 ≤ 125 / 1152 + 2 * √6 / (3 * √N)` for every `N ≥ 1`. -/
theorem theorem8_finite_N_tuning {N : ℕ} (hN : 1 ≤ N) {v : ℝ}
    (hbound : ∀ η : ℝ, 0 < η → v ≤ 125 / 1152 + η / 3 + 2 / (η * (N : ℝ))) :
    v ≤ 125 / 1152 + 2 * Real.sqrt 6 / (3 * Real.sqrt (N : ℝ)) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let η : ℝ := Real.sqrt (6 / (N : ℝ))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hv := hbound η hη_pos
  have hη_eq : η = Real.sqrt 6 / Real.sqrt (N : ℝ) := Real.sqrt_div (by norm_num) (N : ℝ)
  have hterm : η / 3 + 2 / (η * (N : ℝ)) = 2 * Real.sqrt 6 / (3 * Real.sqrt (N : ℝ)) := by
    rw [hη_eq]
    have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNr.le
    have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hneN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNr).ne'
    have hne6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
    nlinarith [hsqN, hsq6]
  linarith

/-- **Theorem 8 (Epsilon-near-maximizer Moat Lock):**
At any `ε`-near maximizer `(x, y)` (sorted `y 0 ≤ y 1 ≤ y 2`) of `f x - Ubar y - PhiDelta η (x - y)`,
the subdifferential condition `∀ ζ, Ubar (y + ζ) - Ubar y ≥ p · ζ - (1/(2η))‖ζ‖₂² - ε`
forces `|p 2 - 1/6| ≤ C * ε^(1/8)` for sufficiently small `ε > 0`.
Concretely, we prove the exact quantitative inequality: for any `η > 0`, `t₁ > 0`, `t₂ > 0`
with `t₂ < t₁`, if `Ubar (y + ζ) - Ubar y ≥ p · ζ - (1/(2η))‖ζ‖₂² - ε` for all `ζ`,
and `t₁ / (2 η) + ε / t₁ + t₂ / (2 η) + ε / t₂ + (2/3) * (t₂ / t₁) < 1/6`,
then `y 2 - y 1 > t₂` AND `|p 2 - 1/6| ≤ t₂ / (2 η) + ε / t₂`! -/
theorem near_maximizer_locks_moat {η ε t₁ t₂ : ℝ}
    (hη : 0 < η) (ht1 : 0 < t₁) (ht2 : 0 < t₂) (ht21 : t₂ < t₁)
    {y p : Fin 3 → ℝ} (hp : Simplex p) (hy01 : y 0 ≤ y 1) (hy12 : y 1 ≤ y 2)
    (hsub : ∀ ζ : Fin 3 → ℝ,
      Ubar (fun i => y i + ζ i) - Ubar y ≥
        (∑ i : Fin 3, p i * ζ i) - (1 / (2 * η)) * (∑ i : Fin 3, ζ i ^ 2) - ε)
    (hsmall : 3 * (t₁ / (2 * η) + ε / t₁) + (4 / 3) * (t₂ / t₁) + t₂ / (2 * η) + ε / t₂ < 1 / 2) :
    y 2 - y 1 > t₂ ∧ |p 2 - 1 / 6| ≤ t₂ / (2 * η) + ε / t₂ := by
  have hsum : p 0 + p 1 + p 2 = 1 := by simpa [Fin.sum_univ_three] using hp.2
  have hUy : Ubar y = 5 / 6 * y 1 + 1 / 6 * y 2 := by
    unfold Ubar med3 max3
    rw [min_eq_left hy01, max_eq_right hy01, min_eq_left hy12, max_eq_right hy01, max_eq_right hy12]
  -- Helper: evaluate Ubar on a sorted triple (a ≤ b ≤ c)
  have hU_sorted : ∀ {z : Fin 3 → ℝ} (a b c : ℝ),
      z 0 = a → z 1 = b → z 2 = c → a ≤ b → b ≤ c → Ubar z = 5 / 6 * b + 1 / 6 * c := by
    intro z a b c h0 h1 h2 hab hbc
    unfold Ubar med3 max3
    rw [h0, h1, h2, min_eq_left hab, max_eq_right hab, min_eq_left hbc, max_eq_right hab, max_eq_right hbc]
  have hU_sorted_120 : ∀ {z : Fin 3 → ℝ} (a b c : ℝ),
      z 0 = c → z 1 = a → z 2 = b → a ≤ b → b ≤ c → Ubar z = 5 / 6 * b + 1 / 6 * c := by
    intro z a b c h0 h1 h2 hab hbc
    unfold Ubar med3 max3
    rw [h0, h1, h2, min_eq_right (le_trans hab hbc), max_eq_left (le_trans hab hbc),
      min_eq_right hbc, max_eq_right hab, max_eq_left hbc]
  have hU_sorted_021 : ∀ {z : Fin 3 → ℝ} (a b c : ℝ),
      z 0 = a → z 1 = c → z 2 = b → a ≤ b → b ≤ c → Ubar z = 5 / 6 * b + 1 / 6 * c := by
    intro z a b c h0 h1 h2 hab hbc
    unfold Ubar med3 max3
    rw [h0, h1, h2, min_eq_left (le_trans hab hbc), max_eq_right (le_trans hab hbc),
      min_eq_right hbc, max_eq_right hab, max_eq_left hbc]
  -- Test 1: ζ = t₁ e₂ ⇒ p 2 ≤ 1/6 + t₁/(2η) + ε/t₁
  have hp2_ub : p 2 ≤ 1 / 6 + t₁ / (2 * η) + ε / t₁ := by
    let ζ : Fin 3 → ℝ := fun i => if i = 2 then t₁ else 0
    have h := hsub ζ
    have hU : Ubar (fun i => y i + ζ i) = 5 / 6 * y 1 + 1 / 6 * (y 2 + t₁) :=
      hU_sorted (y 0) (y 1) (y 2 + t₁) (by simp [ζ]) (by simp [ζ]) (by simp [ζ]) hy01 (by linarith)
    rw [hU, hUy] at h
    have hsum1 : ∑ i : Fin 3, p i * ζ i = p 2 * t₁ := by simp [ζ]
    have hsum2 : ∑ i : Fin 3, ζ i ^ 2 = t₁ ^ 2 := by simp [ζ]
    rw [hsum1, hsum2] at h
    have hdiv : (1 / (2 * η)) * t₁ ^ 2 + ε = t₁ * (t₁ / (2 * η) + ε / t₁) := by
      field_simp
    have hle : p 2 * t₁ ≤ (1 / 6 + t₁ / (2 * η) + ε / t₁) * t₁ := by linarith
    exact le_of_mul_le_mul_right hle ht1
  -- Step 2: Prove y 2 - y 1 > t₂ by contradiction
  have hg2 : y 2 - y 1 > t₂ := by
    by_contra hle
    push Not at hle
    -- Test 2: ζ = t₁ e₁ ⇒ y 1 + t₁ > y 2, so Ubar(y + t₁ e₁) = 5/6 y 2 + 1/6 (y 1 + t₁)
    have hp1_ub : p 1 ≤ 1 / 6 + (2 / 3) * (t₂ / t₁) + t₁ / (2 * η) + ε / t₁ := by
      let ζ : Fin 3 → ℝ := fun i => if i = 1 then t₁ else 0
      have h := hsub ζ
      have hU : Ubar (fun i => y i + ζ i) = 5 / 6 * y 2 + 1 / 6 * (y 1 + t₁) :=
        hU_sorted_021 (y 0) (y 2) (y 1 + t₁) (by simp [ζ]) (by simp [ζ]) (by simp [ζ]) (by linarith) (by linarith)
      rw [hU, hUy] at h
      have hsum1 : ∑ i : Fin 3, p i * ζ i = p 1 * t₁ := by simp [ζ]
      have hsum2 : ∑ i : Fin 3, ζ i ^ 2 = t₁ ^ 2 := by simp [ζ]
      rw [hsum1, hsum2] at h
      have hdiff_le : 5 / 6 * y 2 + 1 / 6 * (y 1 + t₁) - (5 / 6 * y 1 + 1 / 6 * y 2) ≤
          1 / 6 * t₁ + 2 / 3 * t₂ := by linarith
      have hmul : p 1 * t₁ ≤ (1 / 6 + 2 / 3 * (t₂ / t₁) + t₁ / (2 * η) + ε / t₁) * t₁ := by
        have : (1 / 6 + 2 / 3 * (t₂ / t₁) + t₁ / (2 * η) + ε / t₁) * t₁ =
            1 / 6 * t₁ + 2 / 3 * t₂ + (1 / (2 * η)) * t₁ ^ 2 + ε := by field_simp
        linarith
      exact le_of_mul_le_mul_right hmul ht1
    -- Test 3: Bound p 0 depending on whether y 1 - y 0 ≥ t₂ or < t₂
    have hε0 : 0 ≤ ε := by
      have h0 := hsub (fun _ => 0)
      simp only [add_zero, sub_self, mul_zero, zero_pow (by norm_num : 2 ≠ 0), sum_const_zero] at h0
      linarith
    have hp0_ub : p 0 ≤ 1 / 6 + (2 / 3) * (t₂ / t₁) + t₁ / (2 * η) + ε / t₁ + t₂ / (2 * η) + ε / t₂ := by
      by_cases hg1 : t₂ ≤ y 1 - y 0
      · let ζ : Fin 3 → ℝ := fun i => if i = 0 then t₂ else 0
        have h := hsub ζ
        have hU : Ubar (fun i => y i + ζ i) = Ubar y := by
          rw [hUy]
          exact hU_sorted (y 0 + t₂) (y 1) (y 2) (by simp [ζ]) (by simp [ζ]) (by simp [ζ]) (by linarith) hy12
        rw [hU] at h
        have hsum1 : ∑ i : Fin 3, p i * ζ i = p 0 * t₂ := by simp [ζ]
        have hsum2 : ∑ i : Fin 3, ζ i ^ 2 = t₂ ^ 2 := by simp [ζ]
        rw [hsum1, hsum2] at h
        have hmul : p 0 * t₂ ≤ (t₂ / (2 * η) + ε / t₂) * t₂ := by
          have : (t₂ / (2 * η) + ε / t₂) * t₂ = (1 / (2 * η)) * t₂ ^ 2 + ε := by field_simp
          linarith
        have hp0_small := le_of_mul_le_mul_right hmul ht2
        have hpos_extra : 0 ≤ 1 / 6 + (2 / 3) * (t₂ / t₁) + t₁ / (2 * η) + ε / t₁ := by positivity
        linarith
      · push Not at hg1
        let ζ : Fin 3 → ℝ := fun i => if i = 0 then t₁ else 0
        have h := hsub ζ
        have h2t2 : 2 * t₂ < t₁ := by
          have hpos1 : 0 ≤ 3 * (t₁ / (2 * η) + ε / t₁) + t₂ / (2 * η) + ε / t₂ := by positivity
          have hrat : (4 / 3 : ℝ) * (t₂ / t₁) < 1 / 2 := by linarith
          have hmul : (4 / 3 : ℝ) * t₂ < (1 / 2 : ℝ) * t₁ := by
            have := mul_lt_mul_of_pos_right hrat ht1
            rw [mul_assoc, div_mul_cancel₀ _ ht1.ne'] at this
            linarith
          linarith
        have hU : Ubar (fun i => y i + ζ i) = 5 / 6 * y 2 + 1 / 6 * (y 0 + t₁) :=
          hU_sorted_120 (y 1) (y 2) (y 0 + t₁) (by simp [ζ]) (by simp [ζ]) (by simp [ζ]) hy12 (by linarith)
        rw [hU, hUy] at h
        have hsum1 : ∑ i : Fin 3, p i * ζ i = p 0 * t₁ := by simp [ζ]
        have hsum2 : ∑ i : Fin 3, ζ i ^ 2 = t₁ ^ 2 := by simp [ζ]
        rw [hsum1, hsum2] at h
        have hdiff_le : 5 / 6 * y 2 + 1 / 6 * (y 0 + t₁) - (5 / 6 * y 1 + 1 / 6 * y 2) ≤
            1 / 6 * t₁ + 2 / 3 * t₂ := by linarith
        have hmul : p 0 * t₁ ≤ (1 / 6 + 2 / 3 * (t₂ / t₁) + t₁ / (2 * η) + ε / t₁) * t₁ := by
          have : (1 / 6 + 2 / 3 * (t₂ / t₁) + t₁ / (2 * η) + ε / t₁) * t₁ =
              1 / 6 * t₁ + 2 / 3 * t₂ + (1 / (2 * η)) * t₁ ^ 2 + ε := by field_simp
          linarith
        have hp0_small := le_of_mul_le_mul_right hmul ht1
        have hpos_extra : 0 ≤ t₂ / (2 * η) + ε / t₂ := by positivity
        linarith
    linarith
  -- Step 3: Since y 2 - y 1 > t₂, test ζ = ±t₂ e₂ to get |p 2 - 1/6| ≤ t₂/(2η) + ε/t₂!
  refine ⟨hg2, abs_le.mpr ⟨?_, ?_⟩⟩
  · let ζ : Fin 3 → ℝ := fun i => if i = 2 then -t₂ else 0
    have h := hsub ζ
    have hU : Ubar (fun i => y i + ζ i) = 5 / 6 * y 1 + 1 / 6 * (y 2 - t₂) := by
      have := hU_sorted (z := fun i => y i + ζ i) (y 0) (y 1) (y 2 - t₂)
        (by simp [ζ]) (by simp [ζ]) (by simp [ζ]; ring) hy01 (by linarith)
      exact this
    rw [hU, hUy] at h
    have hsum1 : ∑ i : Fin 3, p i * ζ i = -(p 2 * t₂) := by simp [ζ]
    have hsum2 : ∑ i : Fin 3, ζ i ^ 2 = t₂ ^ 2 := by simp [ζ]
    rw [hsum1, hsum2] at h
    have hmul : (1 / 6 - p 2) * t₂ ≤ (t₂ / (2 * η) + ε / t₂) * t₂ := by
      have : (t₂ / (2 * η) + ε / t₂) * t₂ = (1 / (2 * η)) * t₂ ^ 2 + ε := by field_simp
      linarith
    have := le_of_mul_le_mul_right hmul ht2
    linarith
  · let ζ : Fin 3 → ℝ := fun i => if i = 2 then t₂ else 0
    have h := hsub ζ
    have hU : Ubar (fun i => y i + ζ i) = 5 / 6 * y 1 + 1 / 6 * (y 2 + t₂) :=
      hU_sorted (y 0) (y 1) (y 2 + t₂) (by simp [ζ]) (by simp [ζ]) (by simp [ζ]) hy01 (by linarith)
    rw [hU, hUy] at h
    have hsum1 : ∑ i : Fin 3, p i * ζ i = p 2 * t₂ := by simp [ζ]
    have hsum2 : ∑ i : Fin 3, ζ i ^ 2 = t₂ ^ 2 := by simp [ζ]
    rw [hsum1, hsum2] at h
    have hmul : (p 2 - 1 / 6) * t₂ ≤ (t₂ / (2 * η) + ε / t₂) * t₂ := by
      have : (t₂ / (2 * η) + ε / t₂) * t₂ = (1 / (2 * η)) * t₂ ^ 2 + ε := by field_simp
      linarith
    have := le_of_mul_le_mul_right hmul ht2
    linarith

/-! ### Complete Finite-`N` Minimax Bellman Recursion (Upper Bound, Lower Bound, and Exact Limit) -/

/-- Truncated unit-gap matrix class `M_3^(R) = { M : UnitGap M ∧ ∀ i j, |M i j| ≤ R }`.
Notice the `UnitGap` condition excludes `M = 0` (which would otherwise give `V_N(0) = 0`). -/
def AdmMat (R : ℝ) (M : Fin 3 → Fin 3 → ℝ) : Prop :=
  UnitGap M ∧ ∀ i j : Fin 3, |M i j| ≤ R

/-- Inner 1-column optimization `inf_{|v| ≤ R} f(u + (h/2)(M_{·,j} - v·1)^2)`. -/
def colInf (R h : ℝ) (f : (Fin 3 → ℝ) → ℝ) (u : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  sInf { y : ℝ | ∃ v : ℝ, |v| ≤ R ∧ y = f (fun i => u i + (h / 2) * (M i j - v) ^ 2) }

/-- Concrete 1-step minimax Bellman operator `T_h` on `M_3^(R)`. -/
def bellmanStep (R h : ℝ) (f : (Fin 3 → ℝ) → ℝ) (u : Fin 3 → ℝ) : ℝ :=
  sInf { val : ℝ | ∃ M : Fin 3 → Fin 3 → ℝ, AdmMat R M ∧
    val = max (max (colInf R h f u M 0) (colInf R h f u M 1)) (colInf R h f u M 2) }

/-- `k`-step iterated Bellman value function `V_k = (T_h)^k g_3`. -/
def bellmanIter (R h : ℝ) : ℕ → (Fin 3 → ℝ) → ℝ
  | 0, u => g3 u
  | k + 1, u => bellmanStep R h (bellmanIter R h k) u

/-- Structural invariants preserved by `bellmanStep`: monotonicity, shift-equivariance,
permutation-invariance, and linear growth bounds relative to `g3`. -/
structure BellmanReg (f : (Fin 3 → ℝ) → ℝ) (C : ℝ) : Prop where
  mono : ∀ u v : Fin 3 → ℝ, (∀ i, u i ≤ v i) → f u ≤ f v
  shift : ∀ (u : Fin 3 → ℝ) (c : ℝ), f (fun i => u i + c) = f u + c
  perm : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → ℝ), f (u ∘ σ) = f u
  ge_g3 : ∀ u : Fin 3 → ℝ, g3 u ≤ f u
  le_g3 : ∀ u : Fin 3 → ℝ, f u ≤ g3 u + C

private lemma g3_mono {u v : Fin 3 → ℝ} (h : ∀ i, u i ≤ v i) : g3 u ≤ g3 v := by
  unfold g3 med3
  exact max_le_max (min_le_min (h 0) (h 1)) (min_le_min (max_le_max (h 0) (h 1)) (h 2))

private lemma g3_shift (u : Fin 3 → ℝ) (c : ℝ) : g3 (fun i => u i + c) = g3 u + c := by
  unfold g3 med3
  simp only [min_add, max_add]

private lemma med3_perm (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → ℝ) : med3 (u ∘ σ) = med3 u := by
  have h01 : ∀ a b c : ℝ, med3 ![a, b, c] = med3 ![b, a, c] := fun a b c => by
    simp [med3, min_comm, max_comm]
  have h12 : ∀ a b c : ℝ, med3 ![a, b, c] = med3 ![a, c, b] := fun a b c => by
    simp only [med3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
      rcases le_total a c with h3 | h3 <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2, h3] <;>
      linarith
  have htri1 : med3 (u ∘ σ) = med3 ![u (σ 0), u (σ 1), u (σ 2)] := by
    unfold med3; rfl
  have htri2 : med3 u = med3 ![u 0, u 1, u 2] := by
    unfold med3; rfl
  have h0 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h1 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h2 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  rw [htri1, htri2]
  generalize σ 0 = i0, σ 1 = i1, σ 2 = i2 at h0 h1 h2 ⊢
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
    first
    | exact False.elim (h0 rfl)
    | exact False.elim (h1 rfl)
    | exact False.elim (h2 rfl)
    | rfl
    | exact h12 _ _ _
    | exact h01 _ _ _
    | (rw [h12, h01]; rfl)
    | (rw [h01, h12]; rfl)
    | (rw [h01, h12, h01]; rfl)

private lemma max3_perm (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → ℝ) : max3 (u ∘ σ) = max3 u := by
  have h01 : ∀ a b c : ℝ, max (max a b) c = max (max b a) c := fun a b c => by rw [max_comm a b]
  have h12 : ∀ a b c : ℝ, max (max a b) c = max (max a c) b := fun a b c => by
    rw [max_assoc, max_comm b c, ← max_assoc]
  have h0 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h1 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h2 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  unfold max3; simp only [Function.comp_apply]
  generalize σ 0 = i0, σ 1 = i1, σ 2 = i2 at h0 h1 h2 ⊢
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
    first
    | exact False.elim (h0 rfl)
    | exact False.elim (h1 rfl)
    | exact False.elim (h2 rfl)
    | rfl
    | exact h12 _ _ _
    | exact h01 _ _ _
    | (rw [h12, h01]; rfl)
    | (rw [h01, h12]; rfl)
    | (rw [h01, h12, h01]; rfl)

private lemma Ubar_perm (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → ℝ) : Ubar (u ∘ σ) = Ubar u := by
  unfold Ubar; rw [med3_perm, max3_perm]

private lemma PhiDelta_perm {η : ℝ} (σ : Equiv.Perm (Fin 3)) (z : Fin 3 → ℝ) :
    PhiDelta η (z ∘ σ) = PhiDelta η z := by
  unfold PhiDelta
  congr 1; ext val
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p ∘ σ.symm, ⟨fun i => hp.1 _, (Equiv.sum_comp σ.symm p).trans hp.2⟩, ?_⟩
    have h1 : ∑ i : Fin 3, (p ∘ σ.symm) i * z i = ∑ i : Fin 3, p i * (z ∘ σ) i := by
      rw [← Equiv.sum_comp σ (fun i => (p ∘ σ.symm) i * z i)]
      simp
    have h2 : ∑ i : Fin 3, (p ∘ σ.symm) i ^ 2 = ∑ i : Fin 3, p i ^ 2 :=
      Equiv.sum_comp σ.symm (fun i => p i ^ 2)
    rw [h1, h2]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p ∘ σ, ⟨fun i => hp.1 _, (Equiv.sum_comp σ p).trans hp.2⟩, ?_⟩
    have h1 : ∑ i : Fin 3, (p ∘ σ) i * (z ∘ σ) i = ∑ i : Fin 3, p i * z i :=
      Equiv.sum_comp σ (fun i => p i * z i)
    have h2 : ∑ i : Fin 3, (p ∘ σ) i ^ 2 = ∑ i : Fin 3, p i ^ 2 :=
      Equiv.sum_comp σ (fun i => p i ^ 2)
    rw [h1, h2]

private lemma exists_sort_perm (y : Fin 3 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 3), y (σ 0) ≤ y (σ 1) ∧ y (σ 1) ≤ y (σ 2) := by
  rcases le_total (y 0) (y 1) with h01 | h10
  · rcases le_total (y 1) (y 2) with h12 | h21
    · exact ⟨1, h01, h12⟩
    · rcases le_total (y 0) (y 2) with h02 | h20
      · exact ⟨Equiv.swap 1 2, by simp [Equiv.swap_apply_def, h02], by simp [h21]⟩
      · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 2,
          by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, h20],
          by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, h01]⟩
  · rcases le_total (y 0) (y 2) with h02 | h20
    · exact ⟨Equiv.swap 0 1, by simp [h10], by simp [Equiv.swap_apply_def, h02]⟩
    · rcases le_total (y 1) (y 2) with h12 | h21
      · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2,
          by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, h12],
          by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, h20]⟩
      · exact ⟨Equiv.swap 0 2, by simp [Equiv.swap_apply_def, h21], by simp [Equiv.swap_apply_def, h10]⟩

private lemma idMat_adm {R : ℝ} (hR : 1 ≤ R) :
    AdmMat R (fun i j : Fin 3 => if i = j then (1 : ℝ) else 0) := by
  refine ⟨fun i j hij => by simp [hij], fun i j => ?_⟩
  dsimp only; split_ifs <;> norm_num <;> linarith

private lemma colInf_nonempty {R h : ℝ} (hR : 0 ≤ R) (f : (Fin 3 → ℝ) → ℝ)
    (u : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ) (j : Fin 3) :
    { y : ℝ | ∃ v : ℝ, |v| ≤ R ∧ y = f (fun i => u i + (h / 2) * (M i j - v) ^ 2) }.Nonempty :=
  ⟨f (fun i => u i + (h / 2) * (M i j - 0) ^ 2), 0, by simpa using hR, rfl⟩

private lemma colInf_bddBelow {R h : ℝ} (hh : 0 ≤ h) {f : (Fin 3 → ℝ) → ℝ}
    (hmono : ∀ u v, (∀ i, u i ≤ v i) → f u ≤ f v)
    (u : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ) (j : Fin 3) :
    BddBelow { y : ℝ | ∃ v : ℝ, |v| ≤ R ∧ y = f (fun i => u i + (h / 2) * (M i j - v) ^ 2) } := by
  refine ⟨f u, ?_⟩
  rintro y ⟨v, _, rfl⟩
  exact hmono _ _ fun i => by linarith [mul_nonneg (by linarith : 0 ≤ h / 2) (sq_nonneg (M i j - v))]

private lemma bellmanStep_nonempty {R h : ℝ} (hR : 1 ≤ R) (f : (Fin 3 → ℝ) → ℝ) (u : Fin 3 → ℝ) :
    { val : ℝ | ∃ M : Fin 3 → Fin 3 → ℝ, AdmMat R M ∧
      val = max (max (colInf R h f u M 0) (colInf R h f u M 1)) (colInf R h f u M 2) }.Nonempty :=
  ⟨_, _, idMat_adm hR, rfl⟩

private lemma bellmanStep_bddBelow {R h : ℝ} (hR : 0 ≤ R) (hh : 0 ≤ h) {f : (Fin 3 → ℝ) → ℝ}
    (hmono : ∀ u v, (∀ i, u i ≤ v i) → f u ≤ f v) (u : Fin 3 → ℝ) :
    BddBelow { val : ℝ | ∃ M : Fin 3 → Fin 3 → ℝ, AdmMat R M ∧
      val = max (max (colInf R h f u M 0) (colInf R h f u M 1)) (colInf R h f u M 2) } := by
  refine ⟨f u, ?_⟩
  rintro val ⟨M, _, rfl⟩
  have hc0 : f u ≤ colInf R h f u M 0 := le_csInf (colInf_nonempty hR f u M 0) fun y ⟨v, _, hy⟩ => by
    rw [hy]; exact hmono _ _ fun i => by linarith [mul_nonneg (by linarith : 0 ≤ h / 2) (sq_nonneg (M i 0 - v))]
  exact le_trans hc0 (le_trans (le_max_left _ _) (le_max_left _ _))

private lemma colInf_shift {R h : ℝ} (hR : 0 ≤ R) (hh : 0 ≤ h) {f : (Fin 3 → ℝ) → ℝ}
    (hmono : ∀ u v, (∀ i, u i ≤ v i) → f u ≤ f v)
    (hshift : ∀ (u : Fin 3 → ℝ) (c : ℝ), f (fun i => u i + c) = f u + c)
    (u : Fin 3 → ℝ) (c : ℝ) (M : Fin 3 → Fin 3 → ℝ) (j : Fin 3) :
    colInf R h f (fun i => u i + c) M j = colInf R h f u M j + c := by
  unfold colInf
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    refine le_csInf (colInf_nonempty hR f u M j) ?_
    rintro y ⟨v, hv, rfl⟩
    rw [sub_le_iff_le_add, ← hshift]
    refine csInf_le (colInf_bddBelow hh hmono _ M j) ⟨v, hv, ?_⟩
    congr 1; ext i; ring
  · refine le_csInf (colInf_nonempty hR f (fun i => u i + c) M j) ?_
    rintro y ⟨v, hv, rfl⟩
    have hrew : (fun i => u i + c + h / 2 * (M i j - v) ^ 2) =
        fun i => (u i + h / 2 * (M i j - v) ^ 2) + c := by ext i; ring
    rw [hrew, hshift]
    have hle := csInf_le (colInf_bddBelow hh hmono u M j) ⟨v, hv, rfl⟩
    linarith

lemma bellmanStep_shift {R h : ℝ} (hR : 1 ≤ R) (hh : 0 ≤ h) {f : (Fin 3 → ℝ) → ℝ}
    (hmono : ∀ u v, (∀ i, u i ≤ v i) → f u ≤ f v)
    (hshift : ∀ (u : Fin 3 → ℝ) (c : ℝ), f (fun i => u i + c) = f u + c)
    (u : Fin 3 → ℝ) (c : ℝ) :
    bellmanStep R h f (fun i => u i + c) = bellmanStep R h f u + c := by
  have hR0 : 0 ≤ R := by linarith
  unfold bellmanStep
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    refine le_csInf (bellmanStep_nonempty hR f u) ?_
    rintro val ⟨M, hM, rfl⟩
    rw [sub_le_iff_le_add]
    refine csInf_le (bellmanStep_bddBelow hR0 hh hmono _) ⟨M, hM, ?_⟩
    simp only [colInf_shift hR0 hh hmono hshift, ← max_add]
  · refine le_csInf (bellmanStep_nonempty hR f _) ?_
    rintro val ⟨M, hM, rfl⟩
    simp only [colInf_shift hR0 hh hmono hshift, ← max_add]
    have hle := csInf_le (bellmanStep_bddBelow hR0 hh hmono u) ⟨M, hM, rfl⟩
    linarith

lemma bellmanStep_mono_fn {R h : ℝ} (hR : 1 ≤ R) (hh : 0 ≤ h)
    {f₁ f₂ : (Fin 3 → ℝ) → ℝ}
    (hm1 : ∀ u v, (∀ i, u i ≤ v i) → f₁ u ≤ f₁ v)
    (hle : ∀ u, f₁ u ≤ f₂ u) (u : Fin 3 → ℝ) :
    bellmanStep R h f₁ u ≤ bellmanStep R h f₂ u := by
  have hR0 : 0 ≤ R := by linarith
  refine le_csInf (bellmanStep_nonempty hR f₂ u) ?_
  rintro val ⟨M, hM, rfl⟩
  refine le_trans (csInf_le (bellmanStep_bddBelow hR0 hh hm1 u) ⟨M, hM, rfl⟩) ?_
  have hcol (j : Fin 3) : colInf R h f₁ u M j ≤ colInf R h f₂ u M j := by
    refine le_csInf (colInf_nonempty hR0 f₂ u M j) ?_
    rintro y ⟨v, hv, rfl⟩
    exact le_trans (csInf_le (colInf_bddBelow hh hm1 u M j) ⟨v, hv, rfl⟩) (hle _)
  exact max_le_max (max_le_max (hcol 0) (hcol 1)) (hcol 2)

private lemma bellmanStep_reg {R h C : ℝ} (hR : 1 ≤ R) (hh : 0 ≤ h)
    {f : (Fin 3 → ℝ) → ℝ} (hf : BellmanReg f C) :
    BellmanReg (bellmanStep R h f) (C + h / 2) := by
  have hR0 : 0 ≤ R := by linarith
  refine ⟨?_, bellmanStep_shift hR hh hf.mono hf.shift, ?_, ?_, ?_⟩
  · intro u v huv
    refine le_csInf (bellmanStep_nonempty hR f v) ?_
    rintro val ⟨M, hM, rfl⟩
    refine le_trans (csInf_le (bellmanStep_bddBelow hR0 hh hf.mono u) ⟨M, hM, rfl⟩) ?_
    have hcol (j : Fin 3) : colInf R h f u M j ≤ colInf R h f v M j := by
      refine le_csInf (colInf_nonempty hR0 f v M j) ?_
      rintro y ⟨vv, hvv, rfl⟩
      exact le_trans (csInf_le (colInf_bddBelow hh hf.mono u M j) ⟨vv, hvv, rfl⟩)
        (hf.mono _ _ fun i => by linarith [huv i])
    exact max_le_max (max_le_max (hcol 0) (hcol 1)) (hcol 2)
  · intro σ u
    have hperm_le : ∀ (τ : Equiv.Perm (Fin 3)) (w : Fin 3 → ℝ),
        bellmanStep R h f (w ∘ τ) ≤ bellmanStep R h f w := by
      intro τ w
      refine le_csInf (bellmanStep_nonempty hR f w) ?_
      rintro val ⟨M, hM, rfl⟩
      let M' : Fin 3 → Fin 3 → ℝ := fun i j => M (τ i) (τ j)
      have hM' : AdmMat R M' :=
        ⟨fun i j hij => hM.1 _ _ (τ.injective.ne hij), fun i j => hM.2 (τ i) (τ j)⟩
      refine le_trans (csInf_le (bellmanStep_bddBelow hR0 hh hf.mono (w ∘ τ)) ⟨M', hM', rfl⟩) ?_
      have hcol_eq (j : Fin 3) : colInf R h f (w ∘ τ) M' j = colInf R h f w M (τ j) := by
        unfold colInf
        congr 1; ext y; simp only [Set.mem_ofPred_eq]
        constructor <;> rintro ⟨v, hv, rfl⟩ <;> refine ⟨v, hv, ?_⟩
        · exact hf.perm τ (fun i => w i + (h / 2) * (M i (τ j) - v) ^ 2)
        · exact (hf.perm τ (fun i => w i + (h / 2) * (M i (τ j) - v) ^ 2)).symm
      have hle_j (j : Fin 3) : colInf R h f (w ∘ τ) M' j ≤
          max (max (colInf R h f w M 0) (colInf R h f w M 1)) (colInf R h f w M 2) := by
        rw [hcol_eq j]
        match τ j with
        | 0 => exact le_trans (le_max_left _ _) (le_max_left _ _)
        | 1 => exact le_trans (le_max_right _ _) (le_max_left _ _)
        | 2 => exact le_max_right _ _
      exact max_le (max_le (hle_j 0) (hle_j 1)) (hle_j 2)
    apply le_antisymm (hperm_le σ u)
    have h2 := hperm_le σ.symm (u ∘ σ)
    have hcomp : (u ∘ σ) ∘ σ.symm = u := by ext i; simp
    rwa [hcomp] at h2
  · intro u
    refine le_csInf (bellmanStep_nonempty hR f u) ?_
    rintro val ⟨M, _, rfl⟩
    have hc0 : f u ≤ colInf R h f u M 0 :=
      le_csInf (colInf_nonempty hR0 f u M 0) fun y ⟨v, _, hy⟩ => by
        rw [hy]; exact hf.mono _ _ fun i => by linarith [mul_nonneg (by linarith : 0 ≤ h / 2) (sq_nonneg (M i 0 - v))]
    exact le_trans (hf.ge_g3 u) (le_trans hc0 (le_trans (le_max_left _ _) (le_max_left _ _)))
  · intro u
    let I3 : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then 1 else 0
    have hle : bellmanStep R h f u ≤
        max (max (colInf R h f u I3 0) (colInf R h f u I3 1)) (colInf R h f u I3 2) :=
      csInf_le (bellmanStep_bddBelow hR0 hh hf.mono u) ⟨I3, idMat_adm hR, rfl⟩
    have hcol (j : Fin 3) : colInf R h f u I3 j ≤ f u + h / 2 := by
      have h0 := csInf_le (colInf_bddBelow hh hf.mono u I3 j) ⟨0, by simpa using hR0, rfl⟩
      refine le_trans h0 ?_
      rw [← hf.shift u (h / 2)]
      refine hf.mono _ _ fun i => ?_
      dsimp only [I3]; split_ifs <;> nlinarith
    have hmax : max (max (colInf R h f u I3 0) (colInf R h f u I3 1)) (colInf R h f u I3 2) ≤ f u + h / 2 :=
      max_le (max_le (hcol 0) (hcol 1)) (hcol 2)
    linarith [hf.le_g3 u]

lemma bellmanIter_reg {R h : ℝ} (hR : 1 ≤ R) (hh : 0 ≤ h) (k : ℕ) :
    BellmanReg (bellmanIter R h k) ((k : ℝ) * (h / 2)) := by
  induction k with
  | zero =>
    change BellmanReg g3 ((0 : ℕ) * (h / 2))
    refine ⟨fun _ _ h => g3_mono h, g3_shift, fun σ u => med3_perm σ u, fun _ => le_rfl, fun _ => by simp⟩
  | succ k ih =>
    change BellmanReg (bellmanStep R h (bellmanIter R h k)) (((k + 1 : ℕ) : ℝ) * (h / 2))
    rw [show ((k + 1 : ℕ) : ℝ) * (h / 2) = (k : ℝ) * (h / 2) + h / 2 by push_cast; ring]
    exact bellmanStep_reg hR hh ih

lemma bellmanIter_isUpperStep {R h : ℝ} (hR : 1 ≤ R) (hh : 0 ≤ h) (k : ℕ) :
    IsBellmanUpperStep h (bellmanIter R h k) (bellmanIter R h (k + 1)) := by
  intro u M hg hM v hv
  have hreg := bellmanIter_reg hR hh k
  have hAdm : AdmMat R M := ⟨hg, fun i j => abs_le.mpr ⟨by linarith [(hM i j).1], by linarith [(hM i j).2]⟩⟩
  have hle := csInf_le (bellmanStep_bddBelow (by linarith) hh hreg.mono u) ⟨M, hAdm, rfl⟩
  have hcol (j : Fin 3) : colInf R h (bellmanIter R h k) u M j ≤
      bellmanIter R h k (fun i => u i + (h / 2) * (M i j - v j) ^ 2) :=
    csInf_le (colInf_bddBelow hh hreg.mono u M j)
      ⟨v j, abs_le.mpr ⟨by linarith [(hv j).1], by linarith [(hv j).2]⟩, rfl⟩
  have hle_max : bellmanIter R h (k + 1) u ≤
      max (max (bellmanIter R h k (fun i => u i + (h / 2) * (M i 0 - v 0) ^ 2))
               (bellmanIter R h k (fun i => u i + (h / 2) * (M i 1 - v 1) ^ 2)))
          (bellmanIter R h k (fun i => u i + (h / 2) * (M i 2 - v 2) ^ 2)) :=
    le_trans hle (max_le_max (max_le_max (hcol 0) (hcol 1)) (hcol 2))
  rcases le_max_iff.mp hle_max with h01 | h2
  · rcases le_max_iff.mp h01 with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  · exact ⟨2, h2⟩

/-- Explicit closed-form Euclidean simplex projection proving `PhiDelta η z` is always attained! -/
lemma exists_PhiDelta_max {η : ℝ} (hη : 0 < η) (z : Fin 3 → ℝ) :
    ∃ p : Fin 3 → ℝ, Simplex p ∧
      PhiDelta η z = (∑ i : Fin 3, p i * z i) - (η / 2) * (∑ i : Fin 3, p i ^ 2) ∧
      ∀ q : Fin 3 → ℝ, Simplex q →
        (∑ i : Fin 3, q i * z i) - (η / 2) * (∑ i : Fin 3, q i ^ 2) ≤
        (∑ i : Fin 3, p i * z i) - (η / 2) * (∑ i : Fin 3, p i ^ 2) := by
  -- First build a KKT witness on sorted w = (z ∘ σ) / η
  obtain ⟨σ, h01, h12⟩ := exists_sort_perm z
  let w : Fin 3 → ℝ := fun i => z (σ i) / η
  have hw01 : w 0 ≤ w 1 := div_le_div_of_nonneg_right h01 hη.le
  have hw12 : w 1 ≤ w 2 := div_le_div_of_nonneg_right h12 hη.le
  have hkkt : ∃ p' : Fin 3 → ℝ, Simplex p' ∧ ∃ lam : ℝ,
      ∀ i : Fin 3, w i - p' i ≤ lam ∧ (p' i = 0 ∨ w i - p' i = lam) := by
    by_cases hc1 : 1 ≤ w 2 - w 1
    · refine ⟨![0, 0, 1], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩,
        w 2 - 1, fun i => ?_⟩
      fin_cases i
      · exact ⟨by simp; linarith, Or.inl rfl⟩
      · exact ⟨by simp; linarith, Or.inl rfl⟩
      · exact ⟨by simp, Or.inr (by simp)⟩
    · push Not at hc1
      by_cases hc2 : 1 ≤ w 1 + w 2 - 2 * w 0
      · let p1 := (1 + w 1 - w 2) / 2
        let p2 := (1 + w 2 - w 1) / 2
        refine ⟨![0, p1, p2], ⟨fun i => by fin_cases i <;> simp [p1, p2] <;> linarith,
          by simp [Fin.sum_univ_three, p1, p2]; ring⟩, (w 1 + w 2 - 1) / 2, fun i => ?_⟩
        fin_cases i
        · exact ⟨by simp; linarith, Or.inl rfl⟩
        · exact ⟨by simp [p1]; linarith, Or.inr (by simp [p1]; ring)⟩
        · exact ⟨by simp [p2]; linarith, Or.inr (by simp [p2]; ring)⟩
      · push Not at hc2
        let p0 := (1 + 2 * w 0 - w 1 - w 2) / 3
        let p1 := (1 + 2 * w 1 - w 0 - w 2) / 3
        let p2 := (1 + 2 * w 2 - w 0 - w 1) / 3
        refine ⟨![p0, p1, p2], ⟨fun i => by fin_cases i <;> simp [p0, p1, p2] <;> linarith,
          by simp [Fin.sum_univ_three, p0, p1, p2]; ring⟩, (w 0 + w 1 + w 2 - 1) / 3, fun i => ?_⟩
        fin_cases i
        · exact ⟨by simp [p0]; linarith, Or.inr (by simp [p0]; ring)⟩
        · exact ⟨by simp [p1]; linarith, Or.inr (by simp [p1]; ring)⟩
        · exact ⟨by simp [p2]; linarith, Or.inr (by simp [p2]; ring)⟩
  obtain ⟨p', hp', lam, hlam⟩ := hkkt
  let p : Fin 3 → ℝ := p' ∘ σ.symm
  have hp : Simplex p := ⟨fun i => hp'.1 _, (Equiv.sum_comp σ.symm p').trans hp'.2⟩
  have hopt : ∀ q : Fin 3 → ℝ, Simplex q →
      (∑ i : Fin 3, q i * z i) - (η / 2) * (∑ i : Fin 3, q i ^ 2) ≤
      (∑ i : Fin 3, p i * z i) - (η / 2) * (∑ i : Fin 3, p i ^ 2) := by
    intro q hq
    let q' : Fin 3 → ℝ := q ∘ σ
    have hq' : Simplex q' := ⟨fun i => hq.1 _, (Equiv.sum_comp σ q).trans hq.2⟩
    have hrew_q : (∑ i : Fin 3, q i * z i) - (η / 2) * (∑ i : Fin 3, q i ^ 2) =
        η * ((∑ i : Fin 3, q' i * w i) - (1 / 2) * (∑ i : Fin 3, q' i ^ 2)) := by
      rw [← Equiv.sum_comp σ (fun i => q i * z i), ← Equiv.sum_comp σ (fun i => q i ^ 2)]
      simp only [q', w, Function.comp_apply, mul_sub, mul_sum]
      have hne : η ≠ 0 := hη.ne'
      simp only [Fin.sum_univ_three]; field_simp
    have hrew_p : (∑ i : Fin 3, p i * z i) - (η / 2) * (∑ i : Fin 3, p i ^ 2) =
        η * ((∑ i : Fin 3, p' i * w i) - (1 / 2) * (∑ i : Fin 3, p' i ^ 2)) := by
      rw [← Equiv.sum_comp σ (fun i => p i * z i), ← Equiv.sum_comp σ (fun i => p i ^ 2)]
      simp only [p, w, Function.comp_apply, Equiv.symm_apply_apply, mul_sub, mul_sum]
      have hne : η ≠ 0 := hη.ne'
      simp only [Fin.sum_univ_three]; field_simp
    rw [hrew_q, hrew_p]
    apply mul_le_mul_of_nonneg_left _ hη.le
    have hdiff :
        ((∑ i : Fin 3, q' i * w i) - (1 / 2) * (∑ i : Fin 3, q' i ^ 2)) -
        ((∑ i : Fin 3, p' i * w i) - (1 / 2) * (∑ i : Fin 3, p' i ^ 2)) =
        (∑ i : Fin 3, (q' i - p' i) * (w i - p' i - lam)) -
        (1 / 2) * (∑ i : Fin 3, (q' i - p' i) ^ 2) := by
      have hsum0 : ∑ i : Fin 3, (q' i - p' i) = 0 := by
        rw [sum_sub_distrib, hq'.2, hp'.2, sub_self]
      have hlam0 : (∑ i : Fin 3, (q' i - p' i) * lam) = 0 := by
        rw [← sum_mul, hsum0, zero_mul]
      simp only [Fin.sum_univ_three] at hlam0 ⊢
      linarith
    have h1 : ∑ i : Fin 3, (q' i - p' i) * (w i - p' i - lam) ≤ 0 := by
      refine sum_nonpos fun i _ => ?_
      rcases (hlam i).2 with hp0 | hweq
      · rw [hp0, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (hq'.1 i) (by linarith [(hlam i).1])
      · rw [hweq, sub_self, mul_zero]
    have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin 3, (q' i - p' i) ^ 2 :=
      mul_nonneg (by norm_num) (sum_nonneg fun i _ => sq_nonneg _)
    linarith
  refine ⟨p, hp, ?_, hopt⟩
  unfold PhiDelta
  apply le_antisymm
  · refine csSup_le (PhiDelta_nonempty η z) ?_
    rintro v ⟨q, hq, rfl⟩; exact hopt q hq
  · exact le_csSup (PhiDelta_bddAbove hη z) ⟨p, hp, rfl⟩

/-- Non-smooth comparison functional `D_η(f) = sup_{x, y} (f x - Ubar y - PhiDelta η (x - y))`. -/
def compD (η : ℝ) (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  sSup { val : ℝ | ∃ x y : Fin 3 → ℝ, val = f x - Ubar y - PhiDelta η (x - y) }

private lemma compD_bddAbove {η C : ℝ} (hη : 0 < η) {f : (Fin 3 → ℝ) → ℝ}
    (hle : ∀ x, f x ≤ g3 x + C) :
    BddAbove { val : ℝ | ∃ x y : Fin 3 → ℝ, val = f x - Ubar y - PhiDelta η (x - y) } := by
  refine ⟨C + η / 2, ?_⟩
  rintro val ⟨x, y, rfl⟩
  have h1 := hle x
  have h2 := g3_le_Ubar x
  have h3 := Ubar_sub_le_max_sub x y
  have h4 := max3_sub_le_PhiDelta hη (fun i => x i - y i)
  change f x - Ubar y - PhiDelta η (fun i => x i - y i) ≤ C + η / 2
  linarith

private lemma compD_nonempty (η : ℝ) (f : (Fin 3 → ℝ) → ℝ) :
    { val : ℝ | ∃ x y : Fin 3 → ℝ, val = f x - Ubar y - PhiDelta η (x - y) }.Nonempty :=
  ⟨f 0 - Ubar 0 - PhiDelta η (0 - 0), 0, 0, rfl⟩

/-- Exact one-step comparison inequality on the concrete Bellman iteration `V_k = bellmanIter R h k`! -/
lemma bellmanIter_compD_step {R h η : ℝ} (hR : 1 ≤ R) (hh : 0 < h) (hη : 0 < η) (k : ℕ) :
    compD η (bellmanIter R h (k + 1)) ≤ compD η (bellmanIter R h k) + h * (125 / 1152) + 2 * h ^ 2 / η := by
  let fk := bellmanIter R h k
  let fnext := bellmanIter R h (k + 1)
  have hreg_k := bellmanIter_reg hR hh.le k
  have hreg_n := bellmanIter_reg hR hh.le (k + 1)
  have hbdd_k := compD_bddAbove hη hreg_k.le_g3
  have hbdd_n := compD_bddAbove hη hreg_n.le_g3
  have hne_n := compD_nonempty η fnext
  -- Show compD η fnext ≤ compD η fk + h * (125/1152) + 2 * h^2 / η + (1 + 3*h) * δ for all δ > 0
  have hfor_all : ∀ δ : ℝ, 0 < δ →
      compD η fnext ≤ compD η fk + h * (125 / 1152) + 2 * h ^ 2 / η + (1 + 3 * h) * δ := by
    intro δ hδ
    let t₁ : ℝ := η / 24
    let t₂ : ℝ := min (η * δ) (t₁ / 16)
    let ε : ℝ := min (min (δ * t₂ / 2) (t₂ / 48)) δ
    have ht1 : 0 < t₁ := by dsimp only [t₁]; positivity
    have ht2 : 0 < t₂ := lt_min (mul_pos hη hδ) (by positivity)
    have hε : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) hδ
    have ht21 : t₂ < t₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hε_le_δ : ε ≤ δ := min_le_right _ _
    have ht2_div : t₂ / (2 * η) ≤ δ / 2 := by
      have h1 : t₂ ≤ η * δ := min_le_left _ _
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hε_div : ε / t₂ ≤ δ / 2 := by
      have h1 : ε ≤ δ * t₂ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      rw [div_le_div_iff₀ ht2 (by norm_num)]; nlinarith
    have hε_div_48 : ε / t₂ ≤ 1 / 48 := by
      have h1 : ε ≤ t₂ / 48 := le_trans (min_le_left _ _) (min_le_right _ _)
      rw [div_le_div_iff₀ ht2 (by norm_num)]; linarith
    have hε_t1_48 : ε / t₁ ≤ 1 / 48 :=
      le_trans (div_le_div_of_nonneg_left hε.le ht2 ht21.le) hε_div_48
    have ht2_t1_16 : t₂ / t₁ ≤ 1 / 16 := by
      have h1 : t₂ ≤ t₁ / 16 := min_le_right _ _
      rw [div_le_div_iff₀ ht1 (by norm_num)]; linarith
    have ht1_2η : t₁ / (2 * η) = 1 / 48 := by dsimp only [t₁]; field_simp; ring
    have ht2_2η : t₂ / (2 * η) ≤ 1 / 768 := by
      have h1 : t₂ ≤ η / 384 := le_trans (min_le_right _ _) (by dsimp only [t₁]; linarith)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hsmall : 3 * (t₁ / (2 * η) + ε / t₁) + (4 / 3) * (t₂ / t₁) + t₂ / (2 * η) + ε / t₂ < 1 / 2 := by
      linarith
    -- Pick an ε-near maximizer (x0, y0) of compD η fnext
    have hlt : compD η fnext - ε < compD η fnext := by linarith
    obtain ⟨val, ⟨x0, y0, rfl⟩, hnear⟩ := exists_lt_of_lt_csSup hne_n hlt
    -- Sort y0 by σ
    obtain ⟨σ, hy01, hy12⟩ := exists_sort_perm y0
    let x : Fin 3 → ℝ := x0 ∘ σ
    let y : Fin 3 → ℝ := y0 ∘ σ
    have hnear' : compD η fnext - ε ≤ fnext x - Ubar y - PhiDelta η (x - y) := by
      have h1 : fnext x = fnext x0 := hreg_n.perm σ x0
      have h2 : Ubar y = Ubar y0 := Ubar_perm σ y0
      have h3 : PhiDelta η (x - y) = PhiDelta η (x0 - y0) := by
        have hsub : x - y = (x0 - y0) ∘ σ := by ext i; rfl
        rw [hsub]; exact PhiDelta_perm σ (x0 - y0)
      rw [h1, h2, h3]; exact hnear.le
    -- Obtain the exact maximizer p ∈ Δ_3 of PhiDelta η (x - y)
    obtain ⟨p, hp, hPhi_eq, hPhi_opt⟩ := exists_PhiDelta_max hη (x - y)
    -- Verify the subdifferential inequality for Ubar at y
    have hsub : ∀ ζ : Fin 3 → ℝ,
        Ubar (fun i => y i + ζ i) - Ubar y ≥
          (∑ i : Fin 3, p i * ζ i) - (1 / (2 * η)) * (∑ i : Fin 3, ζ i ^ 2) - ε := by
      intro ζ
      have hle_comp : fnext x - Ubar (fun i => y i + ζ i) - PhiDelta η (x - fun i => y i + ζ i) ≤ compD η fnext :=
        le_csSup hbdd_n ⟨x, fun i => y i + ζ i, rfl⟩
      have hPhi_le : PhiDelta η (x - fun i => y i + ζ i) ≤
          PhiDelta η (x - y) + (∑ i : Fin 3, p i * (-ζ i)) + (1 / (2 * η)) * (∑ i : Fin 3, (-ζ i) ^ 2) := by
        unfold PhiDelta
        refine csSup_le (PhiDelta_nonempty η _) ?_
        rintro v ⟨q, hq, rfl⟩
        have hsm := PhiDelta_smooth hη hp hPhi_opt (fun i => -ζ i) q hq
        rw [← hPhi_eq] at hsm
        have harg : ∀ i : Fin 3, (x - fun i => y i + ζ i) i = (x - y) i + (-ζ i) := fun i => by
          simp only [Pi.sub_apply]; ring
        simp_rw [harg]
        exact hsm
      have hneg1 : ∑ i : Fin 3, p i * (-ζ i) = -(∑ i : Fin 3, p i * ζ i) := by
        simp [mul_neg, sum_neg_distrib]
      have hneg2 : ∑ i : Fin 3, (-ζ i) ^ 2 = ∑ i : Fin 3, ζ i ^ 2 := by
        simp
      rw [hneg1, hneg2] at hPhi_le
      linarith
    -- Lock p 2 close to 1/6 via near_maximizer_locks_moat!
    have hlock := (near_maximizer_locks_moat hη ht1 ht2 ht21 hp hy01 hy12 hsub hsmall).2
    have hclose : |p 2 - 1 / 6| ≤ δ := le_trans hlock (by linarith)
    -- Apply moat_step_at_near_weight
    obtain ⟨M, hMg, hMb, v, hvb, hstep⟩ := moat_step_at_near_weight hh hη hp hδ.le hclose
    -- Apply IsBellmanUpperStep at x
    obtain ⟨j, hj⟩ := bellmanIter_isUpperStep hR hh.le k x M hMg hMb v hvb
    let ξ : Fin 3 → ℝ := fun i => (h / 2) * (M i j - v j) ^ 2
    have hfk_le : fk (fun i => x i + ξ i) - Ubar y - PhiDelta η ((fun i => x i + ξ i) - y) ≤ compD η fk :=
      le_csSup hbdd_k ⟨fun i => x i + ξ i, y, rfl⟩
    have hPhi_xi : PhiDelta η ((fun i => x i + ξ i) - y) ≤
        PhiDelta η (x - y) + (∑ i : Fin 3, p i * ξ i) + (1 / (2 * η)) * (∑ i : Fin 3, ξ i ^ 2) := by
      unfold PhiDelta
      refine csSup_le (PhiDelta_nonempty η _) ?_
      rintro val ⟨q, hq, rfl⟩
      have hsm := PhiDelta_smooth hη hp hPhi_opt ξ q hq
      rw [← hPhi_eq] at hsm
      have harg : ∀ i : Fin 3, ((fun i => x i + ξ i) - y) i = (x - y) i + ξ i := fun i => by
        simp only [Pi.sub_apply]; ring
      simp_rw [harg]
      exact hsm
    have ⟨hlin, hquad⟩ := hstep j
    have hfk_x : fnext x ≤ fk (fun i => x i + ξ i) := hj
    linarith
  -- Conclude by letting δ ↓ 0
  by_contra hgt
  push Not at hgt
  let gap := compD η fnext - (compD η fk + h * (125 / 1152) + 2 * h ^ 2 / η)
  have hgap : 0 < gap := sub_pos.mpr hgt
  have h13 : 0 < 1 + 3 * h := by linarith
  have hδ_pos : 0 < gap / (2 * (1 + 3 * h)) := div_pos hgap (by positivity)
  have hbd := hfor_all (gap / (2 * (1 + 3 * h))) hδ_pos
  have hmul : (1 + 3 * h) * (gap / (2 * (1 + 3 * h))) = gap / 2 := by
    field_simp [h13.ne']
  rw [hmul] at hbd
  dsimp only [gap] at hbd
  linarith

/-- **Theorem 8 (Unconditional Finite-`N` Bellman Upper Bound):**
For EVERY truncation bound `R ≥ 2` and EVERY step count `N ≥ 1`,
`bellmanIter R (1 / N) N 0 ≤ 125 / 1152 + 2 * √6 / (3 * √N)`. -/
theorem theorem8_bellman_upper {R : ℝ} (hR : 1 ≤ R) {N : ℕ} (hN : 1 ≤ N) :
    bellmanIter R (1 / (N : ℝ)) N (fun _ => 0) ≤
      125 / 1152 + 2 * Real.sqrt 6 / (3 * Real.sqrt (N : ℝ)) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hh : (0 : ℝ) < 1 / (N : ℝ) := div_pos one_pos hNr
  refine theorem8_finite_N_tuning hN ?_
  intro η hη
  have hbase : compD η (bellmanIter R (1 / (N : ℝ)) 0) ≤ η / 2 := by
    unfold compD
    refine csSup_le (compD_nonempty η _) ?_
    rintro val ⟨x, y, rfl⟩
    change g3 x - Ubar y - PhiDelta η (fun i => x i - y i) ≤ η / 2
    linarith [g3_le_Ubar x, Ubar_sub_le_max_sub x y, max3_sub_le_PhiDelta hη (fun i => x i - y i)]
  have hind : ∀ k : ℕ, compD η (bellmanIter R (1 / (N : ℝ)) k) ≤
      η / 2 + (k : ℝ) * ((1 / (N : ℝ)) * (125 / 1152) + 2 * (1 / (N : ℝ)) ^ 2 / η) := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      have hstep := bellmanIter_compD_step hR hh hη k
      push_cast
      linarith
  have hN_comp := hind N
  have hreg := bellmanIter_reg hR hh.le N
  have h0_le : bellmanIter R (1 / (N : ℝ)) N (fun _ => 0) - Ubar (fun _ => 0) -
      PhiDelta η ((fun _ => 0) - (fun _ => 0)) ≤ compD η (bellmanIter R (1 / (N : ℝ)) N) :=
    le_csSup (compD_bddAbove hη hreg.le_g3) ⟨fun _ => 0, fun _ => 0, rfl⟩
  have hsub0 : ((fun _ : Fin 3 => (0 : ℝ)) - (fun _ => 0)) = fun _ => 0 := by ext i; simp
  rw [Ubar_zero, hsub0, PhiDelta_zero hη] at h0_le
  have hsimp : (N : ℝ) * ((1 / (N : ℝ)) * (125 / 1152) + 2 * (1 / (N : ℝ)) ^ 2 / η) =
      125 / 1152 + 2 / (η * (N : ℝ)) := by
    have hneN : (N : ℝ) ≠ 0 := hNr.ne'
    have hneη : η ≠ 0 := hη.ne'
    field_simp
  linarith

/-! ### Smooth Log-Sum-Exp Lower Bound & Exact Limit `lim_{N → ∞} V_N(0) = 125/1152` -/

/-- Elementary zero-calculus quadratic upper bound `exp(-x) ≤ 1 - x + x^2 / 2` for `x ≥ 0`.
Follows directly from `1 + x + x^2 / 2 ≤ exp x` and `(1 + x + x^2 / 2)(1 - x + x^2 / 2) = 1 + x^4 / 4 ≥ 1`. -/
private lemma exp_neg_le_quad {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have hsum : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    linarith
  have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
  have hprod : 1 ≤ (1 + x + x ^ 2 / 2) * (1 - x + x ^ 2 / 2) := by
    nlinarith [sq_nonneg (x ^ 2)]
  have hexp_inv : Real.exp (-x) * (1 + x + x ^ 2 / 2) ≤ 1 := by
    calc Real.exp (-x) * (1 + x + x ^ 2 / 2)
        ≤ Real.exp (-x) * Real.exp x := mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ = Real.exp (-x + x) := (Real.exp_add (-x) x).symm
      _ = 1 := by simp
  nlinarith

/-- One branch of the smoothed minimum potential `G_β(u)` with cutoff `a = 5/12`. -/
def gBranch (β : ℝ) (u : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) : ℝ :=
  -(5 / 12 : ℝ) * t - β * Real.log (∑ k : Fin 3, Real.exp (-(u k + if k = i then t else 0) / β))

/-- Closed-form maximizer `t*(i) ≥ 0` of `t ↦ gBranch β u i t`. -/
def tOpt (β : ℝ) (u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  max 0 (β * Real.log ((7 / 5 : ℝ) * Real.exp (-u i / β) /
    ∑ k : Fin 3, if k = i then 0 else Real.exp (-u k / β)))

/-- Smoothed lower-bound potential `G_β(u) = max_{i ∈ Fin 3} gBranch β u i (tOpt β u i)`. -/
def Gbeta (β : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  max (max (gBranch β u 0 (tOpt β u 0)) (gBranch β u 1 (tOpt β u 1))) (gBranch β u 2 (tOpt β u 2))

private lemma sum_other_exp_pos (β : ℝ) (u : Fin 3 → ℝ) (i : Fin 3) :
    0 < ∑ k : Fin 3, if k = i then (0 : ℝ) else Real.exp (-u k / β) := by
  fin_cases i <;> simp only [Fin.sum_univ_three] <;> norm_num <;> positivity

private lemma sum_branch_exp_eq (β : ℝ) (u : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    (∑ k : Fin 3, Real.exp (-(u k + if k = i then t else 0) / β)) =
    (∑ k : Fin 3, if k = i then (0 : ℝ) else Real.exp (-u k / β)) +
      Real.exp (-u i / β) * Real.exp (-t / β) := by
  have hsplit : Real.exp (-(u i + t) / β) = Real.exp (-u i / β) * Real.exp (-t / β) := by
    rw [← Real.exp_add]; congr 1; ring
  match i with
  | 0 | 1 =>
    simp only [Fin.sum_univ_three, Fin.reduceEq, ↓reduceIte, add_zero]
    rw [hsplit]; ring
  | 2 =>
    simp only [Fin.sum_univ_three, Fin.reduceEq, ↓reduceIte, add_zero]
    rw [hsplit]

/-- Exact optimality of `tOpt β u i`: `gBranch β u i t ≤ gBranch β u i (tOpt β u i)` for all `t ≥ 0`. -/
private lemma gBranch_le_opt {β : ℝ} (hβ : 0 < β) (u : Fin 3 → ℝ) (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    gBranch β u i t ≤ gBranch β u i (tOpt β u i) := by
  let S := ∑ k : Fin 3, if k = i then (0 : ℝ) else Real.exp (-u k / β)
  let E := Real.exp (-u i / β)
  have hS : 0 < S := sum_other_exp_pos β u i
  have hE : 0 < E := Real.exp_pos _
  let t' := tOpt β u i
  let A := S + E * Real.exp (-t' / β)
  have hA : 0 < A := by positivity
  let w := E * Real.exp (-t' / β) / A
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := (div_le_one hA).mpr (by linarith)
  have h1w : 1 - w = S / A := by dsimp only [w, A]; field_simp [hA.ne']; ring
  -- Key KKT inequality: (5/12 - w) * (t - t') ≥ 0
  have hkkt : 0 ≤ (5 / 12 - w) * (t - t') := by
    by_cases hpos : 0 < β * Real.log ((7 / 5 : ℝ) * E / S)
    · have ht'_eq : t' = β * Real.log ((7 / 5 : ℝ) * E / S) := max_eq_right hpos.le
      have hexp : Real.exp (-t' / β) = S / ((7 / 5 : ℝ) * E) := by
        rw [ht'_eq]
        have hdiv : -(β * Real.log ((7 / 5 : ℝ) * E / S)) / β = -Real.log ((7 / 5 : ℝ) * E / S) := by
          field_simp [hβ.ne']
        rw [hdiv, Real.exp_neg, Real.exp_log (by positivity)]
        field_simp [hS.ne', hE.ne']
      have hw_eq : w = 5 / 12 := by
        dsimp only [w, A]; rw [hexp]; field_simp [hS.ne', hE.ne']; ring
      rw [hw_eq]; simp
    · push Not at hpos
      have ht'_eq : t' = 0 := max_eq_left hpos
      have hlog : Real.log ((7 / 5 : ℝ) * E / S) ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact hpos.not_gt (mul_pos hβ hgt)
      have hratio : (7 / 5 : ℝ) * E / S ≤ 1 := by
        have := Real.exp_le_exp.mpr hlog
        rwa [Real.exp_log (by positivity), Real.exp_zero] at this
      have h75 : 7 * E ≤ 5 * S := by
        have := (div_le_one hS).mp hratio; linarith
      have hw_le : w ≤ 5 / 12 := by
        dsimp only [w, A]; rw [ht'_eq, neg_zero, zero_div, Real.exp_zero, mul_one]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      rw [ht'_eq, sub_zero]
      exact mul_nonneg (by linarith) ht
  -- Convexity of exp: (S + E * exp(-t/β)) / A ≥ exp(-w * (t - t') / β)
  let x := -(t - t') / β
  have hjensen : Real.exp (w * x) ≤ (S + E * Real.exp (-t / β)) / A := by
    have hrew : (S + E * Real.exp (-t / β)) / A = (1 - w) + w * Real.exp x := by
      have hexp_split : Real.exp (-t / β) = Real.exp (-t' / β) * Real.exp x := by
        rw [← Real.exp_add]; congr 1; dsimp only [x]; ring
      rw [h1w, hexp_split]; dsimp only [w]; field_simp [hA.ne']
    rw [hrew]
    have h1 := Real.add_one_le_exp (-w * x)
    have h2 := Real.add_one_le_exp ((1 - w) * x)
    have hcomb : 1 ≤ (1 - w) * Real.exp (-w * x) + w * Real.exp ((1 - w) * x) := by
      have ha := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hw1)
      have hb := mul_le_mul_of_nonneg_left h2 hw0
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (w * x)).le
    have hl : Real.exp (w * x) * ((1 - w) * Real.exp (-w * x) + w * Real.exp ((1 - w) * x)) =
        (1 - w) + w * Real.exp x := by
      rw [mul_add]
      have ha : Real.exp (w * x) * ((1 - w) * Real.exp (-w * x)) = 1 - w := by
        calc Real.exp (w * x) * ((1 - w) * Real.exp (-w * x))
            = (1 - w) * (Real.exp (w * x) * Real.exp (-w * x)) := by ring
          _ = (1 - w) * Real.exp (w * x + -w * x) := by rw [← Real.exp_add]
          _ = 1 - w := by simp
      have hb : Real.exp (w * x) * (w * Real.exp ((1 - w) * x)) = w * Real.exp x := by
        calc Real.exp (w * x) * (w * Real.exp ((1 - w) * x))
            = w * (Real.exp (w * x) * Real.exp ((1 - w) * x)) := by ring
          _ = w * Real.exp (w * x + (1 - w) * x) := by rw [← Real.exp_add]
          _ = w * Real.exp x := by congr 2; ring
      rw [ha, hb]
    linarith
  have hlog_le : w * x ≤ Real.log ((S + E * Real.exp (-t / β)) / A) := by
    have := Real.log_le_log (Real.exp_pos _) hjensen
    rwa [Real.log_exp] at this
  rw [Real.log_div (by positivity) hA.ne'] at hlog_le
  have hmulβ := mul_le_mul_of_nonneg_left hlog_le hβ.le
  have hwx : β * (w * x) = -w * (t - t') := by dsimp only [x]; field_simp [hβ.ne']
  unfold gBranch
  rw [sum_branch_exp_eq, sum_branch_exp_eq]
  change -(5 / 12 : ℝ) * t - β * Real.log (S + E * Real.exp (-t / β)) ≤
    -(5 / 12 : ℝ) * t' - β * Real.log A
  linarith

/-- Strict improvement at `tOpt > 0`: if `7 * E_k > 5 * S_k`, then `gBranch β u k 0 < gBranch β u k (tOpt β u k)`. -/
private lemma gBranch_zero_lt_opt {β : ℝ} (hβ : 0 < β) (u : Fin 3 → ℝ) (k : Fin 3)
    (hgt : 5 * (∑ m : Fin 3, if m = k then (0 : ℝ) else Real.exp (-u m / β)) <
      7 * Real.exp (-u k / β)) :
    gBranch β u k 0 < gBranch β u k (tOpt β u k) := by
  let S := ∑ m : Fin 3, if m = k then (0 : ℝ) else Real.exp (-u m / β)
  let E := Real.exp (-u k / β)
  have hS : 0 < S := sum_other_exp_pos β u k
  have hE : 0 < E := Real.exp_pos _
  let r := (7 / 5 : ℝ) * E / S
  have hr1 : 1 < r := by
    dsimp only [r]; rw [one_lt_div hS]; linarith
  let x := Real.log r
  have hx : 0 < x := Real.log_pos hr1
  have hr_eq : Real.exp x = r := Real.exp_log (by linarith)
  have htopt : tOpt β u k = β * x := max_eq_right (mul_pos hβ hx).le
  have h1 : 1 + (-(5 / 12 : ℝ) * x) < Real.exp (-(5 / 12 : ℝ) * x) := by
    linarith [Real.add_one_lt_exp (ne_of_lt (show -(5 / 12 : ℝ) * x < 0 by linarith))]
  have h2 : 1 + ((7 / 12 : ℝ) * x) < Real.exp ((7 / 12 : ℝ) * x) := by
    linarith [Real.add_one_lt_exp (ne_of_gt (show 0 < (7 / 12 : ℝ) * x by linarith))]
  have hcomb : 1 < (7 / 12 : ℝ) * Real.exp (-(5 / 12 : ℝ) * x) +
      (5 / 12 : ℝ) * Real.exp ((7 / 12 : ℝ) * x) := by linarith
  have hmul := mul_lt_mul_of_pos_left hcomb (Real.exp_pos ((5 / 12 : ℝ) * x))
  have hrew : Real.exp ((5 / 12 : ℝ) * x) *
      ((7 / 12 : ℝ) * Real.exp (-(5 / 12 : ℝ) * x) +
       (5 / 12 : ℝ) * Real.exp ((7 / 12 : ℝ) * x)) = 7 / 12 + (5 / 12 : ℝ) * r := by
    rw [mul_add]
    have ha : Real.exp ((5 / 12 : ℝ) * x) * ((7 / 12 : ℝ) * Real.exp (-(5 / 12 : ℝ) * x)) = 7 / 12 := by
      calc _ = (7 / 12 : ℝ) * (Real.exp ((5 / 12 : ℝ) * x) * Real.exp (-(5 / 12 : ℝ) * x)) := by ring
        _ = (7 / 12 : ℝ) * Real.exp ((5 / 12 : ℝ) * x + -(5 / 12 : ℝ) * x) := by rw [← Real.exp_add]
        _ = 7 / 12 := by simp
    have hb : Real.exp ((5 / 12 : ℝ) * x) * ((5 / 12 : ℝ) * Real.exp ((7 / 12 : ℝ) * x)) = (5 / 12 : ℝ) * r := by
      calc _ = (5 / 12 : ℝ) * (Real.exp ((5 / 12 : ℝ) * x) * Real.exp ((7 / 12 : ℝ) * x)) := by ring
        _ = (5 / 12 : ℝ) * Real.exp ((5 / 12 : ℝ) * x + (7 / 12 : ℝ) * x) := by rw [← Real.exp_add]
        _ = (5 / 12 : ℝ) * Real.exp x := by congr 2; ring
        _ = (5 / 12 : ℝ) * r := by rw [hr_eq]
    rw [ha, hb]
  rw [mul_one, hrew] at hmul
  have hlog_lt : (5 / 12 : ℝ) * x < Real.log (7 / 12 + (5 / 12 : ℝ) * r) := by
    have := Real.log_lt_log (Real.exp_pos _) hmul
    rwa [Real.log_exp] at this
  have hratio_eq : 7 / 12 + (5 / 12 : ℝ) * r = (S + E) / ((12 / 7 : ℝ) * S) := by
    dsimp only [r]; field_simp [hS.ne']
  rw [hratio_eq, Real.log_div (by positivity) (by positivity)] at hlog_lt
  have hexp_t : E * Real.exp (-tOpt β u k / β) = (5 / 7 : ℝ) * S := by
    rw [htopt]
    have hdiv : -(β * x) / β = -x := by field_simp [hβ.ne']
    rw [hdiv, Real.exp_neg, hr_eq]
    dsimp only [r]; field_simp [hS.ne', hE.ne']
  unfold gBranch
  rw [sum_branch_exp_eq, sum_branch_exp_eq]
  change -(5 / 12 : ℝ) * 0 - β * Real.log (S + E * Real.exp (-0 / β)) <
    -(5 / 12 : ℝ) * tOpt β u k - β * Real.log (S + E * Real.exp (-tOpt β u k / β))
  rw [hexp_t, htopt, neg_zero, zero_div, Real.exp_zero, mul_one, mul_zero, zero_sub]
  have hS12 : S + (5 / 7 : ℝ) * S = (12 / 7 : ℝ) * S := by ring
  rw [hS12]
  have hmulβ := mul_lt_mul_of_pos_left hlog_lt hβ
  linarith

private lemma Gbeta_le_g3 {β : ℝ} (hβ : 0 < β) (u : Fin 3 → ℝ) : Gbeta β u ≤ g3 u := by
  have hbranch (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) : gBranch β u i t ≤ g3 u := by
    -- Among the two indices k ≠ i, at least one has u k ≤ med3 u = g3 u
    have hex : ∃ k : Fin 3, k ≠ i ∧ u k ≤ g3 u := by
      obtain ⟨σ, h01, h12⟩ := exists_sort_perm u
      have hmed : g3 u = u (σ 1) := by
        have hp := med3_perm σ u
        unfold g3; rw [← hp]
        unfold med3; simp only [Function.comp_apply]
        rw [min_eq_left h01, max_eq_right h01, min_eq_left h12, max_eq_right h01]
      by_cases h0 : σ 0 ≠ i
      · exact ⟨σ 0, h0, by rw [hmed]; exact h01⟩
      · exact ⟨σ 1, fun h => h0 (by rw [← h]; exact σ.injective.ne (by decide)), by rw [hmed]⟩
    obtain ⟨k, hki, huk⟩ := hex
    have hterm : Real.exp (-g3 u / β) ≤ ∑ m : Fin 3, Real.exp (-(u m + if m = i then t else 0) / β) := by
      have h1 : Real.exp (-g3 u / β) ≤ Real.exp (-(u k + if k = i then t else 0) / β) := by
        simp only [hki, ↓reduceIte, add_zero]
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right (by linarith) hβ.le
      exact le_trans h1
        (Finset.single_le_sum (f := fun m : Fin 3 => Real.exp (-(u m + if m = i then t else 0) / β))
          (fun m _ => (Real.exp_pos _).le) (mem_univ k))
    have hlog := Real.log_le_log (Real.exp_pos _) hterm
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hβ.le
    have hmul_eq : β * (-g3 u / β) = -g3 u := by field_simp [hβ.ne']
    unfold gBranch
    linarith
  unfold Gbeta
  exact max_le (max_le (hbranch 0 (le_max_left _ _)) (hbranch 1 (le_max_left _ _)))
    (hbranch 2 (le_max_left _ _))

private lemma Gbeta_zero_ge {β : ℝ} (hβ : 0 < β) :
    -β * Real.log 3 ≤ Gbeta β (fun _ => 0) := by
  have h0 : -β * Real.log 3 = gBranch β (fun _ => 0) 0 0 := by
    unfold gBranch
    simp only [Fin.sum_univ_three, ite_self, add_zero, neg_zero, zero_div, Real.exp_zero, mul_zero, zero_sub]
    norm_num
  rw [h0]
  exact le_trans (gBranch_le_opt hβ _ 0 le_rfl) (le_trans (le_max_left _ _) (le_max_left _ _))

private lemma Gbeta_mono {β : ℝ} (hβ : 0 < β) {u v : Fin 3 → ℝ} (huv : ∀ i, u i ≤ v i) :
    Gbeta β u ≤ Gbeta β v := by
  have hbr (i : Fin 3) : gBranch β u i (tOpt β u i) ≤ Gbeta β v := by
    have h1 : gBranch β u i (tOpt β u i) ≤ gBranch β v i (tOpt β u i) := by
      unfold gBranch
      have hsum : ∑ k : Fin 3, Real.exp (-(v k + if k = i then tOpt β u i else 0) / β) ≤
          ∑ k : Fin 3, Real.exp (-(u k + if k = i then tOpt β u i else 0) / β) :=
        sum_le_sum fun k _ => Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [huv k]) hβ.le)
      have hpos : 0 < ∑ k : Fin 3, Real.exp (-(v k + if k = i then tOpt β u i else 0) / β) :=
        sum_pos (fun k _ => Real.exp_pos _) univ_nonempty
      have hlog := Real.log_le_log hpos hsum
      nlinarith
    have h2 := gBranch_le_opt hβ v i (t := tOpt β u i) (le_max_left 0 _)
    have h3 : gBranch β v i (tOpt β v i) ≤ Gbeta β v := by
      unfold Gbeta
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_max_right _ _
    linarith
  unfold Gbeta
  exact max_le (max_le (hbr 0) (hbr 1)) (hbr 2)

private lemma Gbeta_shift {β : ℝ} (hβ : 0 < β) (u : Fin 3 → ℝ) (c : ℝ) :
    Gbeta β (fun i => u i + c) = Gbeta β u + c := by
  have hbr_shift (i : Fin 3) (t : ℝ) :
      gBranch β (fun k => u k + c) i t = gBranch β u i t + c := by
    unfold gBranch
    have hsum : (∑ k : Fin 3, Real.exp (-(u k + c + if k = i then t else 0) / β)) =
        Real.exp (-c / β) * (∑ k : Fin 3, Real.exp (-(u k + if k = i then t else 0) / β)) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [← Real.exp_add]; congr 1; ring
    have hpos : 0 < ∑ k : Fin 3, Real.exp (-(u k + if k = i then t else 0) / β) :=
      sum_pos (fun k _ => Real.exp_pos _) univ_nonempty
    rw [hsum, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
    have hmul : β * (-c / β) = -c := by field_simp [hβ.ne']
    linarith
  have ht_eq (i : Fin 3) : tOpt β (fun k => u k + c) i = tOpt β u i := by
    unfold tOpt
    congr 2; congr 1
    have hnum : Real.exp (-(u i + c) / β) = Real.exp (-c / β) * Real.exp (-u i / β) := by
      rw [← Real.exp_add]; congr 1; ring
    have hden : (∑ k : Fin 3, if k = i then (0 : ℝ) else Real.exp (-(u k + c) / β)) =
        Real.exp (-c / β) * (∑ k : Fin 3, if k = i then (0 : ℝ) else Real.exp (-u k / β)) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      split_ifs with h
      · simp
      · rw [← Real.exp_add]; congr 1; ring
    rw [hnum, hden]
    have hne : Real.exp (-c / β) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hne]
  unfold Gbeta
  simp only [ht_eq, hbr_shift, max_add]

/-- Core one-step lower bound for `Gbeta`:
`bellmanStep R h (Gbeta β) u ≥ Gbeta β u + h * (125/1152) - 2 * h^2 * R^4 / β`. -/
lemma Gbeta_bellman_step {R h β : ℝ} (hR : 1 ≤ R) (hh : 0 < h) (hβ : 0 < β) (u : Fin 3 → ℝ) :
    Gbeta β u + h * (125 / 1152) - 2 * h ^ 2 * R ^ 4 / β ≤ bellmanStep R h (Gbeta β) u := by
  have hR0 : 0 ≤ R := by linarith
  -- Choose the maximizing branch iStar of Gbeta β u
  have hex_i : ∃ iStar : Fin 3, Gbeta β u = gBranch β u iStar (tOpt β u iStar) := by
    unfold Gbeta
    rcases max_choice (max (gBranch β u 0 (tOpt β u 0)) (gBranch β u 1 (tOpt β u 1)))
      (gBranch β u 2 (tOpt β u 2)) with h01 | h2
    · rcases max_choice (gBranch β u 0 (tOpt β u 0)) (gBranch β u 1 (tOpt β u 1)) with h0 | h1
      · exact ⟨0, by rw [h01, h0]⟩
      · exact ⟨1, by rw [h01, h1]⟩
    · exact ⟨2, h2⟩
  obtain ⟨iStar, hiStar⟩ := hex_i
  let tStar := tOpt β u iStar
  have htStar0 : 0 ≤ tStar := le_max_left 0 _
  let Z := ∑ k : Fin 3, Real.exp (-(u k + if k = iStar then tStar else 0) / β)
  have hZ : 0 < Z := sum_pos (fun k _ => Real.exp_pos _) univ_nonempty
  let p : Fin 3 → ℝ := fun k => Real.exp (-(u k + if k = iStar then tStar else 0) / β) / Z
  have hp_simp : Simplex p := by
    refine ⟨fun k => div_nonneg (Real.exp_pos _).le hZ.le, ?_⟩
    dsimp only [p]; rw [← sum_div, div_self hZ.ne']
  -- Prove p ∈ S_1(5/12)!
  have hp_S1 : InS1Cut (5 / 12) p := by
    refine ⟨hp_simp, ?_⟩
    by_cases ht_pos : 0 < tStar
    · right; refine ⟨iStar, ?_⟩
      let S := ∑ k : Fin 3, if k = iStar then (0 : ℝ) else Real.exp (-u k / β)
      let E := Real.exp (-u iStar / β)
      have hS : 0 < S := sum_other_exp_pos β u iStar
      have hE : 0 < E := Real.exp_pos _
      have ht_eq : tStar = β * Real.log ((7 / 5 : ℝ) * E / S) := by
        dsimp only [tStar, tOpt] at ht_pos ⊢
        rcases max_choice 0 (β * Real.log ((7 / 5 : ℝ) * E / S)) with h0 | h1
        · linarith
        · exact h1
      have hexp : E * Real.exp (-tStar / β) = (5 / 7 : ℝ) * S := by
        rw [ht_eq]
        have hdiv : -(β * Real.log ((7 / 5 : ℝ) * E / S)) / β = -Real.log ((7 / 5 : ℝ) * E / S) := by
          field_simp [hβ.ne']
        rw [hdiv, Real.exp_neg, Real.exp_log (by positivity)]
        field_simp [hS.ne', hE.ne']
      have hZ_eq : Z = (12 / 7 : ℝ) * S := by
        dsimp only [Z]; rw [sum_branch_exp_eq]; change S + E * Real.exp (-tStar / β) = _; rw [hexp]; ring
      have hnum_eq : Real.exp (-(u iStar + tStar) / β) = (5 / 7 : ℝ) * S := by
        have : Real.exp (-(u iStar + tStar) / β) = E * Real.exp (-tStar / β) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [this, hexp]
      dsimp only [p]; simp only [↓reduceIte]; rw [hnum_eq, hZ_eq]; field_simp [hS.ne']
    · left
      have ht0 : tStar = 0 := le_antisymm (le_of_not_gt ht_pos) htStar0
      intro k
      by_contra hgt
      push Not at hgt
      let Sk := ∑ m : Fin 3, if m = k then (0 : ℝ) else Real.exp (-u m / β)
      let Ek := Real.exp (-u k / β)
      have hZ_eq : Z = Sk + Ek := by
        dsimp only [Z]; rw [ht0]
        simp only [ite_self, add_zero]
        dsimp only [Sk, Ek]
        fin_cases k <;> simp only [Fin.sum_univ_three] <;> norm_num <;> ring
      have hpk_eq : p k = Ek / (Sk + Ek) := by
        dsimp only [p]; rw [ht0, ite_self, add_zero, hZ_eq]
      rw [hpk_eq] at hgt
      have h75 : 5 * Sk < 7 * Ek := by
        have hpos : 0 < Sk + Ek := by rw [← hZ_eq]; exact hZ
        have := (div_lt_div_iff₀ (by norm_num) hpos).mp hgt
        linarith
      have hstrict := gBranch_zero_lt_opt hβ u k h75
      have hzero_eq : gBranch β u k 0 = gBranch β u iStar tStar := by
        rw [ht0]; unfold gBranch; simp
      have hle_max : gBranch β u k (tOpt β u k) ≤ Gbeta β u := by
        unfold Gbeta
        fin_cases k
        · exact le_trans (le_max_left _ _) (le_max_left _ _)
        · exact le_trans (le_max_right _ _) (le_max_left _ _)
        · exact le_max_right _ _
      linarith
  -- Now prove bellmanStep R h (Gbeta β) u ≥ Gbeta β u + h*(125/1152) - 2*h^2*R^4/β
  refine le_csInf (bellmanStep_nonempty hR (Gbeta β) u) ?_
  rintro val ⟨M, hM, rfl⟩
  -- Apply Theorem 3 to get a column j with halfVar p M j ≥ 125/1152
  obtain ⟨j, hj⟩ := theorem3_k3_lower_bound hp_S1 hM.1
  have hcol_ge : Gbeta β u + h * (125 / 1152) - 2 * h ^ 2 * R ^ 4 / β ≤
      colInf R h (Gbeta β) u M j := by
    refine le_csInf (colInf_nonempty hR0 (Gbeta β) u M j) ?_
    rintro y ⟨v, hv, rfl⟩
    let ξ : Fin 3 → ℝ := fun k => (h / 2) * (M k j - v) ^ 2
    have hξ0 : ∀ k, 0 ≤ ξ k := fun k => by dsimp only [ξ]; positivity
    have hξ_hi : ∀ k, ξ k ≤ 2 * h * R ^ 2 := fun k => by
      have hm := abs_le.mp (hM.2 k j)
      have hv' := abs_le.mp hv
      have hsq : (M k j - v) ^ 2 ≤ 4 * R ^ 2 := by nlinarith
      dsimp only [ξ]; nlinarith
    -- Linear drift ∑ p_k ξ_k ≥ h * halfVar p M j ≥ h * (125/1152)
    have hlin : h * (125 / 1152) ≤ ∑ k : Fin 3, p k * ξ k := by
      let m := ∑ k : Fin 3, p k * M k j
      have hvar_min : halfVar p M j ≤ (1 / 2) * ∑ k : Fin 3, p k * (M k j - v) ^ 2 := by
        unfold halfVar Base.column
        have hident : (∑ k : Fin 3, p k * (M k j - v) ^ 2) - (∑ k : Fin 3, p k * (M k j - m) ^ 2) =
            (m - v) ^ 2 := by
          have hexp : ∀ k : Fin 3, p k * (M k j - v) ^ 2 - p k * (M k j - m) ^ 2 =
              2 * (m - v) * (p k * M k j) + p k * (v ^ 2 - m ^ 2) := fun k => by ring
          rw [← sum_sub_distrib]
          simp_rw [hexp, sum_add_distrib, ← mul_sum, ← sum_mul, hp_simp.2]
          dsimp only [m]; ring
        nlinarith [sq_nonneg (m - v)]
      have hrew : ∑ k : Fin 3, p k * ξ k = h * ((1 / 2) * ∑ k : Fin 3, p k * (M k j - v) ^ 2) := by
        dsimp only [ξ]; rw [mul_sum, mul_sum]; refine sum_congr rfl fun k _ => by ring
      rw [hrew]
      nlinarith
    -- Quadratic bound ∑ p_k ξ_k^2 ≤ 4 * h^2 * R^4
    have hquad : ∑ k : Fin 3, p k * ξ k ^ 2 ≤ 4 * h ^ 2 * R ^ 4 := by
      calc ∑ k : Fin 3, p k * ξ k ^ 2
          ≤ ∑ k : Fin 3, p k * (2 * h * R ^ 2) ^ 2 :=
            sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
              (sq_le_sq' (by linarith [hξ0 k, hξ_hi k]) (hξ_hi k)) (hp_simp.1 k)
        _ = (2 * h * R ^ 2) ^ 2 := by rw [← sum_mul, hp_simp.2, one_mul]
        _ = 4 * h ^ 2 * R ^ 4 := by ring
    -- Apply exp_neg_le_quad + add_one_le_exp
    have hexp_sum :
        (∑ k : Fin 3, p k * Real.exp (-ξ k / β)) ≤
          Real.exp (-(∑ k : Fin 3, p k * ξ k) / β + (∑ k : Fin 3, p k * ξ k ^ 2) / (2 * β ^ 2)) := by
      have hstep1 : ∑ k : Fin 3, p k * Real.exp (-ξ k / β) ≤
          ∑ k : Fin 3, p k * (1 - ξ k / β + (ξ k / β) ^ 2 / 2) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (by simpa [neg_div] using exp_neg_le_quad (div_nonneg (hξ0 k) hβ.le)) (hp_simp.1 k)
      have hrew1 : ∑ k : Fin 3, p k * (1 - ξ k / β + (ξ k / β) ^ 2 / 2) =
          1 + (-(∑ k : Fin 3, p k * ξ k) / β + (∑ k : Fin 3, p k * ξ k ^ 2) / (2 * β ^ 2)) := by
        simp only [Fin.sum_univ_three] at hp_simp ⊢
        have hsum1 : p 0 + p 1 + p 2 = 1 := by simpa [Fin.sum_univ_three] using hp_simp.2
        have hne : β ≠ 0 := hβ.ne'
        field_simp [hne]; linear_combination (2 * β ^ 2) * hsum1
      rw [hrew1] at hstep1
      have hexp1 := Real.add_one_le_exp
        (-(∑ k : Fin 3, p k * ξ k) / β + (∑ k : Fin 3, p k * ξ k ^ 2) / (2 * β ^ 2))
      linarith
    have hpos_sum : 0 < ∑ k : Fin 3, p k * Real.exp (-ξ k / β) :=
      sum_pos (fun k _ => mul_pos (div_pos (Real.exp_pos _) hZ) (Real.exp_pos _)) univ_nonempty
    have hlog := Real.log_le_log hpos_sum hexp_sum
    rw [Real.log_exp] at hlog
    -- Relate gBranch β (u + ξ) iStar tStar to gBranch β u iStar tStar - β * log (∑ p_k exp(-ξ_k/β))
    have hbr_diff : gBranch β (fun k => u k + ξ k) iStar tStar =
        gBranch β u iStar tStar - β * Real.log (∑ k : Fin 3, p k * Real.exp (-ξ k / β)) := by
      unfold gBranch
      have hfac : (∑ k : Fin 3, Real.exp (-(u k + ξ k + if k = iStar then tStar else 0) / β)) =
          Z * (∑ k : Fin 3, p k * Real.exp (-ξ k / β)) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        dsimp only [p]
        rw [← mul_assoc, mul_div_cancel₀ _ hZ.ne', ← Real.exp_add]
        congr 1; ring
      rw [hfac, Real.log_mul hZ.ne' hpos_sum.ne']
      ring
    have hG_ge : gBranch β (fun k => u k + ξ k) iStar tStar ≤ Gbeta β (fun k => u k + ξ k) := by
      refine le_trans (gBranch_le_opt hβ _ iStar htStar0) ?_
      unfold Gbeta
      fin_cases iStar
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_max_right _ _
    have hmulβ := mul_le_mul_of_nonneg_left hlog hβ.le
    have hsimpβ : β * (-(∑ k : Fin 3, p k * ξ k) / β + (∑ k : Fin 3, p k * ξ k ^ 2) / (2 * β ^ 2)) =
        -(∑ k : Fin 3, p k * ξ k) + (∑ k : Fin 3, p k * ξ k ^ 2) / (2 * β) := by
      field_simp [hβ.ne']
    have hquad_div : (∑ k : Fin 3, p k * ξ k ^ 2) / (2 * β) ≤ 2 * h ^ 2 * R ^ 4 / β := by
      rw [div_le_div_iff₀ (by positivity) hβ]; nlinarith
    linarith
  match j with
  | 0 => exact le_trans hcol_ge (le_trans (le_max_left _ _) (le_max_left _ _))
  | 1 => exact le_trans hcol_ge (le_trans (le_max_right _ _) (le_max_left _ _))
  | 2 => exact le_trans hcol_ge (le_max_right _ _)

/-- **Theorem 8 (Unconditional Finite-`N` Bellman Lower Bound):**
For EVERY `R ≥ 1`, `N ≥ 1`, and `β > 0`:
`125 / 1152 - β * log 3 - 2 * R^4 / (N * β) ≤ bellmanIter R (1 / N) N 0`. -/
theorem theorem8_bellman_lower {R β : ℝ} (hR : 1 ≤ R) (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N) :
    125 / 1152 - β * Real.log 3 - 2 * R ^ 4 / ((N : ℝ) * β) ≤
      bellmanIter R (1 / (N : ℝ)) N (fun _ => 0) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let h : ℝ := 1 / (N : ℝ)
  have hh : 0 < h := div_pos one_pos hNr
  let δ : ℝ := h * (125 / 1152) - 2 * h ^ 2 * R ^ 4 / β
  have hind : ∀ k : ℕ, ∀ u : Fin 3 → ℝ, Gbeta β u + (k : ℝ) * δ ≤ bellmanIter R h k u := by
    intro k
    induction k with
    | zero =>
      intro u
      change Gbeta β u + (0 : ℕ) * δ ≤ g3 u
      simpa using Gbeta_le_g3 hβ u
    | succ k ih =>
      intro u
      have hm_shift : ∀ v w, (∀ i, v i ≤ w i) →
          Gbeta β v + (k : ℝ) * δ ≤ Gbeta β w + (k : ℝ) * δ :=
        fun _ _ hvw => by linarith [Gbeta_mono hβ hvw]
      have hstep1 := bellmanStep_mono_fn hR hh.le hm_shift ih u
      have hshift_eq : bellmanStep R h (fun v => Gbeta β v + (k : ℝ) * δ) u =
          bellmanStep R h (Gbeta β) u + (k : ℝ) * δ := by
        have hcol_eq (M : Fin 3 → Fin 3 → ℝ) (j : Fin 3) :
            colInf R h (fun v => Gbeta β v + (k : ℝ) * δ) u M j =
            colInf R h (Gbeta β) (fun i => u i + (k : ℝ) * δ) M j := by
          unfold colInf; congr 1; ext y; simp only [Set.mem_ofPred_eq]
          constructor <;> rintro ⟨v, hv, rfl⟩ <;> refine ⟨v, hv, ?_⟩
          · rw [← Gbeta_shift hβ]; congr 1; ext i; ring
          · rw [← Gbeta_shift hβ]; congr 1; ext i; ring
        have hstep_eq : bellmanStep R h (fun v => Gbeta β v + (k : ℝ) * δ) u =
            bellmanStep R h (Gbeta β) (fun i => u i + (k : ℝ) * δ) := by
          unfold bellmanStep; simp only [hcol_eq]
        rw [hstep_eq, bellmanStep_shift hR hh.le (fun _ _ hvw => Gbeta_mono hβ hvw) (Gbeta_shift hβ)]
      have hstep2 := Gbeta_bellman_step hR hh hβ u
      push_cast
      change Gbeta β u + ((k : ℝ) + 1) * δ ≤ bellmanStep R h (bellmanIter R h k) u
      dsimp only [δ] at hstep1 hshift_eq ⊢
      linarith
  have hN_low := hind N (fun _ => 0)
  have h0_ge := Gbeta_zero_ge hβ
  have hNδ : (N : ℝ) * δ = 125 / 1152 - 2 * R ^ 4 / ((N : ℝ) * β) := by
    dsimp only [δ, h]
    have hneN : (N : ℝ) ≠ 0 := hNr.ne'
    have hneβ : β ≠ 0 := hβ.ne'
    field_simp
  linarith

/-- **Theorem 8 (Exact HJI Ceiling Limit `D_HJI(f_3) = 125/1152`):**
For EVERY fixed truncation bound `R ≥ 1` (in particular `R ≥ 2`),
`lim_{N → ∞} V_N(0) = 125 / 1152`! -/
theorem theorem8_exact_limit {R : ℝ} (hR : 1 ≤ R) :
    Filter.Tendsto (fun N : ℕ => bellmanIter R (1 / (N : ℝ)) N (fun _ => 0))
      Filter.atTop (nhds (125 / 1152)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := max (2 * Real.sqrt 6 / 3) (Real.log 3 + 2 * R ^ 4)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((C / ε) ^ 2)
  refine ⟨max 1 N0, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNN0 : N0 ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNr
  have hup := theorem8_bellman_upper hR hN1
  let β : ℝ := 1 / Real.sqrt (N : ℝ)
  have hβ_pos : 0 < β := div_pos one_pos hsqrtN_pos
  have hlo := theorem8_bellman_lower hR hβ_pos hN1
  have hlo_simp : β * Real.log 3 + 2 * R ^ 4 / ((N : ℝ) * β) =
      (Real.log 3 + 2 * R ^ 4) / Real.sqrt (N : ℝ) := by
    dsimp only [β]
    have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNr.le
    field_simp [hsqrtN_pos.ne']
    rw [hsq]; ring
  have hC_lt : C / Real.sqrt (N : ℝ) < ε := by
    have hN_gt : (C / ε) ^ 2 < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hNN0)
    have hC_div_lt : C / ε < Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq (div_nonneg hC_pos.le hε.le)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hN_gt
    rw [div_lt_iff₀ hsqrtN_pos]
    have := (div_lt_iff₀ hε).mp hC_div_lt
    linarith
  have hup_le : 2 * Real.sqrt 6 / (3 * Real.sqrt (N : ℝ)) ≤ C / Real.sqrt (N : ℝ) := by
    have h1 : 2 * Real.sqrt 6 / 3 ≤ C := le_max_left _ _
    have h2 : 2 * Real.sqrt 6 / (3 * Real.sqrt (N : ℝ)) = (2 * Real.sqrt 6 / 3) / Real.sqrt (N : ℝ) := by ring
    rw [h2]; exact div_le_div_of_nonneg_right h1 hsqrtN_pos.le
  have hlo_le : (Real.log 3 + 2 * R ^ 4) / Real.sqrt (N : ℝ) ≤ C / Real.sqrt (N : ℝ) :=
    div_le_div_of_nonneg_right (le_max_right _ _) hsqrtN_pos.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Theorem8

end GaussianBAI
