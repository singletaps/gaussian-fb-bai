module

public import GaussianBAI.Defs

/-!
# Theorem 1: Elementary Rational Disproof `E*(3) ≤ 7/64 < 1/9`

For `K = 3` with unit gap (`Δ = σ = 1`) and no reference value, we construct
three explicit unit-gap instances `θ₁, θ₂, θ₃`, a Phase-1 Gaussian reference
`μ₁ = (-1/4, 0, 0)`, an adapted stopping time `τ = inf {s ≤ n : N₁(s) + (n - s) ≤ n / 6}`,
and a Phase-2 reference `μ₂ = (1/5) θ₁ + (4/5) θ₂`.

We prove pathwise for EVERY action sequence `A : ℕ → Fin 3` and every budget `n ≥ 1`
that at least two distinct instances `u₁ ≠ u₂` incur total predictable KL cost at most
`(7 / 64) * n + 3 / 32`, and that `7 / 64 < 1 / 9`.
-/

@[expose] public section
noncomputable section

namespace GaussianBAI

open Finset

/-- One-step Gaussian KL divergence `(θ a - μ a)^2 / 2` under unit variance. -/
def klStep {K : ℕ} (θ μ : Fin K → ℝ) (a : Fin K) : ℝ :=
  (θ a - μ a) ^ 2 / 2

/-- Number of pulls of arm `0` in the first `s` rounds of action sequence `A`. -/
def arm0Count (A : ℕ → Fin 3) (s : ℕ) : ℕ :=
  ((Finset.range s).filter (fun t => A t = 0)).card

/-- Total two-phase predictable KL cost for instance `θ` with switching time `τ`. -/
def twoPhaseKL (θ μ₁ μ₂ : Fin 3 → ℝ) (n τ : ℕ) (A : ℕ → Fin 3) : ℝ :=
  ∑ t ∈ Finset.range n, klStep θ (if t < τ then μ₁ else μ₂) (A t)

lemma arm0Count_zero (A : ℕ → Fin 3) : arm0Count A 0 = 0 := by
  simp [arm0Count]

lemma arm0Count_succ (A : ℕ → Fin 3) (s : ℕ) :
    arm0Count A (s + 1) = arm0Count A s + if A s = 0 then 1 else 0 := by
  unfold arm0Count
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp [Finset.mem_filter, Finset.mem_range]
  · simp

lemma arm0Count_le (A : ℕ → Fin 3) (s : ℕ) : arm0Count A s ≤ s := by
  unfold arm0Count
  calc
    ((Finset.range s).filter (fun t => A t = 0)).card ≤ (Finset.range s).card :=
      Finset.card_filter_le _ _
    _ = s := Finset.card_range s

/-- Exact decomposition of a Phase-1 sum when `klStep θ μ₁` depends only on whether `a = 0`. -/
lemma sum_klStep_phase1 {θ μ₁ : Fin 3 → ℝ} {c0 c1 : ℝ}
    (h0 : klStep θ μ₁ 0 = c0) (h1 : klStep θ μ₁ 1 = c1) (h2 : klStep θ μ₁ 2 = c1)
    (A : ℕ → Fin 3) (s : ℕ) :
    (∑ t ∈ Finset.range s, klStep θ μ₁ (A t)) =
      c0 * (arm0Count A s : ℝ) + c1 * ((s : ℝ) - (arm0Count A s : ℝ)) := by
  induction s with
  | zero => simp [arm0Count_zero]
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, arm0Count_succ]
    have hA : klStep θ μ₁ (A s) = if A s = 0 then c0 else c1 := by
      generalize A s = a
      fin_cases a <;> simp [h0, h1, h2]
    rw [hA]
    split_ifs <;> push_cast <;> ring

/-- Upper bound on a two-phase sum when Phase-2 KL is bounded uniformly by `c2`. -/
lemma twoPhaseKL_le {θ μ₁ μ₂ : Fin 3 → ℝ} {c0 c1 c2 : ℝ}
    (h0 : klStep θ μ₁ 0 = c0) (h1 : klStep θ μ₁ 1 = c1) (h2 : klStep θ μ₁ 2 = c1)
    (hp2 : ∀ a : Fin 3, klStep θ μ₂ a ≤ c2)
    (A : ℕ → Fin 3) {n τ : ℕ} (hτ : τ ≤ n) :
    twoPhaseKL θ μ₁ μ₂ n τ A ≤
      c0 * (arm0Count A τ : ℝ) + c1 * ((τ : ℝ) - (arm0Count A τ : ℝ)) +
        c2 * ((n : ℝ) - (τ : ℝ)) := by
  unfold twoPhaseKL
  have hsplit :
      (∑ t ∈ Finset.range n, klStep θ (if t < τ then μ₁ else μ₂) (A t)) =
        (∑ t ∈ Finset.range τ, klStep θ μ₁ (A t)) +
          ∑ t ∈ Finset.Ico τ n, klStep θ μ₂ (A t) := by
    have hU : Finset.range n = Finset.range τ ∪ Finset.Ico τ n := by
      ext t
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hD : Disjoint (Finset.range τ) (Finset.Ico τ n) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2
      omega
    rw [hU, Finset.sum_union hD]
    congr 1
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      simp [ht]
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_Ico] at ht
      have hnot : ¬ t < τ := by omega
      simp [hnot]
  rw [hsplit, sum_klStep_phase1 h0 h1 h2 A τ]
  have htail : (∑ t ∈ Finset.Ico τ n, klStep θ μ₂ (A t)) ≤ c2 * ((n : ℝ) - (τ : ℝ)) := by
    calc
      (∑ t ∈ Finset.Ico τ n, klStep θ μ₂ (A t)) ≤ ∑ _t ∈ Finset.Ico τ n, c2 :=
        Finset.sum_le_sum fun t _ => hp2 (A t)
      _ = ((Finset.Ico τ n).card : ℝ) * c2 := by simp
      _ = c2 * ((n : ℝ) - (τ : ℝ)) := by
        rw [Nat.card_Ico, Nat.cast_sub hτ]
        ring
  linarith

/-- Generic stopping-time trichotomy for `M(s) = arm0Count A s + (n - s)` crossing `α * n`. -/
lemma stopping_time_dichotomy (A : ℕ → Fin 3) {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α < 1) :
    (α * (n : ℝ) < (arm0Count A n : ℝ)) ∨
      ∃ τ : ℕ, τ ≤ n ∧
        α * (n : ℝ) - 1 < (arm0Count A τ : ℝ) + ((n : ℝ) - (τ : ℝ)) ∧
        (arm0Count A τ : ℝ) + ((n : ℝ) - (τ : ℝ)) ≤ α * (n : ℝ) := by
  classical
  by_cases hex : ∃ s : ℕ, s ≤ n ∧ (arm0Count A s : ℝ) + ((n : ℝ) - (s : ℝ)) ≤ α * (n : ℝ)
  · right
    let τ := Nat.find hex
    have hspec : τ ≤ n ∧ (arm0Count A τ : ℝ) + ((n : ℝ) - (τ : ℝ)) ≤ α * (n : ℝ) :=
      Nat.find_spec hex
    have hτ_pos : 0 < τ := by
      by_contra h0
      have hτ0 : τ = 0 := by omega
      rw [hτ0] at hspec
      simp only [arm0Count_zero, Nat.cast_zero, zero_add, sub_zero] at hspec
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hprev := Nat.find_min hex (Nat.sub_lt hτ_pos Nat.one_pos)
    have hprev_le : τ - 1 ≤ n := by omega
    have hgt : α * (n : ℝ) < (arm0Count A (τ - 1) : ℝ) + ((n : ℝ) - ((τ - 1 : ℕ) : ℝ)) := by
      by_contra hle
      exact hprev ⟨hprev_le, not_lt.mp hle⟩
    have hstep : arm0Count A τ = arm0Count A (τ - 1) + if A (τ - 1) = 0 then 1 else 0 := by
      have hsucc : (τ - 1) + 1 = τ := by omega
      conv_lhs => rw [← hsucc]
      exact arm0Count_succ A (τ - 1)
    have hcast : ((τ - 1 : ℕ) : ℝ) = (τ : ℝ) - 1 := by
      rw [Nat.cast_sub hτ_pos, Nat.cast_one]
    have hdiff : (arm0Count A (τ - 1) : ℝ) ≤ (arm0Count A τ : ℝ) := by
      rw [hstep]
      split_ifs <;> push_cast <;> linarith
    refine ⟨τ, hspec.1, ?_, hspec.2⟩
    rw [hcast] at hgt
    linarith
  · left
    push Not at hex
    have h := hex n le_rfl
    simpa using h

namespace Theorem1

/-- The three explicit unit-gap instances of Theorem 1. -/
def M : Fin 3 → Fin 3 → ℝ :=
  ![![3/4, -1/4, -1/4],
    ![-1/2, 1/2, -1/2],
    ![-1/2, -1/2, 1/2]]

/-- Phase-1 Gaussian reference mean vector. -/
def mu1 : Fin 3 → ℝ := ![-1/4, 0, 0]

/-- Phase-2 Gaussian reference mean vector `(1/5) θ₁ + (4/5) θ₂`. -/
def mu2 : Fin 3 → ℝ := fun a => (1 / 5 : ℝ) * M 0 a + (4 / 5 : ℝ) * M 1 a

theorem unitGap : UnitGap M := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [M] <;> norm_num

lemma phase1_kl :
    klStep (M 0) mu1 0 = 1/2 ∧ klStep (M 0) mu1 1 = 1/32 ∧ klStep (M 0) mu1 2 = 1/32 ∧
    klStep (M 1) mu1 0 = 1/32 ∧ klStep (M 1) mu1 1 = 1/8 ∧ klStep (M 1) mu1 2 = 1/8 ∧
    klStep (M 2) mu1 0 = 1/32 ∧ klStep (M 2) mu1 1 = 1/8 ∧ klStep (M 2) mu1 2 = 1/8 := by
  norm_num [klStep, M, mu1]

lemma phase2_kl_le_0 : ∀ a : Fin 3, klStep (M 0) mu2 a ≤ 1 / 2 := by
  intro a; fin_cases a <;> norm_num [klStep, M, mu2]

lemma phase2_kl_le_1 : ∀ a : Fin 3, klStep (M 1) mu2 a ≤ 1 / 32 := by
  intro a; fin_cases a <;> norm_num [klStep, M, mu2]

/-- Uniform amplitude bound `|M i a - μ a| ≤ 5/4` for martingale concentration. -/
lemma amplitude_bound (i a : Fin 3) :
    |M i a - mu1 a| ≤ 5 / 4 ∧ |M i a - mu2 a| ≤ 5 / 4 := by
  fin_cases i <;> fin_cases a <;> norm_num [M, mu1, mu2]

/-- Core Theorem 1 pathwise converse bound:
for every horizon `n ≥ 1` and every action trajectory `A`, there is a switching time `τ ≤ n`
(either `τ = n` when untriggered, or the exact first hitting time `τ` of `N₁(s) + (n - s) ≤ n/6`)
and two distinct instances `u₁ ≠ u₂` whose total predictable KL cost is at most `(7/64) n + 3/32`. -/
theorem pathwise_converse (A : ℕ → Fin 3) {n : ℕ} (hn : 1 ≤ n) :
    ∃ τ : ℕ, τ ≤ n ∧
      ∃ u₁ u₂ : Fin 3, u₁ ≠ u₂ ∧
        twoPhaseKL (M u₁) mu1 mu2 n τ A ≤ (7 / 64 : ℝ) * (n : ℝ) + 3 / 32 ∧
        twoPhaseKL (M u₂) mu1 mu2 n τ A ≤ (7 / 64 : ℝ) * (n : ℝ) + 3 / 32 := by
  have hp1 := phase1_kl
  rcases stopping_time_dichotomy A hn (α := 1 / 6) (by norm_num) with hno | ⟨τ, hτ, hlo, hhi⟩
  · refine ⟨n, le_rfl, 1, 2, by decide, ?_, ?_⟩
    · have h1 : twoPhaseKL (M 1) mu1 mu2 n n A =
          (1/32 : ℝ) * (arm0Count A n : ℝ) + (1/8 : ℝ) * ((n : ℝ) - (arm0Count A n : ℝ)) := by
        unfold twoPhaseKL
        have hcongr : (∑ t ∈ Finset.range n, klStep (M 1) (if t < n then mu1 else mu2) (A t)) =
            ∑ t ∈ Finset.range n, klStep (M 1) mu1 (A t) :=
          Finset.sum_congr rfl fun t ht => by rw [Finset.mem_range] at ht; simp [ht]
        rw [hcongr]
        exact sum_klStep_phase1 hp1.2.2.2.1 hp1.2.2.2.2.1 hp1.2.2.2.2.2.1 A n
      linarith
    · have h2 : twoPhaseKL (M 2) mu1 mu2 n n A =
          (1/32 : ℝ) * (arm0Count A n : ℝ) + (1/8 : ℝ) * ((n : ℝ) - (arm0Count A n : ℝ)) := by
        unfold twoPhaseKL
        have hcongr : (∑ t ∈ Finset.range n, klStep (M 2) (if t < n then mu1 else mu2) (A t)) =
            ∑ t ∈ Finset.range n, klStep (M 2) mu1 (A t) :=
          Finset.sum_congr rfl fun t ht => by rw [Finset.mem_range] at ht; simp [ht]
        rw [hcongr]
        exact sum_klStep_phase1 hp1.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.2.2 A n
      linarith
  · refine ⟨τ, hτ, 0, 1, by decide, ?_, ?_⟩
    · have h0 := twoPhaseKL_le hp1.1 hp1.2.1 hp1.2.2.1 phase2_kl_le_0 A hτ
      linarith
    · have h1 := twoPhaseKL_le hp1.2.2.2.1 hp1.2.2.2.2.1 hp1.2.2.2.2.2.1 phase2_kl_le_1 A hτ
      linarith

/-- Strict disproof of the `B_3 = 1/9` conjecture. -/
theorem rate_lt_benchmark3 : (7 / 64 : ℝ) < benchmark 3 := by
  rw [benchmark_eq]
  norm_num

end Theorem1

end GaussianBAI
