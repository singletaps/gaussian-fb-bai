module

public import GaussianBAI.K4.ReplaySpec
public import GaussianBAI.K4.DualCore

/-!
# Kernel Soundness of `K4.IntDual` and `K4.ReplaySpec` Rational/Dual Arithmetic

This module proves in the pure Lean 4 kernel (ZERO `sorry`, ZERO `native_decide`):
1. Exact real-number semantics of all arbitrary-precision `Q` operations in `ReplaySpec.lean`
   (`qNorm`, `qAdd`, `qSub`, `qMul`, `qDiv2`, `qMid`, `qLe`, `qLt`, `qEq`, `qMin`, `qAbs`,
   `commonDenom`, `scaleNum`, and `checkGridCoverBool_sound`).
2. Exact algebraic soundness of `unpackDual4Int`, `evalDual4NumInt`, and `hessianDiagNumInt`
   from `GaussianBAI.K4.IntDual` against the real dual functional `dualLB4` and
   `primal_dual_sound` in `GaussianBAI.K4.DualCore` (`unpackDual4Int_sound`,
   `evalDual4NumInt_sound`, `hessianDiagNumInt_sound`).
3. Concavity of `p ↦ dualLB4 lam F mu p` over arbitrary finite convex combinations.
-/

@[expose] public section
noncomputable section

namespace GaussianBAI

namespace K4

open Finset

/-! ### Section 1: Exact Real Semantics of `Q` and `commonDenom` -/

def Q.Valid (q : Q) : Prop := 0 < q.d

def Q.toReal (q : Q) : ℝ := (q.n : ℝ) / (q.d : ℝ)

lemma Q.d_pos_real {q : Q} (hq : q.Valid) : (0 : ℝ) < (q.d : ℝ) := by
  exact_mod_cast hq

lemma qNorm_valid {n d : Int} (hd : d ≠ 0) : (qNorm n d).Valid := by
  unfold qNorm Q.Valid
  dsimp only
  split_ifs with hlt hn1 hn2
  · norm_num
  · have hg_pos : (0 : Int) < Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) :=
      Int.natCast_pos.mpr (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (by omega)))
    have hdvd : Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) ∣ -d :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right (-n).natAbs (-d).natAbs)
    have hmul := Int.ediv_mul_cancel hdvd
    by_contra hle; push Not at hle
    have : (-d / Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs)) *
        Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
    omega
  · norm_num
  · have hg_pos : (0 : Int) < Int.ofNat (Nat.gcd n.natAbs d.natAbs) :=
      Int.natCast_pos.mpr (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (by omega)))
    have hdvd : Int.ofNat (Nat.gcd n.natAbs d.natAbs) ∣ d :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right n.natAbs d.natAbs)
    have hmul := Int.ediv_mul_cancel hdvd
    by_contra hle; push Not at hle
    have : (d / Int.ofNat (Nat.gcd n.natAbs d.natAbs)) *
        Int.ofNat (Nat.gcd n.natAbs d.natAbs) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
    omega

lemma qNorm_toReal {n d : Int} (hd : d ≠ 0) : (qNorm n d).toReal = (n : ℝ) / (d : ℝ) := by
  have hd_r : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  unfold qNorm Q.toReal
  dsimp only
  split_ifs with hlt hn1 hn2
  · simp only [beq_iff_eq] at hn1
    have hn0 : n = 0 := by omega
    subst hn0; simp
  · have hg_pos : (0 : Int) < Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) :=
      Int.natCast_pos.mpr (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (by omega)))
    have hg_ne : ((Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) : Int) : ℝ) ≠ 0 := by
      exact_mod_cast hg_pos.ne'
    have hdn : Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) ∣ -n :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left (-n).natAbs (-d).natAbs)
    have hdd : Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) ∣ -d :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right (-n).natAbs (-d).natAbs)
    have hmn : ((-n / Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) : Int) : ℝ) *
        ((Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) : Int) : ℝ) = -(n : ℝ) := by
      have := Int.ediv_mul_cancel hdn
      have hcast : ((-n / Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) *
          Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) : Int) : ℝ) = ((-n : Int) : ℝ) := by
        exact_mod_cast this
      push_cast at hcast; exact hcast
    have hmd : ((-d / Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) : Int) : ℝ) *
        ((Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) : Int) : ℝ) = -(d : ℝ) := by
      have := Int.ediv_mul_cancel hdd
      have hcast : ((-d / Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) *
          Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) : Int) : ℝ) = ((-d : Int) : ℝ) := by
        exact_mod_cast this
      push_cast at hcast; exact hcast
    have hden_ne : ((-d / Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) : Int) : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmd; exact hd_r (by linarith)
    rw [div_eq_div_iff hden_ne hd_r]
    have hmul : ((-n / Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) : Int) : ℝ) * (d : ℝ) *
        ((Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) : Int) : ℝ) =
        (n : ℝ) * ((-d / Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) : Int) : ℝ) *
        ((Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) : Int) : ℝ) := by
      calc _ = ((-n / Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) : Int) : ℝ) *
              ((Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) : Int) : ℝ) * (d : ℝ) := by ring
        _ = -(n : ℝ) * (d : ℝ) := by rw [hmn]
        _ = (n : ℝ) * (-(d : ℝ)) := by ring
        _ = (n : ℝ) * (((-d / Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) : Int) : ℝ) *
              ((Int.ofNat (Nat.gcd (-n).natAbs (-d).natAbs) : Int) : ℝ)) := by rw [hmd]
        _ = _ := by ring
    exact mul_right_cancel₀ hg_ne hmul
  · simp only [beq_iff_eq] at hn2
    subst hn2; simp
  · have hg_pos : (0 : Int) < Int.ofNat (Nat.gcd n.natAbs d.natAbs) :=
      Int.natCast_pos.mpr (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (by omega)))
    have hg_ne : ((Int.ofNat (Nat.gcd n.natAbs d.natAbs) : Int) : ℝ) ≠ 0 := by
      exact_mod_cast hg_pos.ne'
    have hdn : Int.ofNat (Nat.gcd n.natAbs d.natAbs) ∣ n :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left n.natAbs d.natAbs)
    have hdd : Int.ofNat (Nat.gcd n.natAbs d.natAbs) ∣ d :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right n.natAbs d.natAbs)
    have hmn : ((n / Int.ofNat (Nat.gcd n.natAbs d.natAbs) : Int) : ℝ) *
        ((Int.ofNat (Nat.gcd n.natAbs d.natAbs) : Int) : ℝ) = (n : ℝ) := by
      have := Int.ediv_mul_cancel hdn
      have hcast : ((n / Int.ofNat (Nat.gcd n.natAbs d.natAbs) *
          Int.ofNat (Nat.gcd n.natAbs d.natAbs) : Int) : ℝ) = (n : ℝ) := by
        exact_mod_cast this
      push_cast at hcast; exact hcast
    have hmd : ((d / Int.ofNat (Nat.gcd n.natAbs d.natAbs) : Int) : ℝ) *
        ((Int.ofNat (Nat.gcd n.natAbs d.natAbs) : Int) : ℝ) = (d : ℝ) := by
      have := Int.ediv_mul_cancel hdd
      have hcast : ((d / Int.ofNat (Nat.gcd n.natAbs d.natAbs) *
          Int.ofNat (Nat.gcd n.natAbs d.natAbs) : Int) : ℝ) = (d : ℝ) := by
        exact_mod_cast this
      push_cast at hcast; exact hcast
    have hden_ne : ((d / Int.ofNat (Nat.gcd n.natAbs d.natAbs) : Int) : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hmd; exact hd_r hmd.symm
    rw [div_eq_div_iff hden_ne hd_r]
    have hmul : ((n / Int.ofNat (Nat.gcd n.natAbs d.natAbs) : Int) : ℝ) * (d : ℝ) *
        ((Int.ofNat (Nat.gcd n.natAbs d.natAbs) : Int) : ℝ) =
        (n : ℝ) * ((d / Int.ofNat (Nat.gcd n.natAbs d.natAbs) : Int) : ℝ) *
        ((Int.ofNat (Nat.gcd n.natAbs d.natAbs) : Int) : ℝ) := by
      calc _ = ((n / Int.ofNat (Nat.gcd n.natAbs d.natAbs) : Int) : ℝ) *
              ((Int.ofNat (Nat.gcd n.natAbs d.natAbs) : Int) : ℝ) * (d : ℝ) := by ring
        _ = (n : ℝ) * (d : ℝ) := by rw [hmn]
        _ = (n : ℝ) * (((d / Int.ofNat (Nat.gcd n.natAbs d.natAbs) : Int) : ℝ) *
              ((Int.ofNat (Nat.gcd n.natAbs d.natAbs) : Int) : ℝ)) := by rw [hmd]
        _ = _ := by ring
    exact mul_right_cancel₀ hg_ne hmul

lemma qOfInt_valid (x : Int) : (qOfInt x).Valid := by show (0 : Int) < 1; omega
lemma qOfInt_toReal (x : Int) : (qOfInt x).toReal = (x : ℝ) := by simp [qOfInt, Q.toReal]

lemma qAdd_valid {a b : Q} (ha : a.Valid) (hb : b.Valid) : (qAdd a b).Valid :=
  qNorm_valid (Int.mul_ne_zero ha.ne' hb.ne')

lemma qAdd_toReal {a b : Q} (ha : a.Valid) (hb : b.Valid) :
    (qAdd a b).toReal = a.toReal + b.toReal := by
  unfold qAdd; rw [qNorm_toReal (Int.mul_ne_zero ha.ne' hb.ne')]
  unfold Q.toReal
  have ha' : (a.d : ℝ) ≠ 0 := (Q.d_pos_real ha).ne'
  have hb' : (b.d : ℝ) ≠ 0 := (Q.d_pos_real hb).ne'
  push_cast; field_simp

lemma qSub_valid {a b : Q} (ha : a.Valid) (hb : b.Valid) : (qSub a b).Valid :=
  qNorm_valid (Int.mul_ne_zero ha.ne' hb.ne')

lemma qSub_toReal {a b : Q} (ha : a.Valid) (hb : b.Valid) :
    (qSub a b).toReal = a.toReal - b.toReal := by
  unfold qSub; rw [qNorm_toReal (Int.mul_ne_zero ha.ne' hb.ne')]
  unfold Q.toReal
  have ha' : (a.d : ℝ) ≠ 0 := (Q.d_pos_real ha).ne'
  have hb' : (b.d : ℝ) ≠ 0 := (Q.d_pos_real hb).ne'
  push_cast; field_simp

lemma qMul_valid {a b : Q} (ha : a.Valid) (hb : b.Valid) : (qMul a b).Valid :=
  qNorm_valid (Int.mul_ne_zero ha.ne' hb.ne')

lemma qMul_toReal {a b : Q} (ha : a.Valid) (hb : b.Valid) :
    (qMul a b).toReal = a.toReal * b.toReal := by
  unfold qMul; rw [qNorm_toReal (Int.mul_ne_zero ha.ne' hb.ne')]
  unfold Q.toReal; push_cast; ring

lemma qDiv2_valid {a : Q} (ha : a.Valid) : (qDiv2 a).Valid :=
  qNorm_valid (by unfold Q.Valid at ha; omega)

lemma qDiv2_toReal {a : Q} (ha : a.Valid) : (qDiv2 a).toReal = a.toReal / 2 := by
  unfold qDiv2; rw [qNorm_toReal (by unfold Q.Valid at ha; omega)]
  unfold Q.toReal; push_cast; ring

lemma qMid_valid {a b : Q} (ha : a.Valid) (hb : b.Valid) : (qMid a b).Valid :=
  qDiv2_valid (qAdd_valid ha hb)

lemma qMid_toReal {a b : Q} (ha : a.Valid) (hb : b.Valid) :
    (qMid a b).toReal = (a.toReal + b.toReal) / 2 := by
  unfold qMid; rw [qDiv2_toReal (qAdd_valid ha hb), qAdd_toReal ha hb]

lemma qLe_iff {a b : Q} (ha : a.Valid) (hb : b.Valid) :
    qLe a b = true ↔ a.toReal ≤ b.toReal := by
  unfold qLe Q.toReal
  rw [decide_eq_true_eq, div_le_div_iff₀ (Q.d_pos_real ha) (Q.d_pos_real hb)]
  exact_mod_cast Iff.rfl

lemma qLt_iff {a b : Q} (ha : a.Valid) (hb : b.Valid) :
    qLt a b = true ↔ a.toReal < b.toReal := by
  unfold qLt Q.toReal
  rw [decide_eq_true_eq, div_lt_div_iff₀ (Q.d_pos_real ha) (Q.d_pos_real hb)]
  exact_mod_cast Iff.rfl

lemma qEq_iff {a b : Q} (ha : a.Valid) (hb : b.Valid) :
    qEq a b = true ↔ a.toReal = b.toReal := by
  unfold qEq Q.toReal
  rw [decide_eq_true_eq, div_eq_div_iff (Q.d_pos_real ha).ne' (Q.d_pos_real hb).ne']
  exact_mod_cast Iff.rfl

lemma qMin_valid {a b : Q} (ha : a.Valid) (hb : b.Valid) : (qMin a b).Valid := by
  unfold qMin; split_ifs <;> assumption

lemma qMin_toReal {a b : Q} (ha : a.Valid) (hb : b.Valid) :
    (qMin a b).toReal = min a.toReal b.toReal := by
  unfold qMin
  by_cases h : qLe a b = true
  · simp only [h, ↓reduceIte, min_eq_left ((qLe_iff ha hb).mp h)]
  · have hf : qLe a b = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hlt : b.toReal < a.toReal := lt_of_not_ge fun hle => h ((qLe_iff ha hb).mpr hle)
    rw [min_eq_right hlt.le]

lemma qAbs_valid {a : Q} (ha : a.Valid) : (qAbs a).Valid := ha

lemma qAbs_toReal {a : Q} (ha : a.Valid) : (qAbs a).toReal = |a.toReal| := by
  unfold qAbs Q.toReal
  rw [abs_div, abs_of_pos (Q.d_pos_real ha)]
  congr 1
  change ((a.n.natAbs : Int) : ℝ) = |(a.n : ℝ)|
  rcases le_total 0 a.n with h | h
  · have h1 : (a.n.natAbs : Int) = a.n := by omega
    rw [h1, abs_of_nonneg (by exact_mod_cast h)]
  · have h1 : (a.n.natAbs : Int) = -a.n := by omega
    rw [h1, Int.cast_neg, abs_of_nonpos (by exact_mod_cast h)]

lemma lcmPos_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < lcmPos a b := by
  unfold lcmPos
  exact Int.natCast_pos.mpr (Nat.lcm_pos (by omega) (by omega))

lemma lcmPos_dvd_left (a b : Int) : a ∣ lcmPos a b := by
  unfold lcmPos
  exact Int.natAbs_dvd_natAbs.mp (by simpa using Nat.dvd_lcm_left a.natAbs b.natAbs)

lemma lcmPos_dvd_right (a b : Int) : b ∣ lcmPos a b := by
  unfold lcmPos
  exact Int.natAbs_dvd_natAbs.mp (by simpa using Nat.dvd_lcm_right a.natAbs b.natAbs)

private lemma foldl_lcmPos_props (xs : List Q) :
    ∀ acc : Int, 0 < acc → (∀ q ∈ xs, q.Valid) →
      0 < xs.foldl (fun a q => lcmPos a q.d) acc ∧
      acc ∣ xs.foldl (fun a q => lcmPos a q.d) acc ∧
      ∀ q ∈ xs, q.d ∣ xs.foldl (fun a q => lcmPos a q.d) acc := by
  induction xs with
  | nil =>
      intro acc hacc _; exact ⟨hacc, dvd_refl acc, by simp⟩
  | cons x rest ih =>
      intro acc hacc hall
      have hx : x.Valid := hall x (by simp)
      have hrest : ∀ q ∈ rest, q.Valid := fun q hq => hall q (by simp [hq])
      have hacc' : 0 < lcmPos acc x.d := lcmPos_pos hacc hx
      obtain ⟨hpos, hdvd_acc', hdvd_rest⟩ := ih (lcmPos acc x.d) hacc' hrest
      refine ⟨hpos, dvd_trans (lcmPos_dvd_left acc x.d) hdvd_acc', fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact dvd_trans (lcmPos_dvd_right acc q.d) hdvd_acc'
      · exact hdvd_rest q hq'

lemma commonDenom_pos {xs : List Q} (h : ∀ q ∈ xs, q.Valid) : 0 < commonDenom xs :=
  (foldl_lcmPos_props xs 1 (by omega) h).1

lemma commonDenom_dvd {xs : List Q} (h : ∀ q ∈ xs, q.Valid) {q : Q} (hq : q ∈ xs) :
    q.d ∣ commonDenom xs :=
  (foldl_lcmPos_props xs 1 (by omega) h).2.2 q hq

lemma scaleNum_toReal {q : Q} (hq : q.Valid) {D : Int} (hD : 0 < D) (hdvd : q.d ∣ D) :
    ((scaleNum q D : Int) : ℝ) / (D : ℝ) = q.toReal := by
  unfold scaleNum Q.toReal
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hqr : (q.d : ℝ) ≠ 0 := (Q.d_pos_real hq).ne'
  have hmul_int : (D / q.d) * q.d = D := Int.ediv_mul_cancel hdvd
  have hmul_r : ((D / q.d : Int) : ℝ) * (q.d : ℝ) = (D : ℝ) := by exact_mod_cast hmul_int
  rw [Int.cast_mul, div_eq_div_iff hDr hqr]
  calc (q.n : ℝ) * ((D / q.d : Int) : ℝ) * (q.d : ℝ)
      = (q.n : ℝ) * (((D / q.d : Int) : ℝ) * (q.d : ℝ)) := by ring
    _ = (q.n : ℝ) * (D : ℝ) := by rw [hmul_r]

/-- Grid coverage soundness: if `checkGridCoverBool cuts lo hi = true`, then EVERY real
`x ∈ [lo.toReal, hi.toReal]` lies inside some adjacent subinterval `[cuts[i], cuts[i+1]]`. -/
lemma checkGridCoverBool_sound {cuts : List Q} {lo hi : Q}
    (hlo : lo.Valid) (hhi : hi.Valid) (hcuts : ∀ q ∈ cuts, q.Valid)
    (hchk : checkGridCoverBool cuts lo hi = true) {x : ℝ}
    (hx0 : lo.toReal ≤ x) (hx1 : x ≤ hi.toReal) :
    ∃ (i : Nat) (h1 : i + 1 < cuts.length),
      (cuts[i]'(Nat.lt_of_succ_lt h1)).toReal ≤ x ∧ x ≤ (cuts[i + 1]'h1).toReal := by
  have hstep : ∀ (a : Q) (rest : List Q) (hne : rest ≠ []),
      a.Valid → (∀ q ∈ rest, q.Valid) →
      checkGridInc (a :: rest) = true →
      a.toReal ≤ x → x ≤ (rest.getLast hne).toReal →
      ∃ (i : Nat) (h1 : i + 1 < (a :: rest).length),
        ((a :: rest)[i]'(Nat.lt_of_succ_lt h1)).toReal ≤ x ∧
        x ≤ ((a :: rest)[i + 1]'h1).toReal := by
    intro a rest
    induction rest generalizing a with
    | nil => intro hne; exact False.elim (hne rfl)
    | cons b tail ih =>
      intro _ ha hrest hinc hxa hxb
      have hb : b.Valid := hrest b (by simp)
      simp only [checkGridInc, Bool.and_eq_true] at hinc
      cases tail with
      | nil =>
        refine ⟨0, by simp, hxa, ?_⟩
        simpa using hxb
      | cons c tail' =>
        by_cases hle : x ≤ b.toReal
        · exact ⟨0, by simp, hxa, hle⟩
        · push Not at hle
          have htail_v : ∀ q ∈ c :: tail', q.Valid := fun q hq => hrest q (by simp [hq])
          have hlast_eq : (b :: c :: tail').getLast (List.cons_ne_nil b (c :: tail')) =
              (c :: tail').getLast (List.cons_ne_nil c tail') := rfl
          rw [hlast_eq] at hxb
          obtain ⟨i, hi, hlo_i, hhi_i⟩ := ih b (List.cons_ne_nil c tail') hb htail_v hinc.2 hle.le hxb
          exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, hlo_i, hhi_i⟩
  match cuts with
  | [] => simp [checkGridCoverBool] at hchk
  | [_] => simp [checkGridCoverBool] at hchk
  | a :: b :: tail =>
    simp only [checkGridCoverBool, Bool.and_eq_true] at hchk
    have ha : a.Valid := hcuts a (by simp)
    have hrest : ∀ q ∈ b :: tail, q.Valid := fun q hq => hcuts q (by simp [hq])
    have hlast_v : ((b :: tail).getLast (List.cons_ne_nil b tail)).Valid :=
      hrest _ (List.getLast_mem _)
    have ha_eq : a.toReal = lo.toReal := (qEq_iff ha hlo).mp hchk.1.1
    have hhi_eq : ((b :: tail).getLast (List.cons_ne_nil b tail)).toReal = hi.toReal :=
      (qEq_iff hlast_v hhi).mp hchk.1.2
    exact hstep a (b :: tail) (List.cons_ne_nil b tail) ha hrest hchk.2 (by linarith) (by linarith)

/-! ### Section 2: Exact Soundness of `K4.IntDual` (`unpackDual4Int`, `evalDual4NumInt`, `hessianDiagNumInt`) -/

def lamOfDual (d : Dual4Int) (dLam : Int) : Fin 4 → ℝ :=
  ![(d.l0 : ℝ) / (dLam : ℝ), (d.l1 : ℝ) / (dLam : ℝ),
    (d.l2 : ℝ) / (dLam : ℝ), (d.l3 : ℝ) / (dLam : ℝ)]

def FOfDual (u : UnpackedDual4) (dF : Int) : Fin 4 → Fin 4 → ℝ :=
  fun i j => (((u.F[i.val]!)[j.val]! : Int) : ℝ) / (dF : ℝ)

private lemma rowC_real_id {dLam dF W0 W1 W2 W3 fii f0 f1 f2 f3 : ℝ}
    (_hdLam : dLam ≠ 0) (hdF : dF ≠ 0) (h0 : W0 ≠ 0) (h1 : W1 ≠ 0) (h2 : W2 ≠ 0) (h3 : W3 ≠ 0) :
    (2 * dF * (W0 * W1 * W2 * W3) * fii -
      100 * dLam * (f0 * f0 * (W1 * W2 * W3) + f1 * f1 * (W0 * W2 * W3) +
        f2 * f2 * (W0 * W1 * W3) + f3 * f3 * (W0 * W1 * W2))) /
      (2 * dF ^ 2 * (W0 * W1 * W2 * W3)) =
    fii / dF - (1 / 2) *
      ((f0 / dF) ^ 2 / (W0 / (100 * dLam)) + (f1 / dF) ^ 2 / (W1 / (100 * dLam)) +
       (f2 / dF) ^ 2 / (W2 / (100 * dLam)) + (f3 / dF) ^ 2 / (W3 / (100 * dLam))) := by
  field_simp [hdF, h0, h1, h2, h3]

private lemma qNum_real_id {dLam W R : ℝ} (_hdLam : dLam ≠ 0) (hW : W ≠ 0) (hR : R ≠ 0) :
    (100 * (W * R) - 11 * (100 * dLam) * R) / (22 * (W * R)) =
    50 / 11 - 1 / (2 * (W / (100 * dLam))) := by
  field_simp [hW, hR]; ring

/-- Exact soundness of `unpackDual4Int` against `DualCore`'s `dualW`, `dualC`, and `dualQ`! -/
theorem unpackDual4Int_sound {d : Dual4Int} {dLam dF : Int} {u : UnpackedDual4}
    (hu : unpackDual4Int d dLam dF = some u) :
    0 < dLam ∧ 0 < dF ∧ 0 < u.pW ∧
    Simplex (lamOfDual d dLam) ∧
    (∀ i j : Fin 4, i ≠ j → FOfDual u dF i j ≤ 0) ∧
    (∀ i : Fin 4, ∑ j : Fin 4, FOfDual u dF i j = 0) ∧
    (∀ i : Fin 4, ((u.cNum[i.val]! : Int) : ℝ) / (2 * (dF : ℝ) ^ 2 * (u.pW : ℝ)) =
      dualC (lamOfDual d dLam) (FOfDual u dF) i) ∧
    (∀ j : Fin 4, ((u.qNum[j.val]! : Int) : ℝ) / (22 * (u.pW : ℝ)) =
      dualQ (lamOfDual d dLam) j) := by
  unfold unpackDual4Int at hu
  split at hu
  · cases hu
  · rename_i hcond
    have hcond' : (decide (0 < dLam) && decide (0 < dF) &&
        decide (0 ≤ d.l0) && decide (0 ≤ d.l1) && decide (0 ≤ d.l2) && decide (0 ≤ d.l3) &&
        (d.l0 + d.l1 + d.l2 + d.l3 == dLam) &&
        decide (d.f01 ≤ 0) && decide (d.f02 ≤ 0) && decide (d.f03 ≤ 0) &&
        decide (d.f10 ≤ 0) && decide (d.f12 ≤ 0) && decide (d.f13 ≤ 0) &&
        decide (d.f20 ≤ 0) && decide (d.f21 ≤ 0) && decide (d.f23 ≤ 0) &&
        decide (d.f30 ≤ 0) && decide (d.f31 ≤ 0) && decide (d.f32 ≤ 0)) = true := by
      cases hb : (decide (0 < dLam) && decide (0 < dF) &&
        decide (0 ≤ d.l0) && decide (0 ≤ d.l1) && decide (0 ≤ d.l2) && decide (0 ≤ d.l3) &&
        (d.l0 + d.l1 + d.l2 + d.l3 == dLam) &&
        decide (d.f01 ≤ 0) && decide (d.f02 ≤ 0) && decide (d.f03 ≤ 0) &&
        decide (d.f10 ≤ 0) && decide (d.f12 ≤ 0) && decide (d.f13 ≤ 0) &&
        decide (d.f20 ≤ 0) && decide (d.f21 ≤ 0) && decide (d.f23 ≤ 0) &&
        decide (d.f30 ≤ 0) && decide (d.f31 ≤ 0) && decide (d.f32 ≤ 0))
      · exact False.elim (hcond (by simp [hb]))
      · rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdLam, hdF⟩, hl0⟩, hl1⟩, hl2⟩, hl3⟩, hlsum⟩,
      hf01⟩, hf02⟩, hf03⟩, hf10⟩, hf12⟩, hf13⟩, hf20⟩, hf21⟩, hf23⟩, hf30⟩, hf31⟩, hf32⟩ := hcond'
    clear hcond
    dsimp only at hu
    split at hu
    · cases hu
    · rename_i hqcond
      clear hqcond
      cases hu
      have hw0 : 0 < 11 * dLam + 56 * d.l0 := by omega
      have hw1 : 0 < 11 * dLam + 56 * d.l1 := by omega
      have hw2 : 0 < 11 * dLam + 56 * d.l2 := by omega
      have hw3 : 0 < 11 * dLam + 56 * d.l3 := by omega
      have hpW_pos : 0 < (11 * dLam + 56 * d.l0) * (11 * dLam + 56 * d.l1) *
          (11 * dLam + 56 * d.l2) * (11 * dLam + 56 * d.l3) := by positivity
      have hdLam_r : (0 : ℝ) < (dLam : ℝ) := by exact_mod_cast hdLam
      have hdF_r : (0 : ℝ) < (dF : ℝ) := by exact_mod_cast hdF
      have hw0_r : (0 : ℝ) < (11 * (dLam : ℝ) + 56 * (d.l0 : ℝ)) := by exact_mod_cast hw0
      have hw1_r : (0 : ℝ) < (11 * (dLam : ℝ) + 56 * (d.l1 : ℝ)) := by exact_mod_cast hw1
      have hw2_r : (0 : ℝ) < (11 * (dLam : ℝ) + 56 * (d.l2 : ℝ)) := by exact_mod_cast hw2
      have hw3_r : (0 : ℝ) < (11 * (dLam : ℝ) + 56 * (d.l3 : ℝ)) := by exact_mod_cast hw3
      have hlam_s : Simplex (lamOfDual d dLam) := by
        refine ⟨fun j => ?_, ?_⟩
        · match j with
          | 0 => exact div_nonneg (by exact_mod_cast hl0) hdLam_r.le
          | 1 => exact div_nonneg (by exact_mod_cast hl1) hdLam_r.le
          | 2 => exact div_nonneg (by exact_mod_cast hl2) hdLam_r.le
          | 3 => exact div_nonneg (by exact_mod_cast hl3) hdLam_r.le
        · simp only [lamOfDual, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          have hsum_r : (d.l0 : ℝ) + (d.l1 : ℝ) + (d.l2 : ℝ) + (d.l3 : ℝ) = (dLam : ℝ) := by
            exact_mod_cast hlsum
          field_simp [hdLam_r.ne']; exact hsum_r
      have hdualW_eq : ∀ j : Fin 4,
          dualW (lamOfDual d dLam) j =
            (match j with
              | 0 => (11 * (dLam : ℝ) + 56 * (d.l0 : ℝ))
              | 1 => (11 * (dLam : ℝ) + 56 * (d.l1 : ℝ))
              | 2 => (11 * (dLam : ℝ) + 56 * (d.l2 : ℝ))
              | 3 => (11 * (dLam : ℝ) + 56 * (d.l3 : ℝ))) / (100 * (dLam : ℝ)) := by
        intro j
        match j with
        | 0 | 1 | 2 | 3 =>
          simp only [dualW, lamOfDual, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          field_simp [hdLam_r.ne']; ring
      refine ⟨hdLam, hdF, hpW_pos, hlam_s, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        match i, j with
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact False.elim (hij rfl)
        | 0, 1 => exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf01) hdF_r.le
        | 0, 2 => exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf02) hdF_r.le
        | 0, 3 => exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf03) hdF_r.le
        | 1, 0 => exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf10) hdF_r.le
        | 1, 2 => exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf12) hdF_r.le
        | 1, 3 => exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf13) hdF_r.le
        | 2, 0 => exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf20) hdF_r.le
        | 2, 1 => exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf21) hdF_r.le
        | 2, 3 => exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf23) hdF_r.le
        | 3, 0 => exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf30) hdF_r.le
        | 3, 1 => exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf31) hdF_r.le
        | 3, 2 => exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf32) hdF_r.le
      · intro i
        match i with
        | 0 =>
          simp only [FOfDual, Fin.sum_univ_four]
          change ((-(d.f01 + d.f02 + d.f03) : Int) : ℝ) / (dF : ℝ) + (d.f01 : ℝ) / (dF : ℝ) +
            (d.f02 : ℝ) / (dF : ℝ) + (d.f03 : ℝ) / (dF : ℝ) = 0
          push_cast; ring
        | 1 =>
          simp only [FOfDual, Fin.sum_univ_four]
          change (d.f10 : ℝ) / (dF : ℝ) + ((-(d.f10 + d.f12 + d.f13) : Int) : ℝ) / (dF : ℝ) +
            (d.f12 : ℝ) / (dF : ℝ) + (d.f13 : ℝ) / (dF : ℝ) = 0
          push_cast; ring
        | 2 =>
          simp only [FOfDual, Fin.sum_univ_four]
          change (d.f20 : ℝ) / (dF : ℝ) + (d.f21 : ℝ) / (dF : ℝ) +
            ((-(d.f20 + d.f21 + d.f23) : Int) : ℝ) / (dF : ℝ) + (d.f23 : ℝ) / (dF : ℝ) = 0
          push_cast; ring
        | 3 =>
          simp only [FOfDual, Fin.sum_univ_four]
          change (d.f30 : ℝ) / (dF : ℝ) + (d.f31 : ℝ) / (dF : ℝ) + (d.f32 : ℝ) / (dF : ℝ) +
            ((-(d.f30 + d.f31 + d.f32) : Int) : ℝ) / (dF : ℝ) = 0
          push_cast; ring
      · have get0 : ∀ {α : Type} [Inhabited α] (a b c e : α), #[a, b, c, e][0]! = a := fun _ _ _ _ => rfl
        have get1 : ∀ {α : Type} [Inhabited α] (a b c e : α), #[a, b, c, e][1]! = b := fun _ _ _ _ => rfl
        have get2 : ∀ {α : Type} [Inhabited α] (a b c e : α), #[a, b, c, e][2]! = c := fun _ _ _ _ => rfl
        have get3 : ∀ {α : Type} [Inhabited α] (a b c e : α), #[a, b, c, e][3]! = e := fun _ _ _ _ => rfl
        have h3v : (3 : Fin 4).val = 3 := rfl
        intro i
        match i with
        | 0 =>
          simp only [dualC, FOfDual, Fin.sum_univ_four, hdualW_eq, Fin.val_zero, Fin.val_one, Fin.val_two, h3v,
            get0, get1, get2, get3]
          have h := rowC_real_id hdLam_r.ne' hdF_r.ne' hw0_r.ne' hw1_r.ne' hw2_r.ne' hw3_r.ne'
            (fii := ((-(d.f01 + d.f02 + d.f03) : Int) : ℝ))
            (f0 := ((-(d.f01 + d.f02 + d.f03) : Int) : ℝ))
            (f1 := (d.f01 : ℝ)) (f2 := (d.f02 : ℝ)) (f3 := (d.f03 : ℝ))
          convert h using 1; push_cast; rfl
        | 1 =>
          simp only [dualC, FOfDual, Fin.sum_univ_four, hdualW_eq, Fin.val_zero, Fin.val_one, Fin.val_two, h3v,
            get0, get1, get2, get3]
          have h := rowC_real_id hdLam_r.ne' hdF_r.ne' hw0_r.ne' hw1_r.ne' hw2_r.ne' hw3_r.ne'
            (fii := ((-(d.f10 + d.f12 + d.f13) : Int) : ℝ))
            (f0 := (d.f10 : ℝ))
            (f1 := ((-(d.f10 + d.f12 + d.f13) : Int) : ℝ))
            (f2 := (d.f12 : ℝ)) (f3 := (d.f13 : ℝ))
          convert h using 1; push_cast; rfl
        | 2 =>
          simp only [dualC, FOfDual, Fin.sum_univ_four, hdualW_eq, Fin.val_zero, Fin.val_one, Fin.val_two, h3v,
            get0, get1, get2, get3]
          have h := rowC_real_id hdLam_r.ne' hdF_r.ne' hw0_r.ne' hw1_r.ne' hw2_r.ne' hw3_r.ne'
            (fii := ((-(d.f20 + d.f21 + d.f23) : Int) : ℝ))
            (f0 := (d.f20 : ℝ)) (f1 := (d.f21 : ℝ))
            (f2 := ((-(d.f20 + d.f21 + d.f23) : Int) : ℝ))
            (f3 := (d.f23 : ℝ))
          convert h using 1; push_cast; rfl
        | 3 =>
          simp only [dualC, FOfDual, Fin.sum_univ_four, hdualW_eq, Fin.val_zero, Fin.val_one, Fin.val_two, h3v,
            get0, get1, get2, get3]
          have h := rowC_real_id hdLam_r.ne' hdF_r.ne' hw0_r.ne' hw1_r.ne' hw2_r.ne' hw3_r.ne'
            (fii := ((-(d.f30 + d.f31 + d.f32) : Int) : ℝ))
            (f0 := (d.f30 : ℝ)) (f1 := (d.f31 : ℝ)) (f2 := (d.f32 : ℝ))
            (f3 := ((-(d.f30 + d.f31 + d.f32) : Int) : ℝ))
          convert h using 1; push_cast; rfl
      · have get0 : ∀ {α : Type} [Inhabited α] (a b c e : α), #[a, b, c, e][0]! = a := fun _ _ _ _ => rfl
        have get1 : ∀ {α : Type} [Inhabited α] (a b c e : α), #[a, b, c, e][1]! = b := fun _ _ _ _ => rfl
        have get2 : ∀ {α : Type} [Inhabited α] (a b c e : α), #[a, b, c, e][2]! = c := fun _ _ _ _ => rfl
        have get3 : ∀ {α : Type} [Inhabited α] (a b c e : α), #[a, b, c, e][3]! = e := fun _ _ _ _ => rfl
        have h3v : (3 : Fin 4).val = 3 := rfl
        intro j
        match j with
        | 0 =>
          simp only [dualQ, hdualW_eq, Fin.val_zero, get0]
          have h := qNum_real_id hdLam_r.ne' hw0_r.ne' (show (11 * (dLam : ℝ) + 56 * (d.l1 : ℝ)) *
            (11 * (dLam : ℝ) + 56 * (d.l2 : ℝ)) * (11 * (dLam : ℝ) + 56 * (d.l3 : ℝ)) ≠ 0 by positivity)
          convert h using 1; push_cast; ring
        | 1 =>
          simp only [dualQ, hdualW_eq, Fin.val_one, get1]
          have h := qNum_real_id hdLam_r.ne' hw1_r.ne' (show (11 * (dLam : ℝ) + 56 * (d.l0 : ℝ)) *
            (11 * (dLam : ℝ) + 56 * (d.l2 : ℝ)) * (11 * (dLam : ℝ) + 56 * (d.l3 : ℝ)) ≠ 0 by positivity)
          convert h using 1; push_cast; ring
        | 2 =>
          simp only [dualQ, hdualW_eq, Fin.val_two, get2]
          have h := qNum_real_id hdLam_r.ne' hw2_r.ne' (show (11 * (dLam : ℝ) + 56 * (d.l0 : ℝ)) *
            (11 * (dLam : ℝ) + 56 * (d.l1 : ℝ)) * (11 * (dLam : ℝ) + 56 * (d.l3 : ℝ)) ≠ 0 by positivity)
          convert h using 1; push_cast; ring
        | 3 =>
          simp only [dualQ, hdualW_eq, h3v, get3]
          have h := qNum_real_id hdLam_r.ne' hw3_r.ne' (show (11 * (dLam : ℝ) + 56 * (d.l0 : ℝ)) *
            (11 * (dLam : ℝ) + 56 * (d.l1 : ℝ)) * (11 * (dLam : ℝ) + 56 * (d.l2 : ℝ)) ≠ 0 by positivity)
          convert h using 1; push_cast; ring

/-- **Exact Integer-to-Real Dual Evaluation Bridge (`evalDual4NumInt_sound`):**
`evalDual4NumInt` computes the EXACT numerator of `dualLB4` over denominator
`22 * u.pW * qP^2 * dF^2 * qU` with zero approximation error! -/
theorem evalDual4NumInt_sound {d : Dual4Int} {dLam dF : Int} {u : UnpackedDual4}
    (hu : unpackDual4Int d dLam dF = some u)
    {qP qU : Int} (hqP : 0 < qP) (hqU : 0 < qU)
    (p0 p1 p2 p3 u0 u1 u2 u3 : Int) :
    (evalDual4NumInt u dF qP qU p0 p1 p2 p3 u0 u1 u2 u3 : ℝ) /
      (22 * (u.pW : ℝ) * (qP : ℝ) ^ 2 * (dF : ℝ) ^ 2 * (qU : ℝ)) =
    dualLB4 (lamOfDual d dLam) (FOfDual u dF)
      ![(u0 : ℝ) / (qU : ℝ), (u1 : ℝ) / (qU : ℝ), (u2 : ℝ) / (qU : ℝ), (u3 : ℝ) / (qU : ℝ)]
      ![(p0 : ℝ) / (qP : ℝ), (p1 : ℝ) / (qP : ℝ), (p2 : ℝ) / (qP : ℝ), (p3 : ℝ) / (qP : ℝ)] := by
  obtain ⟨_, hdF, hpW, _, _, _, hcEq, hqEq⟩ := unpackDual4Int_sound hu
  have hdF_r : (0 : ℝ) < (dF : ℝ) := by exact_mod_cast hdF
  have hpW_r : (0 : ℝ) < (u.pW : ℝ) := by exact_mod_cast hpW
  have hqP_r : (0 : ℝ) < (qP : ℝ) := by exact_mod_cast hqP
  have hqU_r : (0 : ℝ) < (qU : ℝ) := by exact_mod_cast hqU
  have hc0 := hcEq 0; have hc1 := hcEq 1; have hc2 := hcEq 2; have hc3 := hcEq 3
  have hq0 := hqEq 0; have hq1 := hqEq 1; have hq2 := hqEq 2; have hq3 := hqEq 3
  unfold evalDual4NumInt dualLB4
  simp only [Fin.sum_univ_four, FOfDual, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [← hc0, ← hc1, ← hc2, ← hc3, ← hq0, ← hq1, ← hq2, ← hq3]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3v : (3 : Fin 4).val = 3 := rfl
  rw [h3v]
  push_cast
  field_simp [hdF_r.ne', hpW_r.ne', hqP_r.ne', hqU_r.ne']
  ring

/-- **Exact Integer-to-Real Directional Hessian Bridge (`hessianDiagNumInt_sound`):**
Along any affine slice `t ↦ (mu + t • dm, p + t • (e / qE))`, `dualLB4` is a quadratic in `t`
whose exact second derivative is `H_rr = hessianDiagNumInt / (11 * u.pW * qE^2 * dF^2)`. -/
theorem hessianDiagNumInt_sound {d : Dual4Int} {dLam dF : Int} {u : UnpackedDual4}
    (hu : unpackDual4Int d dLam dF = some u)
    {qE : Int} (hqE : 0 < qE)
    (e0 e1 e2 e3 dm0 dm1 dm2 dm3 : Int)
    (mu p : Fin 4 → ℝ) :
    ∃ B C : ℝ, ∀ t : ℝ,
      dualLB4 (lamOfDual d dLam) (FOfDual u dF)
        (fun j => mu j + t * (![(dm0 : ℝ), (dm1 : ℝ), (dm2 : ℝ), (dm3 : ℝ)] j))
        (fun i => p i + t * (![(e0 : ℝ) / (qE : ℝ), (e1 : ℝ) / (qE : ℝ),
                               (e2 : ℝ) / (qE : ℝ), (e3 : ℝ) / (qE : ℝ)] i)) =
      ((hessianDiagNumInt u dF qE e0 e1 e2 e3 dm0 dm1 dm2 dm3 : ℝ) /
        (11 * (u.pW : ℝ) * (qE : ℝ) ^ 2 * (dF : ℝ) ^ 2) / 2) * t ^ 2 + B * t + C := by
  obtain ⟨_, hdF, hpW, _, _, _, _, hqEq⟩ := unpackDual4Int_sound hu
  have hdF_r : (0 : ℝ) < (dF : ℝ) := by exact_mod_cast hdF
  have hpW_r : (0 : ℝ) < (u.pW : ℝ) := by exact_mod_cast hpW
  have hqE_r : (0 : ℝ) < (qE : ℝ) := by exact_mod_cast hqE
  let lam := lamOfDual d dLam
  let F := FOfDual u dF
  let dm : Fin 4 → ℝ := ![(dm0 : ℝ), (dm1 : ℝ), (dm2 : ℝ), (dm3 : ℝ)]
  let e : Fin 4 → ℝ := ![(e0 : ℝ) / (qE : ℝ), (e1 : ℝ) / (qE : ℝ),
                         (e2 : ℝ) / (qE : ℝ), (e3 : ℝ) / (qE : ℝ)]
  let fp : Fin 4 → ℝ := fun j => ∑ i : Fin 4, p i * F i j
  let fe : Fin 4 → ℝ := fun j => ∑ i : Fin 4, e i * F i j
  refine ⟨(∑ i : Fin 4, e i * dualC lam F i) -
            (∑ j : Fin 4, (fp j * dm j + fe j * mu j)) -
            (∑ j : Fin 4, 2 * dualQ lam j * fp j * fe j),
          dualLB4 lam F mu p, fun t => ?_⟩
  have hcoeff :
      (-(∑ j : Fin 4, fe j * dm j) - ∑ j : Fin 4, dualQ lam j * fe j ^ 2) =
      (hessianDiagNumInt u dF qE e0 e1 e2 e3 dm0 dm1 dm2 dm3 : ℝ) /
        (11 * (u.pW : ℝ) * (qE : ℝ) ^ 2 * (dF : ℝ) ^ 2) / 2 := by
    have hq0 := hqEq 0; have hq1 := hqEq 1; have hq2 := hqEq 2; have hq3 := hqEq 3
    unfold hessianDiagNumInt
    dsimp only [fe, e, dm, lam, F]
    simp only [Fin.sum_univ_four, FOfDual, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [← hq0, ← hq1, ← hq2, ← hq3]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    have h3v : (3 : Fin 4).val = 3 := rfl
    rw [h3v]
    push_cast
    field_simp [hdF_r.ne', hpW_r.ne', hqE_r.ne']
    ring
  rw [← hcoeff]
  change dualLB4 lam F (fun j => mu j + t * dm j) (fun i => p i + t * e i) = _
  unfold dualLB4
  dsimp only [fp, fe]
  simp only [Fin.sum_univ_four]
  ring

/-! ### Section 3: Concavity of `p ↦ dualLB4 lam F mu p` -/

/-- For any `lam ≥ 0` (so `dualQ lam j ≥ 0`), `p ↦ dualLB4 lam F mu p` is concave:
if `p` is a convex combination of `V : Fin N → Fin 4 → ℝ` and every vertex satisfies
`B ≤ dualLB4 lam F mu (V k)`, then `B ≤ dualLB4 lam F mu p`! -/
theorem dualLB4_ge_of_inConv {N : ℕ} {lam mu : Fin 4 → ℝ} {F : Fin 4 → Fin 4 → ℝ}
    {V : Fin N → Fin 4 → ℝ} {p : Fin 4 → ℝ} {B : ℝ}
    (hlam : ∀ j, 0 ≤ lam j)
    (hp : InConv V p)
    (hV : ∀ k : Fin N, B ≤ dualLB4 lam F mu (V k)) :
    B ≤ dualLB4 lam F mu p := by
  obtain ⟨w, hw0, hwsum, hp_eq⟩ := hp
  have hB_le : B ≤ ∑ k : Fin N, w k * dualLB4 lam F mu (V k) := by
    calc B = (∑ k : Fin N, w k) * B := by rw [hwsum, one_mul]
      _ = ∑ k : Fin N, w k * B := sum_mul univ w B
      _ ≤ ∑ k : Fin N, w k * dualLB4 lam F mu (V k) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hV k) (hw0 k)
  refine le_trans hB_le ?_
  -- Prove ∑ k, w k * dualLB4 lam F mu (V k) ≤ dualLB4 lam F mu p via Jensen on x ↦ x^2
  have hlin1 : ∑ k : Fin N, w k * (∑ i : Fin 4, V k i * dualC lam F i) =
      ∑ i : Fin 4, p i * dualC lam F i := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [hp_eq i, sum_mul]
    refine sum_congr rfl fun k _ => by ring
  have hfb (j : Fin 4) : ∑ i : Fin 4, p i * F i j =
      ∑ k : Fin N, w k * (∑ i : Fin 4, V k i * F i j) := by
    simp_rw [hp_eq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
  have hlin2 : ∑ k : Fin N, w k * (∑ j : Fin 4, (∑ i : Fin 4, V k i * F i j) * mu j) =
      ∑ j : Fin 4, (∑ i : Fin 4, p i * F i j) * mu j := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [hfb j, sum_mul]
    refine sum_congr rfl fun k _ => by ring
  have hjensen (j : Fin 4) :
      (∑ i : Fin 4, p i * F i j) ^ 2 ≤
      ∑ k : Fin N, w k * (∑ i : Fin 4, V k i * F i j) ^ 2 := by
    let y : Fin N → ℝ := fun k => ∑ i : Fin 4, V k i * F i j
    let m : ℝ := ∑ k : Fin N, w k * y k
    have hnonneg : 0 ≤ ∑ k : Fin N, w k * (y k - m) ^ 2 :=
      sum_nonneg fun k _ => mul_nonneg (hw0 k) (sq_nonneg _)
    have hexp : ∑ k : Fin N, w k * (y k - m) ^ 2 =
        (∑ k : Fin N, w k * y k ^ 2) - m ^ 2 := by
      have ht : ∀ k : Fin N, w k * (y k - m) ^ 2 =
          w k * y k ^ 2 - 2 * m * (w k * y k) + w k * m ^ 2 := fun k => by ring
      simp_rw [ht, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hwsum]
      dsimp only [m]; ring
    rw [hfb j]
    change m ^ 2 ≤ ∑ k : Fin N, w k * y k ^ 2
    linarith
  have hquad : ∑ j : Fin 4, dualQ lam j * (∑ i : Fin 4, p i * F i j) ^ 2 ≤
      ∑ k : Fin N, w k * (∑ j : Fin 4, dualQ lam j * (∑ i : Fin 4, V k i * F i j) ^ 2) := by
    have hrew : ∑ k : Fin N, w k * (∑ j : Fin 4, dualQ lam j * (∑ i : Fin 4, V k i * F i j) ^ 2) =
        ∑ j : Fin 4, dualQ lam j * (∑ k : Fin N, w k * (∑ i : Fin 4, V k i * F i j) ^ 2) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
    rw [hrew]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hjensen j) (dualQ_nonneg hlam j)
  unfold dualLB4
  simp_rw [mul_sub, sum_sub_distrib]
  linarith

end K4

end GaussianBAI
end
