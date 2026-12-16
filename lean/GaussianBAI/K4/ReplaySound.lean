module

public import GaussianBAI.K4.IntDualSound
public import GaussianBAI.K4.Balls

/-!
# Kernel Soundness & Traversal Coverage for K = 4 Parts 6–7 (`ReplaySpec` ↔ `DualCore` + `Balls`)

This module proves in the pure Lean 4 kernel (ZERO `sorry`, ZERO `native_decide`) the COMPLETE
soundness and geometric coverage of every leaf verifier, saturation branch, ball-pruning rule,
empty-cell rule, and recursive tree-splitting operator in `GaussianBAI.K4.ReplaySpec` (which is
executed verbatim by the compiled Lean 4 native replayer `k4_replay`):

- **Part 6 (`checkSliceTree_sound`):**
  Every slice dual leaf (`verifySliceDual_sound` via `evalDual4NumInt_sound` + `hessianDiagNumInt_sound`
  + `box3_quad_lower` + `dualLB4_ge_of_inConv` + `primal_dual_sound`), center-ball leaf
  (`checkSliceCenter_sound` via `part4_giant_origin_center_ball`), corner-ball leaf
  (`checkSliceCorner_sound` via `part5_all_12_corner_balls`), and triangle/box bisection
  (`splitTri3Q_cover`, `splitBoxH/D2/D3_cover`) preserves full domain coverage and guarantees
  `3 / 32 ≤ Phi4 (muOfGaps h d2 d3) p M`.

- **Part 7 (`checkInteriorPiece_sound`, `checkInteriorBlock_sound`):**
  Every coupled 3-regime interior dual leaf (`verifyInteriorDual_sound`, including proof that the
  omitted `(!c1Lin && aLin)` mode is mathematically impossible), empty-regime leaf
  (`checkInteriorEmpty_sound`), center-ball leaf (`checkInteriorCenter_sound` &
  `checkInteriorBlockCenter_sound` via `part4_giant_origin_center_ball`), tetrahedron/prism split
  (`splitTet4Q_cover`, `splitPrism6TQ_cover`, `splitPrism6EQ_cover`), and root 3-regime dispatch
  (`coupled_3regime_tiling`) preserves full domain coverage and guarantees
  `3 / 32 ≤ Phi4 (muOfGaps h d2 d3) p M`.
-/

@[expose] public section
noncomputable section

namespace GaussianBAI

namespace K4

open Finset

/-! ### Section 1: Box3Q & Adaptive Cutoff Real Semantics -/

lemma qConst_valid :
    qZero.Valid ∧ qOne.Valid ∧ qQuarter.Valid ∧ qThird.Valid ∧ qFifth.Valid ∧
    qTenth.Valid ∧ qTwentieth.Valid ∧ qCenterP.Valid ∧ qSeven25.Valid ∧
    qCenterR.Valid ∧ qK1.Valid ∧ qK2.Valid ∧ qCmax.Valid ∧ qSixFifths.Valid ∧ qFiveHalves.Valid := by
  simp only [Q.Valid, qZero, qOne, qQuarter, qThird, qFifth, qTenth, qTwentieth,
    qCenterP, qSeven25, qCenterR, qK1, qK2, qCmax, qSixFifths, qFiveHalves]
  decide

lemma qZero_toReal : qZero.toReal = 0 := by norm_num [qZero, Q.toReal]
lemma qOne_toReal : qOne.toReal = 1 := by norm_num [qOne, Q.toReal]
lemma qQuarter_toReal : qQuarter.toReal = 1 / 4 := by norm_num [qQuarter, Q.toReal]
lemma qThird_toReal : qThird.toReal = 1 / 3 := by norm_num [qThird, Q.toReal]
lemma qFifth_toReal : qFifth.toReal = 1 / 5 := by norm_num [qFifth, Q.toReal]
lemma qTenth_toReal : qTenth.toReal = 1 / 10 := by norm_num [qTenth, Q.toReal]
lemma qTwentieth_toReal : qTwentieth.toReal = 1 / 20 := by norm_num [qTwentieth, Q.toReal]
lemma qCenterP_toReal : qCenterP.toReal = 9 / 100 := by norm_num [qCenterP, Q.toReal]
lemma qSeven25_toReal : qSeven25.toReal = 7 / 25 := by norm_num [qSeven25, Q.toReal]
lemma qCenterR_toReal : qCenterR.toReal = 9 / 25 := by norm_num [qCenterR, Q.toReal]
lemma qK1_toReal : qK1.toReal = 11 / 25 := by norm_num [qK1, Q.toReal]
lemma qK2_toReal : qK2.toReal = 13 / 25 := by norm_num [qK2, Q.toReal]
lemma qCmax_toReal : qCmax.toReal = 11 / 25 := by norm_num [qCmax, Q.toReal]

def Box3Q.Valid (b : Box3Q) : Prop :=
  b.h0.Valid ∧ b.h1.Valid ∧ b.d20.Valid ∧ b.d21.Valid ∧ b.d30.Valid ∧ b.d31.Valid ∧
  0 ≤ b.h0.toReal ∧ b.h0.toReal ≤ b.h1.toReal ∧
  0 ≤ b.d20.toReal ∧ b.d20.toReal ≤ b.d21.toReal ∧
  0 ≤ b.d30.toReal ∧ b.d30.toReal ≤ b.d31.toReal

def InBox3Q (b : Box3Q) (h d2 d3 : ℝ) : Prop :=
  b.h0.toReal ≤ h ∧ h ≤ b.h1.toReal ∧
  b.d20.toReal ≤ d2 ∧ d2 ≤ b.d21.toReal ∧
  b.d30.toReal ≤ d3 ∧ d3 ≤ b.d31.toReal

def c1LinReal (d2 d3 : ℝ) : ℝ := 1 / 4 + 11 / 25 * (d2 + d3 / 2)
def aLinReal (h d2 d3 : ℝ) : ℝ := 1 / 4 + 13 / 25 * (h + d2 + d3 / 2)
def sliceLinReal (idx : Fin 4) (h d2 d3 : ℝ) : ℝ := if idx = 0 then c1LinReal d2 d3 else aLinReal h d2 d3
def sliceClampReal (idx : Fin 4) (h d2 d3 : ℝ) : ℝ := if idx = 0 then c1Of d2 d3 else aOf h d2 d3

lemma c1LinQ_valid {d2 d3 : Q} (hd2 : d2.Valid) (hd3 : d3.Valid) : (c1LinQ d2 d3).Valid :=
  qAdd_valid qConst_valid.2.2.1 (qMul_valid qConst_valid.2.2.2.2.2.2.2.2.2.2.1 (qAdd_valid hd2 (qDiv2_valid hd3)))

lemma c1LinQ_toReal {d2 d3 : Q} (hd2 : d2.Valid) (hd3 : d3.Valid) :
    (c1LinQ d2 d3).toReal = c1LinReal d2.toReal d3.toReal := by
  unfold c1LinQ c1LinReal
  rw [qAdd_toReal qConst_valid.2.2.1 (qMul_valid qConst_valid.2.2.2.2.2.2.2.2.2.2.1 (qAdd_valid hd2 (qDiv2_valid hd3))),
      qMul_toReal qConst_valid.2.2.2.2.2.2.2.2.2.2.1 (qAdd_valid hd2 (qDiv2_valid hd3)),
      qAdd_toReal hd2 (qDiv2_valid hd3), qDiv2_toReal hd3, qQuarter_toReal, qK1_toReal]

lemma aLinQ_valid {h d2 d3 : Q} (hh : h.Valid) (hd2 : d2.Valid) (hd3 : d3.Valid) : (aLinQ h d2 d3).Valid :=
  qAdd_valid qConst_valid.2.2.1
    (qMul_valid qConst_valid.2.2.2.2.2.2.2.2.2.2.2.1 (qAdd_valid hh (qAdd_valid hd2 (qDiv2_valid hd3))))

lemma aLinQ_toReal {h d2 d3 : Q} (hh : h.Valid) (hd2 : d2.Valid) (hd3 : d3.Valid) :
    (aLinQ h d2 d3).toReal = aLinReal h.toReal d2.toReal d3.toReal := by
  unfold aLinQ aLinReal
  rw [qAdd_toReal qConst_valid.2.2.1
        (qMul_valid qConst_valid.2.2.2.2.2.2.2.2.2.2.2.1 (qAdd_valid hh (qAdd_valid hd2 (qDiv2_valid hd3)))),
      qMul_toReal qConst_valid.2.2.2.2.2.2.2.2.2.2.2.1 (qAdd_valid hh (qAdd_valid hd2 (qDiv2_valid hd3))),
      qAdd_toReal hh (qAdd_valid hd2 (qDiv2_valid hd3)),
      qAdd_toReal hd2 (qDiv2_valid hd3), qDiv2_toReal hd3, qQuarter_toReal, qK2_toReal]
  ring

lemma c1ClampQ_valid {d2 d3 : Q} (hd2 : d2.Valid) (hd3 : d3.Valid) : (c1ClampQ d2 d3).Valid :=
  qMin_valid (c1LinQ_valid hd2 hd3) qConst_valid.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma c1ClampQ_toReal {d2 d3 : Q} (hd2 : d2.Valid) (hd3 : d3.Valid) :
    (c1ClampQ d2 d3).toReal = c1Of d2.toReal d3.toReal := by
  unfold c1ClampQ c1Of
  rw [qMin_toReal (c1LinQ_valid hd2 hd3) qConst_valid.2.2.2.2.2.2.2.2.2.2.2.2.1,
      c1LinQ_toReal hd2 hd3, qCmax_toReal]; rfl

lemma aClampQ_valid {h d2 d3 : Q} (hh : h.Valid) (hd2 : d2.Valid) (hd3 : d3.Valid) : (aClampQ h d2 d3).Valid :=
  qMin_valid (aLinQ_valid hh hd2 hd3) qConst_valid.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma aClampQ_toReal {h d2 d3 : Q} (hh : h.Valid) (hd2 : d2.Valid) (hd3 : d3.Valid) :
    (aClampQ h d2 d3).toReal = aOf h.toReal d2.toReal d3.toReal := by
  unfold aClampQ aOf
  rw [qMin_toReal (aLinQ_valid hh hd2 hd3) qConst_valid.2.2.2.2.2.2.2.2.2.2.2.2.1,
      aLinQ_toReal hh hd2 hd3, qCmax_toReal]
  unfold aLinReal; ring_nf

lemma sliceLinQ_valid (idx : Fin 4) {h d2 d3 : Q} (hh : h.Valid) (hd2 : d2.Valid) (hd3 : d3.Valid) :
    (sliceLinQ idx h d2 d3).Valid := by
  unfold sliceLinQ; split_ifs
  · exact c1LinQ_valid hd2 hd3
  · exact aLinQ_valid hh hd2 hd3

lemma sliceLinQ_toReal (idx : Fin 4) {h d2 d3 : Q} (hh : h.Valid) (hd2 : d2.Valid) (hd3 : d3.Valid) :
    (sliceLinQ idx h d2 d3).toReal = sliceLinReal idx h.toReal d2.toReal d3.toReal := by
  unfold sliceLinQ sliceLinReal
  by_cases h0 : idx = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte]; exact c1LinQ_toReal hd2 hd3
  · have hne : (idx == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte, h0]; exact aLinQ_toReal hh hd2 hd3

lemma sliceClampQ_valid (idx : Fin 4) {h d2 d3 : Q} (hh : h.Valid) (hd2 : d2.Valid) (hd3 : d3.Valid) :
    (sliceClampQ idx h d2 d3).Valid :=
  qMin_valid (sliceLinQ_valid idx hh hd2 hd3) qConst_valid.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sliceClampQ_toReal (idx : Fin 4) {h d2 d3 : Q} (hh : h.Valid) (hd2 : d2.Valid) (hd3 : d3.Valid) :
    (sliceClampQ idx h d2 d3).toReal = sliceClampReal idx h.toReal d2.toReal d3.toReal := by
  unfold sliceClampQ sliceClampReal
  rw [qMin_toReal (sliceLinQ_valid idx hh hd2 hd3) qConst_valid.2.2.2.2.2.2.2.2.2.2.2.2.1,
      sliceLinQ_toReal idx hh hd2 hd3, qCmax_toReal]
  by_cases h0 : idx = 0
  · subst h0; simp [sliceLinReal, c1LinReal, c1Of]
  · simp [sliceLinReal, aLinReal, aOf, h0]

lemma boxRadQ_valid {b : Box3Q} (hb : b.Valid) : (boxRadQ b).Valid :=
  qAdd_valid hb.2.1 (qAdd_valid (qMul_valid (qOfInt_valid 2) hb.2.2.2.1)
    (qMul_valid (qOfInt_valid 3) hb.2.2.2.2.2.1))

lemma boxRadQ_toReal {b : Box3Q} (hb : b.Valid) :
    (boxRadQ b).toReal = b.h1.toReal + 2 * b.d21.toReal + 3 * b.d31.toReal := by
  unfold boxRadQ
  rw [qAdd_toReal hb.2.1 (qAdd_valid (qMul_valid (qOfInt_valid 2) hb.2.2.2.1)
        (qMul_valid (qOfInt_valid 3) hb.2.2.2.2.2.1)),
      qAdd_toReal (qMul_valid (qOfInt_valid 2) hb.2.2.2.1)
        (qMul_valid (qOfInt_valid 3) hb.2.2.2.2.2.1),
      qMul_toReal (qOfInt_valid 2) hb.2.2.2.1, qMul_toReal (qOfInt_valid 3) hb.2.2.2.2.2.1,
      qOfInt_toReal, qOfInt_toReal]
  push_cast; ring

lemma muOfGapQ_valid {h d2 d3 : Q} (hh : h.Valid) (hd2 : d2.Valid) (hd3 : d3.Valid) :
    let m := muOfGapQ h d2 d3
    m.1.Valid ∧ m.2.1.Valid ∧ m.2.2.1.Valid ∧ m.2.2.2.Valid := by
  refine ⟨qAdd_valid hh (qAdd_valid hd2 hd3), qAdd_valid hd2 hd3, hd3, qConst_valid.1⟩

lemma muOfGapQ_toReal {h d2 d3 : Q} (hh : h.Valid) (hd2 : d2.Valid) (hd3 : d3.Valid) :
    let m := muOfGapQ h d2 d3
    ![m.1.toReal, m.2.1.toReal, m.2.2.1.toReal, m.2.2.2.toReal] =
      muOfGaps h.toReal d2.toReal d3.toReal := by
  ext j; unfold muOfGapQ muOfGaps
  match j with
  | 0 =>
    simp only [Matrix.cons_val_zero]
    rw [qAdd_toReal hh (qAdd_valid hd2 hd3), qAdd_toReal hd2 hd3]; ring
  | 1 =>
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [qAdd_toReal hd2 hd3]
  | 2 =>
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  | 3 =>
    simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    exact qZero_toReal

lemma splitBoxH_valid {b : Box3Q} (hb : b.Valid) : (splitBoxH b).1.Valid ∧ (splitBoxH b).2.Valid := by
  obtain ⟨hh0, hh1, hd20, hd21, hd30, hd31, h0, h01, d20, d201, d30, d301⟩ := hb
  have hm := qMid_valid hh0 hh1
  have hmr := qMid_toReal hh0 hh1
  dsimp only [splitBoxH]
  exact ⟨⟨hh0, hm, hd20, hd21, hd30, hd31, h0, by linarith, d20, d201, d30, d301⟩,
         ⟨hm, hh1, hd20, hd21, hd30, hd31, by linarith, by linarith, d20, d201, d30, d301⟩⟩

lemma splitBoxH_cover {b : Box3Q} (_hb : b.Valid) {h d2 d3 : ℝ} (hin : InBox3Q b h d2 d3) :
    InBox3Q (splitBoxH b).1 h d2 d3 ∨ InBox3Q (splitBoxH b).2 h d2 d3 := by
  dsimp only [splitBoxH]
  by_cases hcmp : h ≤ (qMid b.h0 b.h1).toReal
  · left; exact ⟨hin.1, hcmp, hin.2.2⟩
  · right; exact ⟨le_of_not_ge hcmp, hin.2.1, hin.2.2⟩

lemma splitBoxD2_valid {b : Box3Q} (hb : b.Valid) : (splitBoxD2 b).1.Valid ∧ (splitBoxD2 b).2.Valid := by
  obtain ⟨hh0, hh1, hd20, hd21, hd30, hd31, h0, h01, d20, d201, d30, d301⟩ := hb
  have hm := qMid_valid hd20 hd21
  have hmr := qMid_toReal hd20 hd21
  dsimp only [splitBoxD2]
  exact ⟨⟨hh0, hh1, hd20, hm, hd30, hd31, h0, h01, d20, by linarith, d30, d301⟩,
         ⟨hh0, hh1, hm, hd21, hd30, hd31, h0, h01, by linarith, by linarith, d30, d301⟩⟩

lemma splitBoxD2_cover {b : Box3Q} (_hb : b.Valid) {h d2 d3 : ℝ} (hin : InBox3Q b h d2 d3) :
    InBox3Q (splitBoxD2 b).1 h d2 d3 ∨ InBox3Q (splitBoxD2 b).2 h d2 d3 := by
  dsimp only [splitBoxD2]
  by_cases hcmp : d2 ≤ (qMid b.d20 b.d21).toReal
  · left; exact ⟨hin.1, hin.2.1, hin.2.2.1, hcmp, hin.2.2.2.2⟩
  · right; exact ⟨hin.1, hin.2.1, le_of_not_ge hcmp, hin.2.2.2.1, hin.2.2.2.2⟩

lemma splitBoxD3_valid {b : Box3Q} (hb : b.Valid) : (splitBoxD3 b).1.Valid ∧ (splitBoxD3 b).2.Valid := by
  obtain ⟨hh0, hh1, hd20, hd21, hd30, hd31, h0, h01, d20, d201, d30, d301⟩ := hb
  have hm := qMid_valid hd30 hd31
  have hmr := qMid_toReal hd30 hd31
  dsimp only [splitBoxD3]
  exact ⟨⟨hh0, hh1, hd20, hd21, hd30, hm, h0, h01, d20, d201, d30, by linarith⟩,
         ⟨hh0, hh1, hd20, hd21, hm, hd31, h0, h01, d20, d201, by linarith, by linarith⟩⟩

lemma splitBoxD3_cover {b : Box3Q} (_hb : b.Valid) {h d2 d3 : ℝ} (hin : InBox3Q b h d2 d3) :
    InBox3Q (splitBoxD3 b).1 h d2 d3 ∨ InBox3Q (splitBoxD3 b).2 h d2 d3 := by
  dsimp only [splitBoxD3]
  by_cases hcmp : d3 ≤ (qMid b.d30 b.d31).toReal
  · left; exact ⟨hin.1, hin.2.1, hin.2.2.1, hin.2.2.2.1, hin.2.2.2.2.1, hcmp⟩
  · right; exact ⟨hin.1, hin.2.1, hin.2.2.1, hin.2.2.2.1, le_of_not_ge hcmp, hin.2.2.2.2.2⟩

/-! ### Section 2: Part 6 (`SliceTree`) Soundness & Coverage -/

def Vec3Q.Valid (v : Vec3Q) : Prop :=
  v.x0.Valid ∧ v.x1.Valid ∧ v.x2.Valid ∧
  0 ≤ v.x0.toReal ∧ 0 ≤ v.x1.toReal ∧ 0 ≤ v.x2.toReal ∧
  v.x0.toReal + v.x1.toReal + v.x2.toReal = 1

def Tri3Q.Valid (T : Tri3Q) : Prop := T.v0.Valid ∧ T.v1.Valid ∧ T.v2.Valid

lemma rootTri3Q_valid : rootTri3Q.Valid := by
  dsimp only [Tri3Q.Valid, Vec3Q.Valid, rootTri3Q]
  refine ⟨⟨qConst_valid.2.1, qConst_valid.1, qConst_valid.1, by simp [qOne_toReal],
           by simp [qZero_toReal], by simp [qZero_toReal], by simp [qOne_toReal, qZero_toReal]⟩,
          ⟨qConst_valid.1, qConst_valid.2.1, qConst_valid.1, by simp [qZero_toReal],
           by simp [qOne_toReal], by simp [qZero_toReal], by simp [qOne_toReal, qZero_toReal]⟩,
          ⟨qConst_valid.1, qConst_valid.1, qConst_valid.2.1, by simp [qZero_toReal],
           by simp [qZero_toReal], by simp [qOne_toReal], by simp [qOne_toReal, qZero_toReal]⟩⟩

def InTri3Q (T : Tri3Q) (t0 t1 t2 : ℝ) : Prop :=
  ∃ w0 w1 w2 : ℝ, 0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ w0 + w1 + w2 = 1 ∧
    t0 = w0 * T.v0.x0.toReal + w1 * T.v1.x0.toReal + w2 * T.v2.x0.toReal ∧
    t1 = w0 * T.v0.x1.toReal + w1 * T.v1.x1.toReal + w2 * T.v2.x1.toReal ∧
    t2 = w0 * T.v0.x2.toReal + w1 * T.v1.x2.toReal + w2 * T.v2.x2.toReal

def slicePoint (idx : Fin 4) (c t0 t1 t2 : ℝ) : Fin 4 → ℝ :=
  match idx with
  | 0 => ![c, (1 - c) * t0, (1 - c) * t1, (1 - c) * t2]
  | 1 => ![(1 - c) * t0, c, (1 - c) * t1, (1 - c) * t2]
  | 2 => ![(1 - c) * t0, (1 - c) * t1, c, (1 - c) * t2]
  | 3 => ![(1 - c) * t0, (1 - c) * t1, (1 - c) * t2, c]

lemma inTri3Q_simplex {T : Tri3Q} (hT : T.Valid) {t0 t1 t2 : ℝ} (hin : InTri3Q T t0 t1 t2) :
    0 ≤ t0 ∧ 0 ≤ t1 ∧ 0 ≤ t2 ∧ t0 + t1 + t2 = 1 := by
  obtain ⟨w0, w1, w2, hw0, hw1, hw2, hws, ht0, ht1, ht2⟩ := hin
  refine ⟨by rw [ht0]; linarith [mul_nonneg hw0 hT.1.2.2.2.1, mul_nonneg hw1 hT.2.1.2.2.2.1, mul_nonneg hw2 hT.2.2.2.2.2.1],
          by rw [ht1]; linarith [mul_nonneg hw0 hT.1.2.2.2.2.1, mul_nonneg hw1 hT.2.1.2.2.2.2.1, mul_nonneg hw2 hT.2.2.2.2.2.2.1],
          by rw [ht2]; linarith [mul_nonneg hw0 hT.1.2.2.2.2.2.1, mul_nonneg hw1 hT.2.1.2.2.2.2.2.1, mul_nonneg hw2 hT.2.2.2.2.2.2.2.1],
          ?_⟩
  rw [ht0, ht1, ht2]
  linear_combination w0 * hT.1.2.2.2.2.2.2 + w1 * hT.2.1.2.2.2.2.2.2 + w2 * hT.2.2.2.2.2.2.2.2 + hws

lemma slicePoint_simplex (idx : Fin 4) {c t0 t1 t2 : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (hts : t0 + t1 + t2 = 1) :
    Simplex (slicePoint idx c t0 t1 t2) := by
  have h1c : 0 ≤ 1 - c := by linarith
  refine ⟨fun j => ?_, ?_⟩
  · match idx, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact hc0
    | 0, 1 | 1, 0 | 2, 0 | 3, 0 => exact mul_nonneg h1c ht0
    | 0, 2 | 1, 2 | 2, 1 | 3, 1 => exact mul_nonneg h1c ht1
    | 0, 3 | 1, 3 | 2, 3 | 3, 2 => exact mul_nonneg h1c ht2
  · match idx with
    | 0 | 1 | 2 | 3 =>
      simp only [slicePoint, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (1 - c) * hts

lemma slicePoint_at_idx (idx : Fin 4) (c t0 t1 t2 : ℝ) :
    slicePoint idx c t0 t1 t2 idx = c := by
  match idx with
  | 0 | 1 | 2 | 3 => rfl

lemma slicePoint_inS1Adapt (idx : Fin 4) {h d2 d3 t0 t1 t2 : ℝ}
    (hh : 0 ≤ h) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3)
    (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (hts : t0 + t1 + t2 = 1) :
    InS1Adapt h d2 d3 (slicePoint idx (sliceClampReal idx h d2 d3) t0 t1 t2) := by
  have hc_ge : 1 / 4 ≤ sliceClampReal idx h d2 d3 := by
    unfold sliceClampReal c1Of aOf
    split_ifs <;> exact le_min (by linarith) (by norm_num)
  have hc_le : sliceClampReal idx h d2 d3 ≤ 11 / 25 := by
    unfold sliceClampReal c1Of aOf
    split_ifs <;> exact min_le_right _ _
  refine ⟨slicePoint_simplex idx (by linarith) (by linarith) ht0 ht1 ht2 hts, ?_⟩
  match idx with
  | 0 => exact Or.inr (Or.inl rfl)
  | 1 => exact Or.inr (Or.inr (Or.inl rfl))
  | 2 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

lemma midVec3Q_valid {a b : Vec3Q} (ha : a.Valid) (hb : b.Valid) : (midVec3Q a b).Valid := by
  dsimp only [Vec3Q.Valid, midVec3Q]
  refine ⟨qMid_valid ha.1 hb.1, qMid_valid ha.2.1 hb.2.1, qMid_valid ha.2.2.1 hb.2.2.1,
    by rw [qMid_toReal ha.1 hb.1]; linarith [ha.2.2.2.1, hb.2.2.2.1],
    by rw [qMid_toReal ha.2.1 hb.2.1]; linarith [ha.2.2.2.2.1, hb.2.2.2.2.1],
    by rw [qMid_toReal ha.2.2.1 hb.2.2.1]; linarith [ha.2.2.2.2.2.1, hb.2.2.2.2.2.1],
    by rw [qMid_toReal ha.1 hb.1, qMid_toReal ha.2.1 hb.2.1, qMid_toReal ha.2.2.1 hb.2.2.1]
       linarith [ha.2.2.2.2.2.2, hb.2.2.2.2.2.2]⟩

lemma splitTri3Q_valid {T : Tri3Q} (hT : T.Valid) (ui uj : Fin 3) :
    (splitTri3Q T ui uj).1.Valid ∧ (splitTri3Q T ui uj).2.Valid := by
  have hget : ∀ k : Fin 3, (T.get k).Valid := fun k => by
    match k with | 0 => exact hT.1 | 1 => exact hT.2.1 | 2 => exact hT.2.2
  have hm := midVec3Q_valid (hget ui) (hget uj)
  have hset : ∀ (k : Fin 3) {v : Vec3Q}, v.Valid → (T.set k v).Valid := fun k v hv => by
    match k with
    | 0 => exact ⟨hv, hT.2.1, hT.2.2⟩
    | 1 => exact ⟨hT.1, hv, hT.2.2⟩
    | 2 => exact ⟨hT.1, hT.2.1, hv⟩
  exact ⟨hset uj hm, hset ui hm⟩

private lemma exists_boxCorner (box : Box3Q) {hh dd2 dd3 : ℝ}
    (hhh : hh ∈ ({box.h0.toReal, box.h1.toReal} : Finset ℝ))
    (hdd2 : dd2 ∈ ({box.d20.toReal, box.d21.toReal} : Finset ℝ))
    (hdd3 : dd3 ∈ ({box.d30.toReal, box.d31.toReal} : Finset ℝ)) :
    ∃ c ∈ boxCorners3Q box, c.1.toReal = hh ∧ c.2.1.toReal = dd2 ∧ c.2.2.toReal = dd3 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hhh hdd2 hdd3
  rcases hhh with rfl | rfl <;> rcases hdd2 with rfl | rfl <;> rcases hdd3 with rfl | rfl
  · exact ⟨(box.h0, box.d20, box.d30), by simp [boxCorners3Q], rfl, rfl, rfl⟩
  · exact ⟨(box.h0, box.d20, box.d31), by simp [boxCorners3Q], rfl, rfl, rfl⟩
  · exact ⟨(box.h0, box.d21, box.d30), by simp [boxCorners3Q], rfl, rfl, rfl⟩
  · exact ⟨(box.h0, box.d21, box.d31), by simp [boxCorners3Q], rfl, rfl, rfl⟩
  · exact ⟨(box.h1, box.d20, box.d30), by simp [boxCorners3Q], rfl, rfl, rfl⟩
  · exact ⟨(box.h1, box.d20, box.d31), by simp [boxCorners3Q], rfl, rfl, rfl⟩
  · exact ⟨(box.h1, box.d21, box.d30), by simp [boxCorners3Q], rfl, rfl, rfl⟩
  · exact ⟨(box.h1, box.d21, box.d31), by simp [boxCorners3Q], rfl, rfl, rfl⟩

private lemma tri3Q_get_0 (T : Tri3Q) : T.get 0 = T.v0 := rfl
private lemma tri3Q_get_1 (T : Tri3Q) : T.get 1 = T.v1 := rfl
private lemma tri3Q_get_2 (T : Tri3Q) : T.get 2 = T.v2 := rfl
private lemma tri3Q_set_0 (T : Tri3Q) (w : Vec3Q) : T.set 0 w = { T with v0 := w } := rfl
private lemma tri3Q_set_1 (T : Tri3Q) (w : Vec3Q) : T.set 1 w = { T with v1 := w } := rfl
private lemma tri3Q_set_2 (T : Tri3Q) (w : Vec3Q) : T.set 2 w = { T with v2 := w } := rfl

private lemma placeSlice4_0 (a b c e : Int) : placeSlice4 0 a b c e = (a, b, c, e) := rfl
private lemma placeSlice4_1 (a b c e : Int) : placeSlice4 1 a b c e = (b, a, c, e) := rfl
private lemma placeSlice4_2 (a b c e : Int) : placeSlice4 2 a b c e = (b, c, a, e) := rfl
private lemma placeSlice4_3 (a b c e : Int) : placeSlice4 3 a b c e = (b, c, e, a) := rfl

lemma splitTri3Q_cover {T : Tri3Q} (hT : T.Valid) {ui uj : Fin 3} (hne : ui ≠ uj)
    {t0 t1 t2 : ℝ} (hin : InTri3Q T t0 t1 t2) :
    InTri3Q (splitTri3Q T ui uj).1 t0 t1 t2 ∨ InTri3Q (splitTri3Q T ui uj).2 t0 t1 t2 := by
  obtain ⟨w0, w1, w2, hw0, hw1, hw2, hws, ht0, ht1, ht2⟩ := hin
  have hm0 := fun {a b : Vec3Q} (ha : a.Valid) (hb : b.Valid) => qMid_toReal ha.1 hb.1
  have hm1 := fun {a b : Vec3Q} (ha : a.Valid) (hb : b.Valid) => qMid_toReal ha.2.1 hb.2.1
  have hm2 := fun {a b : Vec3Q} (ha : a.Valid) (hb : b.Valid) => qMid_toReal ha.2.2.1 hb.2.2.1
  match ui, uj with
  | 0, 0 | 1, 1 | 2, 2 => exact False.elim (hne rfl)
  | 0, 1 =>
    by_cases h : w0 ≤ w1
    · right; refine ⟨2 * w0, w1 - w0, w2, by linarith, by linarith, hw2, by linarith, ?_, ?_, ?_⟩
      · rw [ht0]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_1, tri3Q_set_0, midVec3Q]; rw [hm0 hT.1 hT.2.1]; ring
      · rw [ht1]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_1, tri3Q_set_0, midVec3Q]; rw [hm1 hT.1 hT.2.1]; ring
      · rw [ht2]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_1, tri3Q_set_0, midVec3Q]; rw [hm2 hT.1 hT.2.1]; ring
    · left; refine ⟨w0 - w1, 2 * w1, w2, by linarith, by linarith, hw2, by linarith, ?_, ?_, ?_⟩
      · rw [ht0]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_1, tri3Q_set_1, midVec3Q]; rw [hm0 hT.1 hT.2.1]; ring
      · rw [ht1]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_1, tri3Q_set_1, midVec3Q]; rw [hm1 hT.1 hT.2.1]; ring
      · rw [ht2]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_1, tri3Q_set_1, midVec3Q]; rw [hm2 hT.1 hT.2.1]; ring
  | 1, 0 =>
    by_cases h : w1 ≤ w0
    · right; refine ⟨w0 - w1, 2 * w1, w2, by linarith, by linarith, hw2, by linarith, ?_, ?_, ?_⟩
      · rw [ht0]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_1, tri3Q_set_1, midVec3Q]; rw [hm0 hT.2.1 hT.1]; ring
      · rw [ht1]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_1, tri3Q_set_1, midVec3Q]; rw [hm1 hT.2.1 hT.1]; ring
      · rw [ht2]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_1, tri3Q_set_1, midVec3Q]; rw [hm2 hT.2.1 hT.1]; ring
    · left; refine ⟨2 * w0, w1 - w0, w2, by linarith, by linarith, hw2, by linarith, ?_, ?_, ?_⟩
      · rw [ht0]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_1, tri3Q_set_0, midVec3Q]; rw [hm0 hT.2.1 hT.1]; ring
      · rw [ht1]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_1, tri3Q_set_0, midVec3Q]; rw [hm1 hT.2.1 hT.1]; ring
      · rw [ht2]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_1, tri3Q_set_0, midVec3Q]; rw [hm2 hT.2.1 hT.1]; ring
  | 0, 2 =>
    by_cases h : w0 ≤ w2
    · right; refine ⟨2 * w0, w1, w2 - w0, by linarith, hw1, by linarith, by linarith, ?_, ?_, ?_⟩
      · rw [ht0]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_2, tri3Q_set_0, midVec3Q]; rw [hm0 hT.1 hT.2.2]; ring
      · rw [ht1]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_2, tri3Q_set_0, midVec3Q]; rw [hm1 hT.1 hT.2.2]; ring
      · rw [ht2]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_2, tri3Q_set_0, midVec3Q]; rw [hm2 hT.1 hT.2.2]; ring
    · left; refine ⟨w0 - w2, w1, 2 * w2, by linarith, hw1, by linarith, by linarith, ?_, ?_, ?_⟩
      · rw [ht0]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_2, tri3Q_set_2, midVec3Q]; rw [hm0 hT.1 hT.2.2]; ring
      · rw [ht1]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_2, tri3Q_set_2, midVec3Q]; rw [hm1 hT.1 hT.2.2]; ring
      · rw [ht2]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_2, tri3Q_set_2, midVec3Q]; rw [hm2 hT.1 hT.2.2]; ring
  | 2, 0 =>
    by_cases h : w2 ≤ w0
    · right; refine ⟨w0 - w2, w1, 2 * w2, by linarith, hw1, by linarith, by linarith, ?_, ?_, ?_⟩
      · rw [ht0]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_2, tri3Q_set_2, midVec3Q]; rw [hm0 hT.2.2 hT.1]; ring
      · rw [ht1]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_2, tri3Q_set_2, midVec3Q]; rw [hm1 hT.2.2 hT.1]; ring
      · rw [ht2]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_2, tri3Q_set_2, midVec3Q]; rw [hm2 hT.2.2 hT.1]; ring
    · left; refine ⟨2 * w0, w1, w2 - w0, by linarith, hw1, by linarith, by linarith, ?_, ?_, ?_⟩
      · rw [ht0]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_2, tri3Q_set_0, midVec3Q]; rw [hm0 hT.2.2 hT.1]; ring
      · rw [ht1]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_2, tri3Q_set_0, midVec3Q]; rw [hm1 hT.2.2 hT.1]; ring
      · rw [ht2]; simp only [splitTri3Q, tri3Q_get_0, tri3Q_get_2, tri3Q_set_0, midVec3Q]; rw [hm2 hT.2.2 hT.1]; ring
  | 1, 2 =>
    by_cases h : w1 ≤ w2
    · right; refine ⟨w0, 2 * w1, w2 - w1, hw0, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
      · rw [ht0]; simp only [splitTri3Q, tri3Q_get_1, tri3Q_get_2, tri3Q_set_1, midVec3Q]; rw [hm0 hT.2.1 hT.2.2]; ring
      · rw [ht1]; simp only [splitTri3Q, tri3Q_get_1, tri3Q_get_2, tri3Q_set_1, midVec3Q]; rw [hm1 hT.2.1 hT.2.2]; ring
      · rw [ht2]; simp only [splitTri3Q, tri3Q_get_1, tri3Q_get_2, tri3Q_set_1, midVec3Q]; rw [hm2 hT.2.1 hT.2.2]; ring
    · left; refine ⟨w0, w1 - w2, 2 * w2, hw0, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
      · rw [ht0]; simp only [splitTri3Q, tri3Q_get_1, tri3Q_get_2, tri3Q_set_2, midVec3Q]; rw [hm0 hT.2.1 hT.2.2]; ring
      · rw [ht1]; simp only [splitTri3Q, tri3Q_get_1, tri3Q_get_2, tri3Q_set_2, midVec3Q]; rw [hm1 hT.2.1 hT.2.2]; ring
      · rw [ht2]; simp only [splitTri3Q, tri3Q_get_1, tri3Q_get_2, tri3Q_set_2, midVec3Q]; rw [hm2 hT.2.1 hT.2.2]; ring
  | 2, 1 =>
    by_cases h : w2 ≤ w1
    · right; refine ⟨w0, w1 - w2, 2 * w2, hw0, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
      · rw [ht0]; simp only [splitTri3Q, tri3Q_get_1, tri3Q_get_2, tri3Q_set_2, midVec3Q]; rw [hm0 hT.2.2 hT.2.1]; ring
      · rw [ht1]; simp only [splitTri3Q, tri3Q_get_1, tri3Q_get_2, tri3Q_set_2, midVec3Q]; rw [hm1 hT.2.2 hT.2.1]; ring
      · rw [ht2]; simp only [splitTri3Q, tri3Q_get_1, tri3Q_get_2, tri3Q_set_2, midVec3Q]; rw [hm2 hT.2.2 hT.2.1]; ring
    · left; refine ⟨w0, 2 * w1, w2 - w1, hw0, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
      · rw [ht0]; simp only [splitTri3Q, tri3Q_get_1, tri3Q_get_2, tri3Q_set_1, midVec3Q]; rw [hm0 hT.2.2 hT.2.1]; ring
      · rw [ht1]; simp only [splitTri3Q, tri3Q_get_1, tri3Q_get_2, tri3Q_set_1, midVec3Q]; rw [hm1 hT.2.2 hT.2.1]; ring
      · rw [ht2]; simp only [splitTri3Q, tri3Q_get_1, tri3Q_get_2, tri3Q_set_1, midVec3Q]; rw [hm2 hT.2.2 hT.2.1]; ring

set_option maxHeartbeats 600000 in
/-- Soundness of `verifySliceLinearVert` (links `evalDual4NumInt` + `hessianDiagNumInt` to `box3_quad_lower`). -/
theorem verifySliceLinearVert_sound {idx : Fin 4} {isSat : Bool}
    {dc0 dc1 dc2 dcDen : Int}
    (hdc : (isSat = true ∧ dc0 = 0 ∧ dc1 = 0 ∧ dc2 = 0 ∧ dcDen = 1) ∨
           (isSat = false ∧ idx = 0 ∧ dc0 = 0 ∧ dc1 = 22 ∧ dc2 = 11 ∧ dcDen = 50) ∨
           (isSat = false ∧ idx ≠ 0 ∧ dc0 = 26 ∧ dc1 = 26 ∧ dc2 = 13 ∧ dcDen = 50))
    {v : Vec3Q} (hv : v.Valid) {box : Box3Q} (hbox : box.Valid)
    {d : Dual4Int} {dLam dF : Int} {u : UnpackedDual4}
    (hu : unpackDual4Int d dLam dF = some u)
    (hchk : verifySliceLinearVert idx dc0 dc1 dc2 dcDen isSat v box u dF = true)
    {h d2 d3 : ℝ} (hin : InBox3Q box h d2 d3) :
    (3 / 32 : ℝ) ≤ dualLB4 (lamOfDual d dLam) (FOfDual u dF) (muOfGaps h d2 d3)
      (slicePoint idx (if isSat then 11 / 25 else sliceLinReal idx h d2 d3)
        v.x0.toReal v.x1.toReal v.x2.toReal) := by
  obtain ⟨_, hdF, hpW, _, _, _, _, _⟩ := unpackDual4Int_sound hu
  have hdcDen_pos : 0 < dcDen := by rcases hdc with h | h | h <;> omega
  -- Extract all rational denominators & positivity
  let qT := commonDenom [v.x0, v.x1, v.x2]
  have hv_all : ∀ q ∈ [v.x0, v.x1, v.x2], q.Valid := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl; exact hv.1; exact hv.2.1; exact hv.2.2.1
  have hqT_pos : 0 < qT := commonDenom_pos hv_all
  let r0 := qDiv2 (qSub box.h1 box.h0)
  let r1 := qDiv2 (qSub box.d21 box.d20)
  let r2 := qDiv2 (qSub box.d31 box.d30)
  have hr0v : r0.Valid := qDiv2_valid (qSub_valid hbox.2.1 hbox.1)
  have hr1v : r1.Valid := qDiv2_valid (qSub_valid hbox.2.2.2.1 hbox.2.2.1)
  have hr2v : r2.Valid := qDiv2_valid (qSub_valid hbox.2.2.2.2.2.1 hbox.2.2.2.2.1)
  have hr_all : ∀ q ∈ [r0, r1, r2], q.Valid := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl; exact hr0v; exact hr1v; exact hr2v
  let qR := commonDenom [r0, r1, r2]
  have hqR_pos : 0 < qR := commonDenom_pos hr_all
  let corners := boxCorners3Q box
  have hcorn_v : ∀ c ∈ corners, c.1.Valid ∧ c.2.1.Valid ∧ c.2.2.Valid := by
    intro c hc; simp only [corners, boxCorners3Q, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by first | exact hbox.1 | exact hbox.2.1,
             by first | exact hbox.2.2.1 | exact hbox.2.2.2.1,
             by first | exact hbox.2.2.2.2.1 | exact hbox.2.2.2.2.2.1⟩
  let cList := corners.map fun (hc, d2c, d3c) => if isSat then qCmax else sliceLinQ idx hc d2c d3c
  have hcList_v : ∀ q ∈ cList, q.Valid := by
    intro q hq; obtain ⟨⟨hc, d2c, d3c⟩, hmem, rfl⟩ := List.mem_map.mp hq
    have ⟨h1, h2, h3⟩ := hcorn_v _ hmem
    cases isSat
    · exact sliceLinQ_valid idx h1 h2 h3
    · exact qConst_valid.2.2.2.2.2.2.2.2.2.2.2.2.1
  let qC := commonDenom cList
  have hqC_pos : 0 < qC := commonDenom_pos hcList_v
  let uQuads := corners.map fun (hc, d2c, d3c) => muOfGapQ hc d2c d3c
  let uFlat := uQuads.flatMap fun (u0, u1, u2, u3) => [u0, u1, u2, u3]
  have huFlat_v : ∀ q ∈ uFlat, q.Valid := by
    intro q hq
    obtain ⟨m, hm, hqm⟩ := List.mem_flatMap.mp hq
    obtain ⟨⟨hc, d2c, d3c⟩, hmem, rfl⟩ := List.mem_map.mp hm
    have ⟨h1, h2, h3⟩ := hcorn_v _ hmem
    have ⟨m0, m1, m2, m3⟩ := muOfGapQ_valid h1 h2 h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl <;> assumption
  let qU := commonDenom uFlat
  have hqU_pos : 0 < qU := commonDenom_pos huFlat_v
  let qP := qT * qC
  have hqP_pos : 0 < qP := Int.mul_pos hqT_pos hqC_pos
  let qE := qT * dcDen
  have hqE_pos : 0 < qE := Int.mul_pos hqT_pos hdcDen_pos
  let denQ := 22 * u.pW * qP * qP * dF * dF * qU
  let denP := 22 * u.pW * qE * qE * dF * dF * qR * qR
  have hdenQ_pos : (0 : ℝ) < (denQ : ℝ) := by
    have : 0 < denQ := by dsimp only [denQ]; positivity
    exact_mod_cast this
  have hdenP_pos : (0 : ℝ) < (denP : ℝ) := by
    have : 0 < denP := by dsimp only [denP]; positivity
    exact_mod_cast this
  -- Define Q(h, d2, d3) and apply box3_quad_lower!
  let Qfn (hh dd2 dd3 : ℝ) : ℝ :=
    dualLB4 (lamOfDual d dLam) (FOfDual u dF) (muOfGaps hh dd2 dd3)
      (slicePoint idx (if isSat then 11 / 25 else sliceLinReal idx hh dd2 dd3)
        v.x0.toReal v.x1.toReal v.x2.toReal)
  let tb0 := scaleNum v.x0 qT; let tb1 := scaleNum v.x1 qT; let tb2 := scaleNum v.x2 qT
  have htb0 : (tb0 : ℝ) / (qT : ℝ) = v.x0.toReal := scaleNum_toReal hv.1 hqT_pos (commonDenom_dvd hv_all (by simp))
  have htb1 : (tb1 : ℝ) / (qT : ℝ) = v.x1.toReal := scaleNum_toReal hv.2.1 hqT_pos (commonDenom_dvd hv_all (by simp))
  have htb2 : (tb2 : ℝ) / (qT : ℝ) = v.x2.toReal := scaleNum_toReal hv.2.2.1 hqT_pos (commonDenom_dvd hv_all (by simp))
  let ePl := placeSlice4 idx qT (-tb0) (-tb1) (-tb2)
  let hInt (dn dm0 dm1 dm2 dm3 : Int) : Int :=
    if dn == 0 then 0
    else hessianDiagNumInt u dF qE (dn * ePl.1) (dn * ePl.2.1) (dn * ePl.2.2.1) (dn * ePl.2.2.2) dm0 dm1 dm2 dm3
  let H0 : ℝ := (hInt dc0 1 0 0 0 : ℝ) / (11 * (u.pW : ℝ) * (qE : ℝ) ^ 2 * (dF : ℝ) ^ 2)
  let H1 : ℝ := (hInt dc1 1 1 0 0 : ℝ) / (11 * (u.pW : ℝ) * (qE : ℝ) ^ 2 * (dF : ℝ) ^ 2)
  let H2 : ℝ := (hInt dc2 1 1 1 0 : ℝ) / (11 * (u.pW : ℝ) * (qE : ℝ) ^ 2 * (dF : ℝ) ^ 2)
  -- Prove the 3 constant-Hessian axis identities
  have hslice_aff : ∀ (c0 dc : ℝ) (t : ℝ),
      slicePoint idx (c0 + t * dc) v.x0.toReal v.x1.toReal v.x2.toReal =
      fun i => slicePoint idx c0 v.x0.toReal v.x1.toReal v.x2.toReal i +
        t * (![dc * ((ePl.1 : ℝ) / (qT : ℝ)), dc * ((ePl.2.1 : ℝ) / (qT : ℝ)),
               dc * ((ePl.2.2.1 : ℝ) / (qT : ℝ)), dc * ((ePl.2.2.2 : ℝ) / (qT : ℝ))] i) := by
    intro c0 dc t
    have hqT_ne : (qT : ℝ) ≠ 0 := by exact_mod_cast hqT_pos.ne'
    dsimp only [ePl]
    ext i
    have hcase : ∀ (j : Fin 4),
        slicePoint idx (c0 + t * dc) v.x0.toReal v.x1.toReal v.x2.toReal j =
        slicePoint idx c0 v.x0.toReal v.x1.toReal v.x2.toReal j +
          t * (![dc * (((placeSlice4 idx qT (-tb0) (-tb1) (-tb2)).1 : ℝ) / (qT : ℝ)),
                 dc * (((placeSlice4 idx qT (-tb0) (-tb1) (-tb2)).2.1 : ℝ) / (qT : ℝ)),
                 dc * (((placeSlice4 idx qT (-tb0) (-tb1) (-tb2)).2.2.1 : ℝ) / (qT : ℝ)),
                 dc * (((placeSlice4 idx qT (-tb0) (-tb1) (-tb2)).2.2.2 : ℝ) / (qT : ℝ))] j) := by
      intro j
      generalize hidx : idx = k
      match k, j with
      | 0, 0 => simp only [slicePoint, placeSlice4_0, Matrix.cons_val_zero]; rw [div_self hqT_ne, mul_one]
      | 1, 1 => simp only [slicePoint, placeSlice4_1, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [div_self hqT_ne, mul_one]
      | 2, 2 => simp only [slicePoint, placeSlice4_2, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; rw [div_self hqT_ne, mul_one]
      | 3, 3 => simp only [slicePoint, placeSlice4_3, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; rw [div_self hqT_ne, mul_one]
      | 0, 1 => simp [slicePoint, placeSlice4_0]; rw [neg_div, htb0]; ring
      | 1, 0 => simp [slicePoint, placeSlice4_1]; rw [neg_div, htb0]; ring
      | 2, 0 => simp [slicePoint, placeSlice4_2]; rw [neg_div, htb0]; ring
      | 3, 0 => simp [slicePoint, placeSlice4_3]; rw [neg_div, htb0]; ring
      | 0, 2 => simp [slicePoint, placeSlice4_0]; rw [neg_div, htb1]; ring
      | 1, 2 => simp [slicePoint, placeSlice4_1]; rw [neg_div, htb1]; ring
      | 2, 1 => simp [slicePoint, placeSlice4_2]; rw [neg_div, htb1]; ring
      | 3, 1 => simp [slicePoint, placeSlice4_3]; rw [neg_div, htb1]; ring
      | 0, 3 => simp [slicePoint, placeSlice4_0]; rw [neg_div, htb2]; ring
      | 1, 3 => simp [slicePoint, placeSlice4_1]; rw [neg_div, htb2]; ring
      | 2, 3 => simp [slicePoint, placeSlice4_2]; rw [neg_div, htb2]; ring
      | 3, 2 => simp [slicePoint, placeSlice4_3]; rw [neg_div, htb2]; ring
    exact hcase i
  have haxis_quad : ∀ (dn dm0 dm1 dm2 dm3 : Int) (mu0 p0 : Fin 4 → ℝ),
      ∃ B C : ℝ, ∀ t : ℝ,
        dualLB4 (lamOfDual d dLam) (FOfDual u dF)
          (fun j => mu0 j + t * (![(dm0 : ℝ), (dm1 : ℝ), (dm2 : ℝ), (dm3 : ℝ)] j))
          (fun i => p0 i + t * (![((dn : ℝ) / (dcDen : ℝ)) * ((ePl.1 : ℝ) / (qT : ℝ)),
                                  ((dn : ℝ) / (dcDen : ℝ)) * ((ePl.2.1 : ℝ) / (qT : ℝ)),
                                  ((dn : ℝ) / (dcDen : ℝ)) * ((ePl.2.2.1 : ℝ) / (qT : ℝ)),
                                  ((dn : ℝ) / (dcDen : ℝ)) * ((ePl.2.2.2 : ℝ) / (qT : ℝ))] i)) =
        ((hInt dn dm0 dm1 dm2 dm3 : ℝ) / (11 * (u.pW : ℝ) * (qE : ℝ) ^ 2 * (dF : ℝ) ^ 2) / 2) * t ^ 2 +
          B * t + C := by
    intro dn dm0 dm1 dm2 dm3 mu0 p0
    by_cases hdn : dn = 0
    · subst hdn
      have hhi0 : hInt 0 dm0 dm1 dm2 dm3 = 0 := by simp [hInt]
      rw [hhi0]; simp only [Int.cast_zero, zero_div, zero_mul, zero_add]
      refine ⟨-(∑ j : Fin 4, (∑ i : Fin 4, p0 i * FOfDual u dF i j) *
                (![(dm0 : ℝ), (dm1 : ℝ), (dm2 : ℝ), (dm3 : ℝ)] j)),
              dualLB4 (lamOfDual d dLam) (FOfDual u dF) mu0 p0, fun t => ?_⟩
      have hp_eq : (fun i => p0 i + t * (![(0 : ℝ), 0, 0, 0] i)) = p0 := by
        ext i; fin_cases i <;> simp
      rw [hp_eq]; unfold dualLB4; simp only [Fin.sum_univ_four]; ring
    · have hne_b : (dn == 0) = false := beq_false_of_ne hdn
      have hhi : hInt dn dm0 dm1 dm2 dm3 =
          hessianDiagNumInt u dF qE (dn * ePl.1) (dn * ePl.2.1) (dn * ePl.2.2.1) (dn * ePl.2.2.2)
            dm0 dm1 dm2 dm3 := by
        simp only [hInt, hne_b, Bool.false_eq_true, ↓reduceIte]
      rw [hhi]
      obtain ⟨B, C, hquad⟩ := hessianDiagNumInt_sound hu hqE_pos
        (dn * ePl.1) (dn * ePl.2.1) (dn * ePl.2.2.1) (dn * ePl.2.2.2) dm0 dm1 dm2 dm3 mu0 p0
      have hv_eq :
          ![((dn : ℝ) / (dcDen : ℝ)) * ((ePl.1 : ℝ) / (qT : ℝ)),
            ((dn : ℝ) / (dcDen : ℝ)) * ((ePl.2.1 : ℝ) / (qT : ℝ)),
            ((dn : ℝ) / (dcDen : ℝ)) * ((ePl.2.2.1 : ℝ) / (qT : ℝ)),
            ((dn : ℝ) / (dcDen : ℝ)) * ((ePl.2.2.2 : ℝ) / (qT : ℝ))] =
          ![((dn * ePl.1 : Int) : ℝ) / (qE : ℝ), ((dn * ePl.2.1 : Int) : ℝ) / (qE : ℝ),
            ((dn * ePl.2.2.1 : Int) : ℝ) / (qE : ℝ), ((dn * ePl.2.2.2 : Int) : ℝ) / (qE : ℝ)] := by
        have hqT_ne : (qT : ℝ) ≠ 0 := by exact_mod_cast hqT_pos.ne'
        have hdc_ne : (dcDen : ℝ) ≠ 0 := by exact_mod_cast hdcDen_pos.ne'
        ext i; dsimp only [qE]
        match i with
        | 0 => simp only [Matrix.cons_val_zero, Int.cast_mul]; field_simp [hqT_ne, hdc_ne]
        | 1 => simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_mul]; field_simp [hqT_ne, hdc_ne]
        | 2 => simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Int.cast_mul]; field_simp [hqT_ne, hdc_ne]
        | 3 => simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Int.cast_mul]; field_simp [hqT_ne, hdc_ne]
      refine ⟨B, C, fun t => ?_⟩
      rw [hv_eq]
      exact hquad t
  have hQ0 : ∀ dd2 dd3, ∃ B C, ∀ hh, Qfn hh dd2 dd3 = (H0 / 2) * hh ^ 2 + B * hh + C := by
    intro dd2 dd3
    obtain ⟨B, C, hq⟩ := haxis_quad dc0 1 0 0 0 (muOfGaps 0 dd2 dd3)
      (slicePoint idx (if isSat then 11 / 25 else sliceLinReal idx 0 dd2 dd3) v.x0.toReal v.x1.toReal v.x2.toReal)
    refine ⟨B, C, fun hh => ?_⟩
    have hmu : muOfGaps hh dd2 dd3 = fun j => muOfGaps 0 dd2 dd3 j + hh * (![(1 : ℝ), 0, 0, 0] j) := by
      ext j; match j with | 0 => simp [muOfGaps]; ring | 1 | 2 | 3 => simp [muOfGaps]
    have hc_eq : (if isSat then (11 / 25 : ℝ) else sliceLinReal idx hh dd2 dd3) =
        (if isSat then 11 / 25 else sliceLinReal idx 0 dd2 dd3) + hh * ((dc0 : ℝ) / (dcDen : ℝ)) := by
      rcases hdc with ⟨rfl, rfl, _, _, rfl⟩ | ⟨rfl, rfl, rfl, _, _, rfl⟩ | ⟨rfl, hne, rfl, _, _, rfl⟩
      · simp
      · simp [sliceLinReal, c1LinReal]
      · simp [sliceLinReal, aLinReal, hne]; ring
    dsimp only [Qfn, H0]
    rw [hmu, hc_eq, hslice_aff]
    simpa using hq hh
  have hQ1 : ∀ hh dd3, ∃ B C, ∀ dd2, Qfn hh dd2 dd3 = (H1 / 2) * dd2 ^ 2 + B * dd2 + C := by
    intro hh dd3
    obtain ⟨B, C, hq⟩ := haxis_quad dc1 1 1 0 0 (muOfGaps hh 0 dd3)
      (slicePoint idx (if isSat then 11 / 25 else sliceLinReal idx hh 0 dd3) v.x0.toReal v.x1.toReal v.x2.toReal)
    refine ⟨B, C, fun dd2 => ?_⟩
    have hmu : muOfGaps hh dd2 dd3 = fun j => muOfGaps hh 0 dd3 j + dd2 * (![(1 : ℝ), 1, 0, 0] j) := by
      ext j; match j with | 0 | 1 => simp [muOfGaps]; ring | 2 | 3 => simp [muOfGaps]
    have hc_eq : (if isSat then (11 / 25 : ℝ) else sliceLinReal idx hh dd2 dd3) =
        (if isSat then 11 / 25 else sliceLinReal idx hh 0 dd3) + dd2 * ((dc1 : ℝ) / (dcDen : ℝ)) := by
      rcases hdc with ⟨rfl, _, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl, _, rfl⟩ | ⟨rfl, hne, _, rfl, _, rfl⟩
      · simp
      · simp [sliceLinReal, c1LinReal]; ring
      · simp [sliceLinReal, aLinReal, hne]; ring
    dsimp only [Qfn, H1]
    rw [hmu, hc_eq, hslice_aff]
    simpa using hq dd2
  have hQ2 : ∀ hh dd2, ∃ B C, ∀ dd3, Qfn hh dd2 dd3 = (H2 / 2) * dd3 ^ 2 + B * dd3 + C := by
    intro hh dd2
    obtain ⟨B, C, hq⟩ := haxis_quad dc2 1 1 1 0 (muOfGaps hh dd2 0)
      (slicePoint idx (if isSat then 11 / 25 else sliceLinReal idx hh dd2 0) v.x0.toReal v.x1.toReal v.x2.toReal)
    refine ⟨B, C, fun dd3 => ?_⟩
    have hmu : muOfGaps hh dd2 dd3 = fun j => muOfGaps hh dd2 0 j + dd3 * (![(1 : ℝ), 1, 1, 0] j) := by
      ext j
      match j with
      | 0 => simp only [muOfGaps, Matrix.cons_val_zero]; ring
      | 1 => simp only [muOfGaps, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      | 2 => simp only [muOfGaps, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
      | 3 => simp only [muOfGaps, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
    have hc_eq : (if isSat then (11 / 25 : ℝ) else sliceLinReal idx hh dd2 dd3) =
        (if isSat then 11 / 25 else sliceLinReal idx hh dd2 0) + dd3 * ((dc2 : ℝ) / (dcDen : ℝ)) := by
      rcases hdc with ⟨rfl, _, _, rfl, rfl⟩ | ⟨rfl, rfl, _, _, rfl, rfl⟩ | ⟨rfl, hne, _, _, rfl, rfl⟩
      · simp
      · simp [sliceLinReal, c1LinReal]; ring
      · simp [sliceLinReal, aLinReal, hne]; ring
    dsimp only [Qfn, H2]
    rw [hmu, hc_eq, hslice_aff]
    simpa using hq dd3
  -- Precompute real penalty equality BEFORE unfolding verifySliceLinearVert!
  have hr0_eq : ((scaleNum r0 qR : Int) : ℝ) / (qR : ℝ) = (box.h1.toReal - box.h0.toReal) / 2 := by
    rw [scaleNum_toReal hr0v hqR_pos (commonDenom_dvd hr_all (by simp))]
    dsimp only [r0]; rw [qDiv2_toReal (qSub_valid hbox.2.1 hbox.1), qSub_toReal hbox.2.1 hbox.1]
  have hr1_eq : ((scaleNum r1 qR : Int) : ℝ) / (qR : ℝ) = (box.d21.toReal - box.d20.toReal) / 2 := by
    rw [scaleNum_toReal hr1v hqR_pos (commonDenom_dvd hr_all (by simp))]
    dsimp only [r1]; rw [qDiv2_toReal (qSub_valid hbox.2.2.2.1 hbox.2.2.1), qSub_toReal hbox.2.2.2.1 hbox.2.2.1]
  have hr2_eq : ((scaleNum r2 qR : Int) : ℝ) / (qR : ℝ) = (box.d31.toReal - box.d30.toReal) / 2 := by
    rw [scaleNum_toReal hr2v hqR_pos (commonDenom_dvd hr_all (by simp))]
    dsimp only [r2]; rw [qDiv2_toReal (qSub_valid hbox.2.2.2.2.2.1 hbox.2.2.2.2.1),
      qSub_toReal hbox.2.2.2.2.2.1 hbox.2.2.2.2.1]
  -- Apply box3_quad_lower!
  apply box3_quad_lower Qfn H0 H1 H2 hQ0 hQ1 hQ2 hin.1 hin.2.1 hin.2.2.1 hin.2.2.2.1 hin.2.2.2.2.1 hin.2.2.2.2.2
  -- Verify all 8 corners from hchk!
  intro hh hhh dd2 hdd2 dd3 hdd3
  obtain ⟨⟨hc, d2c, d3c⟩, hmem, rfl, rfl, rfl⟩ := exists_boxCorner box hhh hdd2 hdd3
  have hcb := (List.all_eq_true.mp hchk) (hc, d2c, d3c) hmem
  have ⟨hcv1, hcv2, hcv3⟩ := hcorn_v (hc, d2c, d3c) hmem
  let penTerm (dn ri dm0 dm1 dm2 dm3 : Int) : Int :=
    if dn == 0 then 0
    else
      let hNum := hessianDiagNumInt u dF qE (dn * ePl.1) (dn * ePl.2.1) (dn * ePl.2.2.1) (dn * ePl.2.2.2) dm0 dm1 dm2 dm3
      if hNum > 0 then hNum * ri * ri else 0
  let penNum : Int :=
    if dc0 == 0 && dc1 == 0 && dc2 == 0 then 0
    else penTerm dc0 (scaleNum r0 qR) 1 0 0 0 +
         penTerm dc1 (scaleNum r1 qR) 1 1 0 0 +
         penTerm dc2 (scaleNum r2 qR) 1 1 1 0
  have hpen_term : ∀ (dn ri dm0 dm1 dm2 dm3 : Int) (rho : ℝ),
      (ri : ℝ) / (qR : ℝ) = rho →
      (1 / 2 : ℝ) * max ((hInt dn dm0 dm1 dm2 dm3 : ℝ) / (11 * (u.pW : ℝ) * (qE : ℝ) ^ 2 * (dF : ℝ) ^ 2)) 0 * rho ^ 2 =
      (penTerm dn ri dm0 dm1 dm2 dm3 : ℝ) / (denP : ℝ) := by
    intro dn ri dm0 dm1 dm2 dm3 rho hrho
    have hD_pos : (0 : ℝ) < 11 * (u.pW : ℝ) * (qE : ℝ) ^ 2 * (dF : ℝ) ^ 2 := by
      have h1 : (0 : ℝ) < (u.pW : ℝ) := by exact_mod_cast hpW
      have h2 : (0 : ℝ) < (qE : ℝ) := by exact_mod_cast hqE_pos
      have h3 : (0 : ℝ) < (dF : ℝ) := by exact_mod_cast hdF
      positivity
    have hqR_ne : (qR : ℝ) ≠ 0 := by exact_mod_cast hqR_pos.ne'
    dsimp only [penTerm, hInt]
    by_cases hdn : dn == 0
    · simp [hdn]
    · simp only [hdn, Bool.false_eq_true, ↓reduceIte]
      set hNum := hessianDiagNumInt u dF qE (dn * ePl.1) (dn * ePl.2.1) (dn * ePl.2.2.1) (dn * ePl.2.2.2) dm0 dm1 dm2 dm3
      by_cases hpos : hNum > 0
      · have hpos_r : (0 : ℝ) < (hNum : ℝ) := by exact_mod_cast hpos
        simp only [hpos, ↓reduceIte, max_eq_left (div_pos hpos_r hD_pos).le]
        rw [← hrho]; dsimp only [denP]; push_cast
        field_simp [hD_pos.ne', hqR_ne]; ring
      · have hle_r : (hNum : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hpos
        simp only [hpos, ↓reduceIte, Int.cast_zero, zero_div, max_eq_right (div_nonpos_of_nonpos_of_nonneg hle_r hD_pos.le)]
        ring
  have hpen_eq :
      (1 / 2) * max H0 0 * ((box.h1.toReal - box.h0.toReal) / 2) ^ 2 +
      (1 / 2) * max H1 0 * ((box.d21.toReal - box.d20.toReal) / 2) ^ 2 +
      (1 / 2) * max H2 0 * ((box.d31.toReal - box.d30.toReal) / 2) ^ 2 =
      (penNum : ℝ) / (denP : ℝ) := by
    rw [hpen_term dc0 _ 1 0 0 0 _ hr0_eq, hpen_term dc1 _ 1 1 0 0 _ hr1_eq, hpen_term dc2 _ 1 1 1 0 _ hr2_eq]
    dsimp only [penNum]
    by_cases h0 : (dc0 == 0 && dc1 == 0 && dc2 == 0) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at h0
      rcases h0 with ⟨⟨rfl, rfl⟩, rfl⟩
      simp [penTerm]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]; push_cast; ring
  -- Evaluate Qfn at the corner via evalDual4NumInt_sound!
  let cv := if isSat then qCmax else sliceLinQ idx hc d2c d3c
  have hcv_v : cv.Valid := hcList_v cv (List.mem_map.mpr ⟨(hc, d2c, d3c), hmem, rfl⟩)
  have hcv_real : cv.toReal = if isSat then 11 / 25 else sliceLinReal idx hc.toReal d2c.toReal d3c.toReal := by
    cases isSat
    · exact sliceLinQ_toReal idx hcv1 hcv2 hcv3
    · exact qCmax_toReal
  let ck := scaleNum cv qC
  have hck_real : (ck : ℝ) / (qC : ℝ) = cv.toReal :=
    scaleNum_toReal hcv_v hqC_pos (commonDenom_dvd hcList_v (List.mem_map.mpr ⟨(hc, d2c, d3c), hmem, rfl⟩))
  let rem := qC - ck
  let pPl := placeSlice4 idx (ck * qT) (rem * tb0) (rem * tb1) (rem * tb2)
  let mq := muOfGapQ hc d2c d3c
  have hmq_v := muOfGapQ_valid hcv1 hcv2 hcv3
  have hmq_mem : ∀ x ∈ [mq.1, mq.2.1, mq.2.2.1, mq.2.2.2], x ∈ uFlat := fun x hx =>
    List.mem_flatMap.mpr ⟨mq, List.mem_map.mpr ⟨(hc, d2c, d3c), hmem, rfl⟩, hx⟩
  have hu0_eq : ((scaleNum mq.1 qU : Int) : ℝ) / (qU : ℝ) = mq.1.toReal :=
    scaleNum_toReal hmq_v.1 hqU_pos (commonDenom_dvd huFlat_v (hmq_mem mq.1 (by simp)))
  have hu1_eq : ((scaleNum mq.2.1 qU : Int) : ℝ) / (qU : ℝ) = mq.2.1.toReal :=
    scaleNum_toReal hmq_v.2.1 hqU_pos (commonDenom_dvd huFlat_v (hmq_mem mq.2.1 (by simp)))
  have hu2_eq : ((scaleNum mq.2.2.1 qU : Int) : ℝ) / (qU : ℝ) = mq.2.2.1.toReal :=
    scaleNum_toReal hmq_v.2.2.1 hqU_pos (commonDenom_dvd huFlat_v (hmq_mem mq.2.2.1 (by simp)))
  have hu3_eq : ((scaleNum mq.2.2.2 qU : Int) : ℝ) / (qU : ℝ) = mq.2.2.2.toReal :=
    scaleNum_toReal hmq_v.2.2.2 hqU_pos (commonDenom_dvd huFlat_v (hmq_mem mq.2.2.2 (by simp)))
  let qVal := evalDual4NumInt u dF qP qU pPl.1 pPl.2.1 pPl.2.2.1 pPl.2.2.2
    (scaleNum mq.1 qU) (scaleNum mq.2.1 qU) (scaleNum mq.2.2.1 qU) (scaleNum mq.2.2.2 qU)
  have hQ_eq : (qVal : ℝ) / (denQ : ℝ) = Qfn hc.toReal d2c.toReal d3c.toReal := by
    have hsound := evalDual4NumInt_sound hu hqP_pos hqU_pos pPl.1 pPl.2.1 pPl.2.2.1 pPl.2.2.2
      (scaleNum mq.1 qU) (scaleNum mq.2.1 qU) (scaleNum mq.2.2.1 qU) (scaleNum mq.2.2.2 qU)
    have hden_eq : (denQ : ℝ) = 22 * (u.pW : ℝ) * (qP : ℝ) ^ 2 * (dF : ℝ) ^ 2 * (qU : ℝ) := by
      dsimp only [denQ]; push_cast; ring
    rw [hden_eq]; dsimp only [qVal]; rw [hsound]
    dsimp only [Qfn]
    have hmu_eq : ![(scaleNum mq.1 qU : ℝ) / (qU : ℝ), (scaleNum mq.2.1 qU : ℝ) / (qU : ℝ),
        (scaleNum mq.2.2.1 qU : ℝ) / (qU : ℝ), (scaleNum mq.2.2.2 qU : ℝ) / (qU : ℝ)] =
        muOfGaps hc.toReal d2c.toReal d3c.toReal := by
      rw [hu0_eq, hu1_eq, hu2_eq, hu3_eq]; exact muOfGapQ_toReal hcv1 hcv2 hcv3
    have hp_eq : ![(pPl.1 : ℝ) / (qP : ℝ), (pPl.2.1 : ℝ) / (qP : ℝ),
        (pPl.2.2.1 : ℝ) / (qP : ℝ), (pPl.2.2.2 : ℝ) / (qP : ℝ)] =
        slicePoint idx (if isSat then 11 / 25 else sliceLinReal idx hc.toReal d2c.toReal d3c.toReal)
          v.x0.toReal v.x1.toReal v.x2.toReal := by
      have hqC_ne : (qC : ℝ) ≠ 0 := by exact_mod_cast hqC_pos.ne'
      have hqT_ne : (qT : ℝ) ≠ 0 := by exact_mod_cast hqT_pos.ne'
      rw [← hcv_real, ← hck_real]
      dsimp only [pPl]
      have hcase : ∀ (k j : Fin 4) (cI rI : Int), rI = qC - cI →
          ![((placeSlice4 k (cI * qT) (rI * tb0) (rI * tb1) (rI * tb2)).1 : ℝ) / (qP : ℝ),
            ((placeSlice4 k (cI * qT) (rI * tb0) (rI * tb1) (rI * tb2)).2.1 : ℝ) / (qP : ℝ),
            ((placeSlice4 k (cI * qT) (rI * tb0) (rI * tb1) (rI * tb2)).2.2.1 : ℝ) / (qP : ℝ),
            ((placeSlice4 k (cI * qT) (rI * tb0) (rI * tb1) (rI * tb2)).2.2.2 : ℝ) / (qP : ℝ)] j =
          slicePoint k ((cI : ℝ) / (qC : ℝ)) v.x0.toReal v.x1.toReal v.x2.toReal j := by
        intro k j cI rI hrI; subst hrI
        match k, j with
        | 0, 0 => simp [placeSlice4_0, slicePoint, qP]; field_simp [hqC_ne, hqT_ne]
        | 1, 1 => simp [placeSlice4_1, slicePoint, qP]; field_simp [hqC_ne, hqT_ne]
        | 2, 2 => simp [placeSlice4_2, slicePoint, qP]; field_simp [hqC_ne, hqT_ne]
        | 3, 3 => simp [placeSlice4_3, slicePoint, qP]; field_simp [hqC_ne, hqT_ne]
        | 0, 1 => simp [placeSlice4_0, slicePoint, qP]; rw [← htb0]; field_simp [hqC_ne, hqT_ne]
        | 1, 0 => simp [placeSlice4_1, slicePoint, qP]; rw [← htb0]; field_simp [hqC_ne, hqT_ne]
        | 2, 0 => simp [placeSlice4_2, slicePoint, qP]; rw [← htb0]; field_simp [hqC_ne, hqT_ne]
        | 3, 0 => simp [placeSlice4_3, slicePoint, qP]; rw [← htb0]; field_simp [hqC_ne, hqT_ne]
        | 0, 2 => simp [placeSlice4_0, slicePoint, qP]; rw [← htb1]; field_simp [hqC_ne, hqT_ne]
        | 1, 2 => simp [placeSlice4_1, slicePoint, qP]; rw [← htb1]; field_simp [hqC_ne, hqT_ne]
        | 2, 1 => simp [placeSlice4_2, slicePoint, qP]; rw [← htb1]; field_simp [hqC_ne, hqT_ne]
        | 3, 1 => simp [placeSlice4_3, slicePoint, qP]; rw [← htb1]; field_simp [hqC_ne, hqT_ne]
        | 0, 3 => simp [placeSlice4_0, slicePoint, qP]; rw [← htb2]; field_simp [hqC_ne, hqT_ne]
        | 1, 3 => simp [placeSlice4_1, slicePoint, qP]; rw [← htb2]; field_simp [hqC_ne, hqT_ne]
        | 2, 3 => simp [placeSlice4_2, slicePoint, qP]; rw [← htb2]; field_simp [hqC_ne, hqT_ne]
        | 3, 2 => simp [placeSlice4_3, slicePoint, qP]; rw [← htb2]; field_simp [hqC_ne, hqT_ne]
      ext i; exact hcase idx i ck rem rfl
    rw [hmu_eq, hp_eq]
  -- Finish the rational inequality from hcb!
  have hgoal_lhs :
      (3 / 32 : ℝ) + (1 / 2) * max H0 0 * ((box.h1.toReal - box.h0.toReal) / 2) ^ 2 +
        (1 / 2) * max H1 0 * ((box.d21.toReal - box.d20.toReal) / 2) ^ 2 +
        (1 / 2) * max H2 0 * ((box.d31.toReal - box.d30.toReal) / 2) ^ 2 =
      3 / 32 + (penNum : ℝ) / (denP : ℝ) := by linarith only [hpen_eq]
  rw [hgoal_lhs, ← hQ_eq]
  have hcb' : (if penNum == 0 then decide (3 * denQ ≤ 32 * qVal)
      else decide (3 * denQ * denP ≤ 32 * (qVal * denP - penNum * denQ))) = true := hcb
  by_cases hpen0 : penNum = 0
  · have hpen0b : (penNum == 0) = true := beq_iff_eq.mpr hpen0
    simp only [hpen0b, ↓reduceIte] at hcb'
    have hq_ineq : (3 : ℝ) * (denQ : ℝ) ≤ 32 * (qVal : ℝ) := by
      exact_mod_cast of_decide_eq_true hcb'
    rw [hpen0, Int.cast_zero, zero_div, add_zero, div_le_div_iff₀ (by norm_num) hdenQ_pos]
    linarith only [hq_ineq]
  · have hpen0b : (penNum == 0) = false := beq_false_of_ne hpen0
    simp only [hpen0b, Bool.false_eq_true, ↓reduceIte] at hcb'
    have hq_ineq : (3 : ℝ) * (denQ : ℝ) * (denP : ℝ) ≤
        32 * ((qVal : ℝ) * (denP : ℝ) - (penNum : ℝ) * (denQ : ℝ)) := by
      exact_mod_cast of_decide_eq_true hcb'
    rw [← le_sub_iff_add_le, div_sub_div _ _ hdenQ_pos.ne' hdenP_pos.ne',
      div_le_div_iff₀ (by norm_num) (mul_pos hdenQ_pos hdenP_pos)]
    linarith only [hq_ineq]

/-- Soundness of `verifySliceDual` (including pure-linear, pure-saturated, and straddling modes!). -/
theorem verifySliceDual_sound {idx : Fin 4} {T : Tri3Q} (hT : T.Valid) {box : Box3Q} (hbox : box.Valid)
    {d : Dual4Int} {dLam dF : Int} (hchk : verifySliceDual idx T box d dLam dF = true)
    {h d2 d3 t0 t1 t2 : ℝ} (hinB : InBox3Q box h d2 d3) (hinT : InTri3Q T t0 t1 t2)
    {M : Fin 4 → Fin 4 → ℝ} (hg : UnitGap M) :
    (3 / 32 : ℝ) ≤ Phi4 (muOfGaps h d2 d3)
      (slicePoint idx (sliceClampReal idx h d2 d3) t0 t1 t2) M := by
  unfold verifySliceDual at hchk
  cases hu : unpackDual4Int d dLam dF with
  | none => simp [hu] at hchk
  | some u =>
    rw [hu] at hchk; dsimp only at hchk
    obtain ⟨_, _, _, hlam, hFoff, hFrow, _, _⟩ := unpackDual4Int_sound hu
    have hts := inTri3Q_simplex hT hinT
    have hh0 : 0 ≤ h := le_trans hbox.2.2.2.2.2.2.1 hinB.1
    have hd20 : 0 ≤ d2 := le_trans hbox.2.2.2.2.2.2.2.2.1 hinB.2.2.1
    have hd30 : 0 ≤ d3 := le_trans hbox.2.2.2.2.2.2.2.2.2.2.1 hinB.2.2.2.2.1
    have hpS := (slicePoint_inS1Adapt idx hh0 hd20 hd30 hts.1 hts.2.1 hts.2.2.1 hts.2.2.2).1
    refine le_trans ?_ (primal_dual_sound hpS hg hlam hFoff hFrow)
    -- Helper: lift a verified linear/sat mode to InTri3Q via dualLB4_ge_of_inConv
    have hlift : ∀ (isSat : Bool) (dc0 dc1 dc2 dcDen : Int),
        ((isSat = true ∧ dc0 = 0 ∧ dc1 = 0 ∧ dc2 = 0 ∧ dcDen = 1) ∨
         (isSat = false ∧ idx = 0 ∧ dc0 = 0 ∧ dc1 = 22 ∧ dc2 = 11 ∧ dcDen = 50) ∨
         (isSat = false ∧ idx ≠ 0 ∧ dc0 = 26 ∧ dc1 = 26 ∧ dc2 = 13 ∧ dcDen = 50)) →
        verifySliceLinear idx dc0 dc1 dc2 dcDen isSat T box u dF = true →
        (if isSat then 11 / 25 else sliceLinReal idx h d2 d3) = sliceClampReal idx h d2 d3 →
        (3 / 32 : ℝ) ≤ dualLB4 (lamOfDual d dLam) (FOfDual u dF) (muOfGaps h d2 d3)
          (slicePoint idx (sliceClampReal idx h d2 d3) t0 t1 t2) := by
      intro isSat dc0 dc1 dc2 dcDen hdc hlin hceq
      rw [← hceq]
      simp only [verifySliceLinear, Bool.and_eq_true] at hlin
      obtain ⟨w0, w1, w2, hw0, hw1, hw2, hws, ht0, ht1, ht2⟩ := hinT
      let c := if isSat then (11 / 25 : ℝ) else sliceLinReal idx h d2 d3
      let V : Fin 3 → Fin 4 → ℝ :=
        ![slicePoint idx c T.v0.x0.toReal T.v0.x1.toReal T.v0.x2.toReal,
          slicePoint idx c T.v1.x0.toReal T.v1.x1.toReal T.v1.x2.toReal,
          slicePoint idx c T.v2.x0.toReal T.v2.x1.toReal T.v2.x2.toReal]
      have hconv : InConv V (slicePoint idx c t0 t1 t2) := by
        refine ⟨![w0, w1, w2], fun k => by match k with | 0 => exact hw0 | 1 => exact hw1 | 2 => exact hw2,
          by simp [Fin.sum_univ_three, hws], fun j => ?_⟩
        simp only [Fin.sum_univ_three, V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        match idx, j with
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 =>
          simp only [slicePoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          linear_combination -c * hws
        | 0, 1 | 1, 0 | 2, 0 | 3, 0 =>
          simp only [slicePoint, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [ht0]; ring
        | 0, 2 | 1, 2 | 2, 1 | 3, 1 =>
          simp only [slicePoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]; rw [ht1]; ring
        | 0, 3 | 1, 3 | 2, 3 | 3, 2 =>
          simp only [slicePoint, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons]; rw [ht2]; ring
      refine dualLB4_ge_of_inConv hlam.1 hconv fun k => ?_
      match k with
      | 0 => exact verifySliceLinearVert_sound hdc hT.1 hbox hu hlin.1.1 hinB
      | 1 => exact verifySliceLinearVert_sound hdc hT.2.1 hbox hu hlin.1.2 hinB
      | 2 => exact verifySliceLinearVert_sound hdc hT.2.2 hbox hu hlin.2 hinB
    -- Monotonicity of sliceLinReal on box
    have hc_lo : (sliceLinQ idx box.h0 box.d20 box.d30).toReal ≤ sliceLinReal idx h d2 d3 := by
      rw [sliceLinQ_toReal idx hbox.1 hbox.2.2.1 hbox.2.2.2.2.1]
      unfold sliceLinReal c1LinReal aLinReal
      split_ifs <;> linarith [hinB.1, hinB.2.2.1, hinB.2.2.2.2.1]
    have hc_hi : sliceLinReal idx h d2 d3 ≤ (sliceLinQ idx box.h1 box.d21 box.d31).toReal := by
      rw [sliceLinQ_toReal idx hbox.2.1 hbox.2.2.2.1 hbox.2.2.2.2.2.1]
      unfold sliceLinReal c1LinReal aLinReal
      split_ifs <;> linarith [hinB.2.1, hinB.2.2.2.1, hinB.2.2.2.2.2]
    have hclamp_eq : sliceClampReal idx h d2 d3 = min (sliceLinReal idx h d2 d3) (11 / 25) := by
      unfold sliceClampReal sliceLinReal c1Of aOf c1LinReal aLinReal
      split_ifs
      · rfl
      · rfl
    have hcLo_v := sliceLinQ_valid idx hbox.1 hbox.2.2.1 hbox.2.2.2.2.1
    have hcHi_v := sliceLinQ_valid idx hbox.2.1 hbox.2.2.2.1 hbox.2.2.2.2.2.1
    have hcm_v := qConst_valid.2.2.2.2.2.2.2.2.2.2.2.2.1
    split at hchk
    · rename_i hhi
      have hhi_r : sliceLinReal idx h d2 d3 ≤ 11 / 25 := by
        have := (qLe_iff hcHi_v hcm_v).mp hhi; rw [qCmax_toReal] at this; linarith
      by_cases h0 : idx = 0
      · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at hchk
        exact hlift false 0 22 11 50 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)) hchk
          (by rw [hclamp_eq, min_eq_left hhi_r]; rfl)
      · have hne : (idx == 0) = false := beq_false_of_ne h0
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hchk
        exact hlift false 26 26 13 50 (Or.inr (Or.inr ⟨rfl, h0, rfl, rfl, rfl, rfl⟩)) hchk
          (by rw [hclamp_eq, min_eq_left hhi_r]; rfl)
    · split at hchk
      · rename_i hlo
        have hlo_r : 11 / 25 ≤ sliceLinReal idx h d2 d3 := by
          have := (qLe_iff hcm_v hcLo_v).mp hlo; rw [qCmax_toReal] at this; linarith
        exact hlift true 0 0 0 1 (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) hchk
          (by rw [hclamp_eq, min_eq_right hlo_r]; rfl)
      · simp only [Bool.and_eq_true] at hchk
        by_cases hcmp : sliceLinReal idx h d2 d3 ≤ 11 / 25
        · by_cases h0 : idx = 0
          · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at hchk
            exact hlift false 0 22 11 50 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)) hchk.1.2
              (by rw [hclamp_eq, min_eq_left hcmp]; rfl)
          · have hne : (idx == 0) = false := beq_false_of_ne h0
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at hchk
            exact hlift false 26 26 13 50 (Or.inr (Or.inr ⟨rfl, h0, rfl, rfl, rfl, rfl⟩)) hchk.1.2
              (by rw [hclamp_eq, min_eq_left hcmp]; rfl)
        · exact hlift true 0 0 0 1 (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) hchk.2
            (by rw [hclamp_eq, min_eq_right (le_of_not_ge hcmp)]; rfl)

set_option maxHeartbeats 400000 in
/-- Soundness of `checkSliceCenter` via `part4_giant_origin_center_ball`! -/
theorem checkSliceCenter_sound {idx : Fin 4} {T : Tri3Q} (hT : T.Valid) {box : Box3Q} (hbox : box.Valid)
    (hchk : checkSliceCenter idx T box = true)
    {h d2 d3 t0 t1 t2 : ℝ} (hinB : InBox3Q box h d2 d3) (hinT : InTri3Q T t0 t1 t2)
    {M : Fin 4 → Fin 4 → ℝ} (hg : UnitGap M) :
    (3 / 32 : ℝ) ≤ Phi4 (muOfGaps h d2 d3)
      (slicePoint idx (sliceClampReal idx h d2 d3) t0 t1 t2) M := by
  unfold checkSliceCenter at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hrad, hclo⟩, hchi⟩, hr0l⟩, hr1l⟩, hr2l⟩, hr0h⟩, hr1h⟩, hr2h⟩ := hchk
  have hh0 : 0 ≤ h := le_trans hbox.2.2.2.2.2.2.1 hinB.1
  have hd20 : 0 ≤ d2 := le_trans hbox.2.2.2.2.2.2.2.2.1 hinB.2.2.1
  have hd30 : 0 ≤ d3 := le_trans hbox.2.2.2.2.2.2.2.2.2.2.1 hinB.2.2.2.2.1
  have hts := inTri3Q_simplex hT hinT
  have hrad_r : h + 2 * d2 + 3 * d3 ≤ 9 / 25 := by
    have h1 := (qLe_iff (boxRadQ_valid hbox) qConst_valid.2.2.2.2.2.2.2.2.2.1).mp hrad
    rw [boxRadQ_toReal hbox, qCenterR_toReal] at h1
    linarith [hinB.2.1, hinB.2.2.2.1, hinB.2.2.2.2.2]
  have hS1 := slicePoint_inS1Adapt idx hh0 hd20 hd30 hts.1 hts.2.1 hts.2.2.1 hts.2.2.2
  refine part4_giant_origin_center_ball hh0 hd20 hd30 hrad_r hS1 ?_ hg
  -- Verify ‖p - 1/4‖_∞ ≤ 9/100 using monotonicity of c ∈ [cLo, cHi] and convexity over T
  let cLo := sliceClampQ idx box.h0 box.d20 box.d30
  let cHi := sliceClampQ idx box.h1 box.d21 box.d31
  have hcLo_v := sliceClampQ_valid idx hbox.1 hbox.2.2.1 hbox.2.2.2.2.1
  have hcHi_v := sliceClampQ_valid idx hbox.2.1 hbox.2.2.2.1 hbox.2.2.2.2.2.1
  have hc_lo : cLo.toReal ≤ sliceClampReal idx h d2 d3 := by
    rw [sliceClampQ_toReal idx hbox.1 hbox.2.2.1 hbox.2.2.2.2.1]
    unfold sliceClampReal c1Of aOf; split_ifs <;>
      exact min_le_min (by linarith [hinB.1, hinB.2.2.1, hinB.2.2.2.2.1]) le_rfl
  have hc_hi : sliceClampReal idx h d2 d3 ≤ cHi.toReal := by
    rw [sliceClampQ_toReal idx hbox.2.1 hbox.2.2.2.1 hbox.2.2.2.2.2.1]
    unfold sliceClampReal c1Of aOf; split_ifs <;>
      exact min_le_min (by linarith [hinB.2.1, hinB.2.2.2.1, hinB.2.2.2.2.2]) le_rfl
  have hqQ := qConst_valid.2.2.1; have hqP := qConst_valid.2.2.2.2.2.2.2.1
  have hcLo_abs : |cLo.toReal - 1 / 4| ≤ 9 / 100 := by
    have := (qLe_iff (qAbs_valid (qSub_valid hcLo_v hqQ)) hqP).mp hclo
    rwa [qAbs_toReal (qSub_valid hcLo_v hqQ), qSub_toReal hcLo_v hqQ, qQuarter_toReal, qCenterP_toReal] at this
  have hcHi_abs : |cHi.toReal - 1 / 4| ≤ 9 / 100 := by
    have := (qLe_iff (qAbs_valid (qSub_valid hcHi_v hqQ)) hqP).mp hchi
    rwa [qAbs_toReal (qSub_valid hcHi_v hqQ), qSub_toReal hcHi_v hqQ, qQuarter_toReal, qCenterP_toReal] at this
  have hrem_bd : ∀ {cv : Q} (hcv : cv.Valid) {v : Vec3Q} (hv : v.Valid),
      ((qLe (qAbs (qSub (qMul (qSub qOne cv) v.x0) qQuarter)) qCenterP = true ∧
        qLe (qAbs (qSub (qMul (qSub qOne cv) v.x1) qQuarter)) qCenterP = true) ∧
       qLe (qAbs (qSub (qMul (qSub qOne cv) v.x2) qQuarter)) qCenterP = true) →
      |(1 - cv.toReal) * v.x0.toReal - 1 / 4| ≤ 9 / 100 ∧
      |(1 - cv.toReal) * v.x1.toReal - 1 / 4| ≤ 9 / 100 ∧
      |(1 - cv.toReal) * v.x2.toReal - 1 / 4| ≤ 9 / 100 := by
    intro cv hcv v hv hok
    have hr := qSub_valid qConst_valid.2.1 hcv
    have hrr : (qSub qOne cv).toReal = 1 - cv.toReal := by rw [qSub_toReal qConst_valid.2.1 hcv, qOne_toReal]
    refine ⟨?_, ?_, ?_⟩
    · have h1 := (qLe_iff (qAbs_valid (qSub_valid (qMul_valid hr hv.1) hqQ)) hqP).mp hok.1.1
      rwa [qAbs_toReal (qSub_valid (qMul_valid hr hv.1) hqQ), qSub_toReal (qMul_valid hr hv.1) hqQ,
        qMul_toReal hr hv.1, hrr, qQuarter_toReal, qCenterP_toReal] at h1
    · have h1 := (qLe_iff (qAbs_valid (qSub_valid (qMul_valid hr hv.2.1) hqQ)) hqP).mp hok.1.2
      rwa [qAbs_toReal (qSub_valid (qMul_valid hr hv.2.1) hqQ), qSub_toReal (qMul_valid hr hv.2.1) hqQ,
        qMul_toReal hr hv.2.1, hrr, qQuarter_toReal, qCenterP_toReal] at h1
    · have h1 := (qLe_iff (qAbs_valid (qSub_valid (qMul_valid hr hv.2.2.1) hqQ)) hqP).mp hok.2
      rwa [qAbs_toReal (qSub_valid (qMul_valid hr hv.2.2.1) hqQ), qSub_toReal (qMul_valid hr hv.2.2.1) hqQ,
        qMul_toReal hr hv.2.2.1, hrr, qQuarter_toReal, qCenterP_toReal] at h1
  have b0l := hrem_bd hcLo_v hT.1 hr0l; have b1l := hrem_bd hcLo_v hT.2.1 hr1l; have b2l := hrem_bd hcLo_v hT.2.2 hr2l
  have b0h := hrem_bd hcHi_v hT.1 hr0h; have b1h := hrem_bd hcHi_v hT.2.1 hr1h; have b2h := hrem_bd hcHi_v hT.2.2 hr2h
  obtain ⟨w0, w1, w2, hw0, hw1, hw2, hws, ht0, ht1, ht2⟩ := hinT
  have hconv_abs : ∀ {x0 x1 x2 : ℝ},
      |(1 - cLo.toReal) * x0 - 1 / 4| ≤ 9 / 100 → |(1 - cLo.toReal) * x1 - 1 / 4| ≤ 9 / 100 →
      |(1 - cLo.toReal) * x2 - 1 / 4| ≤ 9 / 100 →
      |(1 - cHi.toReal) * x0 - 1 / 4| ≤ 9 / 100 → |(1 - cHi.toReal) * x1 - 1 / 4| ≤ 9 / 100 →
      |(1 - cHi.toReal) * x2 - 1 / 4| ≤ 9 / 100 →
      0 ≤ w0 * x0 + w1 * x1 + w2 * x2 →
      |(1 - sliceClampReal idx h d2 d3) * (w0 * x0 + w1 * x1 + w2 * x2) - 1 / 4| ≤ 9 / 100 := by
    intro x0 x1 x2 a0 a1 a2 c0 c1 c2 hx_nn
    have hlo_comb : |(1 - cLo.toReal) * (w0 * x0 + w1 * x1 + w2 * x2) - 1 / 4| ≤ 9 / 100 := by
      rw [abs_le] at a0 a1 a2 ⊢
      have hrew : (1 - cLo.toReal) * (w0 * x0 + w1 * x1 + w2 * x2) - 1 / 4 =
          w0 * ((1 - cLo.toReal) * x0 - 1 / 4) + w1 * ((1 - cLo.toReal) * x1 - 1 / 4) +
          w2 * ((1 - cLo.toReal) * x2 - 1 / 4) := by linear_combination (1 / 4 : ℝ) * hws
      have m0l := mul_le_mul_of_nonneg_left a0.1 hw0; have m0u := mul_le_mul_of_nonneg_left a0.2 hw0
      have m1l := mul_le_mul_of_nonneg_left a1.1 hw1; have m1u := mul_le_mul_of_nonneg_left a1.2 hw1
      have m2l := mul_le_mul_of_nonneg_left a2.1 hw2; have m2u := mul_le_mul_of_nonneg_left a2.2 hw2
      rw [hrew]; constructor <;> linarith only [hws, m0l, m0u, m1l, m1u, m2l, m2u]
    have hhi_comb : |(1 - cHi.toReal) * (w0 * x0 + w1 * x1 + w2 * x2) - 1 / 4| ≤ 9 / 100 := by
      rw [abs_le] at c0 c1 c2 ⊢
      have hrew : (1 - cHi.toReal) * (w0 * x0 + w1 * x1 + w2 * x2) - 1 / 4 =
          w0 * ((1 - cHi.toReal) * x0 - 1 / 4) + w1 * ((1 - cHi.toReal) * x1 - 1 / 4) +
          w2 * ((1 - cHi.toReal) * x2 - 1 / 4) := by linear_combination (1 / 4 : ℝ) * hws
      have m0l := mul_le_mul_of_nonneg_left c0.1 hw0; have m0u := mul_le_mul_of_nonneg_left c0.2 hw0
      have m1l := mul_le_mul_of_nonneg_left c1.1 hw1; have m1u := mul_le_mul_of_nonneg_left c1.2 hw1
      have m2l := mul_le_mul_of_nonneg_left c2.1 hw2; have m2u := mul_le_mul_of_nonneg_left c2.2 hw2
      rw [hrew]; constructor <;> linarith only [hws, m0l, m0u, m1l, m1u, m2l, m2u]
    rw [abs_le] at hlo_comb hhi_comb ⊢
    have h1 := mul_le_mul_of_nonneg_right (show 1 - cHi.toReal ≤ 1 - sliceClampReal idx h d2 d3 by linarith only [hc_hi]) hx_nn
    have h2 := mul_le_mul_of_nonneg_right (show 1 - sliceClampReal idx h d2 d3 ≤ 1 - cLo.toReal by linarith only [hc_lo]) hx_nn
    constructor <;> linarith only [hlo_comb.1, hlo_comb.2, hhi_comb.1, hhi_comb.2, h1, h2]
  have hgoal_c : |sliceClampReal idx h d2 d3 - 1 / 4| ≤ 9 / 100 := by
    rw [abs_le] at hcLo_abs hcHi_abs ⊢
    constructor <;> linarith only [hcLo_abs.1, hcLo_abs.2, hcHi_abs.1, hcHi_abs.2, hc_lo, hc_hi]
  have hgoal_t0 : |(1 - sliceClampReal idx h d2 d3) * t0 - 1 / 4| ≤ 9 / 100 := by
    rw [ht0]; exact hconv_abs b0l.1 b1l.1 b2l.1 b0h.1 b1h.1 b2h.1 (by rw [← ht0]; exact hts.1)
  have hgoal_t1 : |(1 - sliceClampReal idx h d2 d3) * t1 - 1 / 4| ≤ 9 / 100 := by
    rw [ht1]; exact hconv_abs b0l.2.1 b1l.2.1 b2l.2.1 b0h.2.1 b1h.2.1 b2h.2.1 (by rw [← ht1]; exact hts.2.1)
  have hgoal_t2 : |(1 - sliceClampReal idx h d2 d3) * t2 - 1 / 4| ≤ 9 / 100 := by
    rw [ht2]; exact hconv_abs b0l.2.2 b1l.2.2 b2l.2.2 b0h.2.2 b1h.2.2 b2h.2.2 (by rw [← ht2]; exact hts.2.2.1)
  intro j
  have hcase : ∀ (k : Fin 4) (c : ℝ),
      |c - 1 / 4| ≤ 9 / 100 →
      |(1 - c) * t0 - 1 / 4| ≤ 9 / 100 →
      |(1 - c) * t1 - 1 / 4| ≤ 9 / 100 →
      |(1 - c) * t2 - 1 / 4| ≤ 9 / 100 →
      |slicePoint k c t0 t1 t2 j - 1 / 4| ≤ 9 / 100 := by
    intro k c hc h0 h1 h2
    match k, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact hc
    | 0, 1 | 1, 0 | 2, 0 | 3, 0 => exact h0
    | 0, 2 | 1, 2 | 2, 1 | 3, 1 => exact h1
    | 0, 3 | 1, 3 | 2, 3 | 3, 2 => exact h2
  exact hcase idx (sliceClampReal idx h d2 d3) hgoal_c hgoal_t0 hgoal_t1 hgoal_t2

/-- Soundness of `checkSliceCorner` via `part5_all_12_corner_balls`! -/
theorem checkSliceCorner_sound {idx : Fin 4} {T : Tri3Q} (hT : T.Valid) {box : Box3Q} (hbox : box.Valid)
    (hchk : checkSliceCorner idx T box = true)
    {h d2 d3 t0 t1 t2 : ℝ} (hinB : InBox3Q box h d2 d3) (hinT : InTri3Q T t0 t1 t2)
    {M : Fin 4 → Fin 4 → ℝ} (hg : UnitGap M) :
    (3 / 32 : ℝ) ≤ Phi4 (muOfGaps h d2 d3)
      (slicePoint idx (sliceClampReal idx h d2 d3) t0 t1 t2) M := by
  unfold checkSliceCorner at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
  obtain ⟨⟨⟨hh1, hd21⟩, hd31⟩, hpair⟩ := hchk
  have hh0 : 0 ≤ h := le_trans hbox.2.2.2.2.2.2.1 hinB.1
  have hd20 : 0 ≤ d2 := le_trans hbox.2.2.2.2.2.2.2.2.1 hinB.2.2.1
  have hd30 : 0 ≤ d3 := le_trans hbox.2.2.2.2.2.2.2.2.2.2.1 hinB.2.2.2.2.1
  have hh1_r : h ≤ 1 / 5 := by
    have := (qLe_iff hbox.2.1 qConst_valid.2.2.2.2.1).mp hh1
    rw [qFifth_toReal] at this; linarith [hinB.2.1]
  have hd21_r : d2 ≤ 1 / 20 := by
    have := (qLe_iff hbox.2.2.2.1 qConst_valid.2.2.2.2.2.2.1).mp hd21
    rw [qTwentieth_toReal] at this; linarith [hinB.2.2.2.1]
  have hd31_r : d3 ≤ 1 / 10 := by
    have := (qLe_iff hbox.2.2.2.2.2.1 qConst_valid.2.2.2.2.2.1).mp hd31
    rw [qTenth_toReal] at this; linarith [hinB.2.2.2.2.2]
  have hts := inTri3Q_simplex hT hinT
  have hpS := (slicePoint_inS1Adapt idx hh0 hd20 hd30 hts.1 hts.2.1 hts.2.2.1 hts.2.2.2).1
  let cLo := sliceClampQ idx box.h0 box.d20 box.d30
  have hcLo_v := sliceClampQ_valid idx hbox.1 hbox.2.2.1 hbox.2.2.2.2.1
  have hrem_v := qSub_valid qConst_valid.2.1 hcLo_v
  have hrem_eq : (qSub qOne cLo).toReal = 1 - cLo.toReal := by
    rw [qSub_toReal qConst_valid.2.1 hcLo_v, qOne_toReal]
  have hc_lo : cLo.toReal ≤ sliceClampReal idx h d2 d3 := by
    rw [sliceClampQ_toReal idx hbox.1 hbox.2.2.1 hbox.2.2.2.2.1]
    unfold sliceClampReal c1Of aOf; split_ifs <;>
      exact min_le_min (by linarith [hinB.1, hinB.2.2.1, hinB.2.2.2.2.1]) le_rfl
  obtain ⟨w0, w1, w2, hw0, hw1, hw2, hws, ht0, ht1, ht2⟩ := hinT
  have hcoord_le : ∀ {a0 a1 a2 : Q} (ha0 : a0.Valid) (ha1 : a1.Valid) (ha2 : a2.Valid)
      {x : ℝ}, x = w0 * a0.toReal + w1 * a1.toReal + w2 * a2.toReal → 0 ≤ x →
      qLe (qMul a0 (qSub qOne cLo)) qTwentieth = true →
      qLe (qMul a1 (qSub qOne cLo)) qTwentieth = true →
      qLe (qMul a2 (qSub qOne cLo)) qTwentieth = true →
      (1 - sliceClampReal idx h d2 d3) * x ≤ 1 / 20 := by
    intro a0 a1 a2 ha0 ha1 ha2 x hx hx0 h0 h1 h2
    have g0 := (qLe_iff (qMul_valid ha0 hrem_v) qConst_valid.2.2.2.2.2.2.1).mp h0
    have g1 := (qLe_iff (qMul_valid ha1 hrem_v) qConst_valid.2.2.2.2.2.2.1).mp h1
    have g2 := (qLe_iff (qMul_valid ha2 hrem_v) qConst_valid.2.2.2.2.2.2.1).mp h2
    rw [qMul_toReal ha0 hrem_v, hrem_eq, qTwentieth_toReal] at g0
    rw [qMul_toReal ha1 hrem_v, hrem_eq, qTwentieth_toReal] at g1
    rw [qMul_toReal ha2 hrem_v, hrem_eq, qTwentieth_toReal] at g2
    have hcomb : (1 - cLo.toReal) * x ≤ 1 / 20 := by
      rw [hx]
      nlinarith [mul_le_mul_of_nonneg_left g0 hw0, mul_le_mul_of_nonneg_left g1 hw1,
        mul_le_mul_of_nonneg_left g2 hw2]
    nlinarith [mul_le_mul_of_nonneg_right (show 1 - sliceClampReal idx h d2 d3 ≤ 1 - cLo.toReal by linarith) hx0]
  have hpi : slicePoint idx (sliceClampReal idx h d2 d3) t0 t1 t2 idx =
      if idx = 0 then c1Of d2 d3 else aOf h d2 d3 := by
    rw [slicePoint_at_idx]; rfl
  -- Pick the corner arm j ≠ idx corresponding to whichever okPair succeeded!
  rcases hpair with (hp12 | hp02) | hp01
  · -- x1 and x2 are ≤ 1/20, so the large non-idx arm is the x0 slot!
    have h1 := hcoord_le hT.1.2.1 hT.2.1.2.1 hT.2.2.2.1 ht1 hts.2.1 hp12.1.1.1.1.1 hp12.1.1.1.2 hp12.1.2
    have h2 := hcoord_le hT.1.2.2.1 hT.2.1.2.2.1 hT.2.2.2.2.1 ht2 hts.2.2.1 hp12.1.1.1.1.2 hp12.1.1.2 hp12.2
    match idx with
    | 0 =>
      refine part5_all_12_corner_balls (i := 0) (j := 1) (by decide) hh0 hh1_r hd20 hd21_r hd30 hd31_r hpS hg hpi ?_
      intro m hm0 hm1; match m with | 0 => exact False.elim (hm0 rfl) | 1 => exact False.elim (hm1 rfl) | 2 => exact h1 | 3 => exact h2
    | 1 =>
      refine part5_all_12_corner_balls (i := 1) (j := 0) (by decide) hh0 hh1_r hd20 hd21_r hd30 hd31_r hpS hg hpi ?_
      intro m hm1 hm0; match m with | 0 => exact False.elim (hm0 rfl) | 1 => exact False.elim (hm1 rfl) | 2 => exact h1 | 3 => exact h2
    | 2 =>
      refine part5_all_12_corner_balls (i := 2) (j := 0) (by decide) hh0 hh1_r hd20 hd21_r hd30 hd31_r hpS hg hpi ?_
      intro m hm2 hm0; match m with | 0 => exact False.elim (hm0 rfl) | 2 => exact False.elim (hm2 rfl) | 1 => exact h1 | 3 => exact h2
    | 3 =>
      refine part5_all_12_corner_balls (i := 3) (j := 0) (by decide) hh0 hh1_r hd20 hd21_r hd30 hd31_r hpS hg hpi ?_
      intro m hm3 hm0; match m with | 0 => exact False.elim (hm0 rfl) | 3 => exact False.elim (hm3 rfl) | 1 => exact h1 | 2 => exact h2
  · -- x0 and x2 are ≤ 1/20, so the large non-idx arm is the x1 slot!
    have h0 := hcoord_le hT.1.1 hT.2.1.1 hT.2.2.1 ht0 hts.1 hp02.1.1.1.1.1 hp02.1.1.1.2 hp02.1.2
    have h2 := hcoord_le hT.1.2.2.1 hT.2.1.2.2.1 hT.2.2.2.2.1 ht2 hts.2.2.1 hp02.1.1.1.1.2 hp02.1.1.2 hp02.2
    match idx with
    | 0 =>
      refine part5_all_12_corner_balls (i := 0) (j := 2) (by decide) hh0 hh1_r hd20 hd21_r hd30 hd31_r hpS hg hpi ?_
      intro m hm0 hm2; match m with | 0 => exact False.elim (hm0 rfl) | 2 => exact False.elim (hm2 rfl) | 1 => exact h0 | 3 => exact h2
    | 1 =>
      refine part5_all_12_corner_balls (i := 1) (j := 2) (by decide) hh0 hh1_r hd20 hd21_r hd30 hd31_r hpS hg hpi ?_
      intro m hm1 hm2; match m with | 1 => exact False.elim (hm1 rfl) | 2 => exact False.elim (hm2 rfl) | 0 => exact h0 | 3 => exact h2
    | 2 =>
      refine part5_all_12_corner_balls (i := 2) (j := 1) (by decide) hh0 hh1_r hd20 hd21_r hd30 hd31_r hpS hg hpi ?_
      intro m hm2 hm1; match m with | 2 => exact False.elim (hm2 rfl) | 1 => exact False.elim (hm1 rfl) | 0 => exact h0 | 3 => exact h2
    | 3 =>
      refine part5_all_12_corner_balls (i := 3) (j := 1) (by decide) hh0 hh1_r hd20 hd21_r hd30 hd31_r hpS hg hpi ?_
      intro m hm3 hm1; match m with | 3 => exact False.elim (hm3 rfl) | 1 => exact False.elim (hm1 rfl) | 0 => exact h0 | 2 => exact h2
  · -- x0 and x1 are ≤ 1/20, so the large non-idx arm is the x2 slot!
    have h0 := hcoord_le hT.1.1 hT.2.1.1 hT.2.2.1 ht0 hts.1 hp01.1.1.1.1.1 hp01.1.1.1.2 hp01.1.2
    have h1 := hcoord_le hT.1.2.1 hT.2.1.2.1 hT.2.2.2.1 ht1 hts.2.1 hp01.1.1.1.1.2 hp01.1.1.2 hp01.2
    match idx with
    | 0 =>
      refine part5_all_12_corner_balls (i := 0) (j := 3) (by decide) hh0 hh1_r hd20 hd21_r hd30 hd31_r hpS hg hpi ?_
      intro m hm0 hm3; match m with | 0 => exact False.elim (hm0 rfl) | 3 => exact False.elim (hm3 rfl) | 1 => exact h0 | 2 => exact h1
    | 1 =>
      refine part5_all_12_corner_balls (i := 1) (j := 3) (by decide) hh0 hh1_r hd20 hd21_r hd30 hd31_r hpS hg hpi ?_
      intro m hm1 hm3; match m with | 1 => exact False.elim (hm1 rfl) | 3 => exact False.elim (hm3 rfl) | 0 => exact h0 | 2 => exact h1
    | 2 =>
      refine part5_all_12_corner_balls (i := 2) (j := 3) (by decide) hh0 hh1_r hd20 hd21_r hd30 hd31_r hpS hg hpi ?_
      intro m hm2 hm3; match m with | 2 => exact False.elim (hm2 rfl) | 3 => exact False.elim (hm3 rfl) | 0 => exact h0 | 1 => exact h1
    | 3 =>
      refine part5_all_12_corner_balls (i := 3) (j := 2) (by decide) hh0 hh1_r hd20 hd21_r hd30 hd31_r hpS hg hpi ?_
      intro m hm3 hm2; match m with | 3 => exact False.elim (hm3 rfl) | 2 => exact False.elim (hm2 rfl) | 0 => exact h0 | 1 => exact h1

/-- **Part 6 Master Recursive Soundness & Coverage Theorem (`checkSliceTree_sound`):**
If `checkSliceTree idx dLam dF tr T box = true`, then EVERY `(h, d2, d3) ∈ box`, EVERY slice
point `p = slicePoint idx (c_idx(μ)) t0 t1 t2` with `(t0, t1, t2) ∈ T`, and EVERY `UnitGap M`
satisfies `3 / 32 ≤ Phi4 (muOfGaps h d2 d3) p M`! -/
theorem checkSliceTree_sound (idx : Fin 4) (dLam dF : Int) (tr : SliceTree) :
    ∀ (T : Tri3Q) (box : Box3Q), T.Valid → box.Valid →
      checkSliceTree idx dLam dF tr T box = true →
      ∀ {h d2 d3 t0 t1 t2 : ℝ} {M : Fin 4 → Fin 4 → ℝ},
        InBox3Q box h d2 d3 → InTri3Q T t0 t1 t2 → UnitGap M →
        (3 / 32 : ℝ) ≤ Phi4 (muOfGaps h d2 d3)
          (slicePoint idx (sliceClampReal idx h d2 d3) t0 t1 t2) M := by
  induction tr with
  | center =>
    intro T box hT hbox hchk _ _ _ _ _ _ _ hinB hinT hg
    exact checkSliceCenter_sound hT hbox hchk hinB hinT hg
  | corner =>
    intro T box hT hbox hchk _ _ _ _ _ _ _ hinB hinT hg
    exact checkSliceCorner_sound hT hbox hchk hinB hinT hg
  | dual d =>
    intro T box hT hbox hchk _ _ _ _ _ _ _ hinB hinT hg
    exact verifySliceDual_sound hT hbox hchk hinB hinT hg
  | splitT ui uj l r ihl ihr =>
    intro T box hT hbox hchk h d2 d3 t0 t1 t2 M hinB hinT hg
    simp only [checkSliceTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have ⟨hT1, hT2⟩ := splitTri3Q_valid hT ui uj
    rcases splitTri3Q_cover hT hchk.1 hinT with h1 | h2
    · exact ihl _ _ hT1 hbox hchk.2.1 hinB h1 hg
    · exact ihr _ _ hT2 hbox hchk.2.2 hinB h2 hg
  | splitH l r ihl ihr =>
    intro T box hT hbox hchk h d2 d3 t0 t1 t2 M hinB hinT hg
    simp only [checkSliceTree, Bool.and_eq_true] at hchk
    have ⟨hb1, hb2⟩ := splitBoxH_valid hbox
    rcases splitBoxH_cover hbox hinB with h1 | h2
    · exact ihl _ _ hT hb1 hchk.1 h1 hinT hg
    · exact ihr _ _ hT hb2 hchk.2 h2 hinT hg
  | splitD2 l r ihl ihr =>
    intro T box hT hbox hchk h d2 d3 t0 t1 t2 M hinB hinT hg
    simp only [checkSliceTree, Bool.and_eq_true] at hchk
    have ⟨hb1, hb2⟩ := splitBoxD2_valid hbox
    rcases splitBoxD2_cover hbox hinB with h1 | h2
    · exact ihl _ _ hT hb1 hchk.1 h1 hinT hg
    · exact ihr _ _ hT hb2 hchk.2 h2 hinT hg
  | splitD3 l r ihl ihr =>
    intro T box hT hbox hchk h d2 d3 t0 t1 t2 M hinB hinT hg
    simp only [checkSliceTree, Bool.and_eq_true] at hchk
    have ⟨hb1, hb2⟩ := splitBoxD3_valid hbox
    rcases splitBoxD3_cover hbox hinB with h1 | h2
    · exact ihl _ _ hT hb1 hchk.1 h1 hinT hg
    · exact ihr _ _ hT hb2 hchk.2 h2 hinT hg

/-! ### Section 3: Part 7 (`InteriorTree` & `InteriorBlock`) Soundness & Coverage -/

def Vec4Q.Valid (v : Vec4Q) : Prop := v.x0.Valid ∧ v.x1.Valid ∧ v.x2.Valid ∧ v.x3.Valid
def VMapQ.Valid (v : VMapQ) : Prop := v.b0.Valid ∧ v.b1.Valid ∧ v.b2.Valid

def evalVMapReal (v : VMapQ) (c1 a : ℝ) : Fin 4 → ℝ :=
  ![v.b0.x0.toReal + v.b1.x0.toReal * c1 + v.b2.x0.toReal * a,
    v.b0.x1.toReal + v.b1.x1.toReal * c1 + v.b2.x1.toReal * a,
    v.b0.x2.toReal + v.b1.x2.toReal * c1 + v.b2.x2.toReal * a,
    v.b0.x3.toReal + v.b1.x3.toReal * c1 + v.b2.x3.toReal * a]

/-- Parametrized bilinear triangular prism `{(1 - t) B(w) + t T(w) : t ∈ [0, 1], w ∈ Δ_3}`. -/
def InPrism (B T : Fin 3 → Fin 4 → ℝ) (p : Fin 4 → ℝ) : Prop :=
  ∃ t w0 w1 w2 : ℝ,
    0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ w0 + w1 + w2 = 1 ∧
    ∀ j : Fin 4,
      p j = w0 * ((1 - t) * B 0 j + t * T 0 j) +
            w1 * ((1 - t) * B 1 j + t * T 1 j) +
            w2 * ((1 - t) * B 2 j + t * T 2 j)

lemma InPrism.toInConv {B T : Fin 3 → Fin 4 → ℝ} {p : Fin 4 → ℝ}
    (h : InPrism B T p) : InConv ![B 0, B 1, B 2, T 0, T 1, T 2] p := by
  obtain ⟨t, w0, w1, w2, ht0, ht1, hw0, hw1, hw2, hws, hp⟩ := h
  exact inConv_prism ht0 ht1 hw0 hw1 hw2 hws hp

def PieceShape.Valid : PieceShape → Prop
  | .tet t => t.v0.Valid ∧ t.v1.Valid ∧ t.v2.Valid ∧ t.v3.Valid
  | .prism p => p.b0.Valid ∧ p.b1.Valid ∧ p.b2.Valid ∧ p.t0.Valid ∧ p.t1.Valid ∧ p.t2.Valid

def InPieceShape : PieceShape → ℝ → ℝ → (Fin 4 → ℝ) → Prop
  | .tet t, c1, a, p =>
      InConv ![evalVMapReal t.v0 c1 a, evalVMapReal t.v1 c1 a,
               evalVMapReal t.v2 c1 a, evalVMapReal t.v3 c1 a] p
  | .prism pr, c1, a, p =>
      InPrism ![evalVMapReal pr.b0 c1 a, evalVMapReal pr.b1 c1 a, evalVMapReal pr.b2 c1 a]
              ![evalVMapReal pr.t0 c1 a, evalVMapReal pr.t1 c1 a, evalVMapReal pr.t2 c1 a] p

lemma midVec4Q_valid {a b : Vec4Q} (ha : a.Valid) (hb : b.Valid) : (midVec4Q a b).Valid :=
  ⟨qMid_valid ha.1 hb.1, qMid_valid ha.2.1 hb.2.1, qMid_valid ha.2.2.1 hb.2.2.1, qMid_valid ha.2.2.2 hb.2.2.2⟩

lemma midVMapQ_valid {a b : VMapQ} (ha : a.Valid) (hb : b.Valid) : (midVMapQ a b).Valid :=
  ⟨midVec4Q_valid ha.1 hb.1, midVec4Q_valid ha.2.1 hb.2.1, midVec4Q_valid ha.2.2 hb.2.2⟩

lemma evalVMapReal_mid {a b : VMapQ} (ha : a.Valid) (hb : b.Valid) (c1 s : ℝ) (j : Fin 4) :
    evalVMapReal (midVMapQ a b) c1 s j = (evalVMapReal a c1 s j + evalVMapReal b c1 s j) / 2 := by
  match j with
  | 0 =>
    simp only [evalVMapReal, midVMapQ, midVec4Q, Matrix.cons_val_zero]
    rw [qMid_toReal ha.1.1 hb.1.1, qMid_toReal ha.2.1.1 hb.2.1.1, qMid_toReal ha.2.2.1 hb.2.2.1]; ring
  | 1 =>
    simp only [evalVMapReal, midVMapQ, midVec4Q, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [qMid_toReal ha.1.2.1 hb.1.2.1, qMid_toReal ha.2.1.2.1 hb.2.1.2.1, qMid_toReal ha.2.2.2.1 hb.2.2.2.1]; ring
  | 2 =>
    simp only [evalVMapReal, midVMapQ, midVec4Q, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [qMid_toReal ha.1.2.2.1 hb.1.2.2.1, qMid_toReal ha.2.1.2.2.1 hb.2.1.2.2.1, qMid_toReal ha.2.2.2.2.1 hb.2.2.2.2.1]; ring
  | 3 =>
    simp only [evalVMapReal, midVMapQ, midVec4Q, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [qMid_toReal ha.1.2.2.2 hb.1.2.2.2, qMid_toReal ha.2.1.2.2.2 hb.2.1.2.2.2, qMid_toReal ha.2.2.2.2.2 hb.2.2.2.2.2]; ring

set_option maxHeartbeats 600000 in
/-- Soundness of `verifyCoupledVert` (links `evalDual4NumInt` + `hessianDiagNumInt` to `box3_quad_lower`). -/
theorem verifyCoupledVert_sound {v : VMapQ} (hv : v.Valid) {c1Lin aLin : Bool}
    {box : Box3Q} (hbox : box.Valid)
    {d : Dual4Int} {dLam dF : Int} {u : UnpackedDual4}
    (hu : unpackDual4Int d dLam dF = some u)
    (hchk : verifyCoupledVert v c1Lin aLin box u dF = true)
    {h d2 d3 : ℝ} (hin : InBox3Q box h d2 d3) :
    (3 / 32 : ℝ) ≤ dualLB4 (lamOfDual d dLam) (FOfDual u dF) (muOfGaps h d2 d3)
      (evalVMapReal v (if c1Lin then c1LinReal d2 d3 else 11 / 25)
        (if aLin then aLinReal h d2 d3 else 11 / 25)) := by
  obtain ⟨_, hdF, hpW, _, _, _, _, _⟩ := unpackDual4Int_sound hu
  let bList :=
    [v.b0.x0, v.b0.x1, v.b0.x2, v.b0.x3,
     v.b1.x0, v.b1.x1, v.b1.x2, v.b1.x3,
     v.b2.x0, v.b2.x1, v.b2.x2, v.b2.x3]
  have hbList_v : ∀ q ∈ bList, q.Valid := by
    intro q hq; simp only [bList, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exact hv.1.1; exact hv.1.2.1; exact hv.1.2.2.1; exact hv.1.2.2.2
    exact hv.2.1.1; exact hv.2.1.2.1; exact hv.2.1.2.2.1; exact hv.2.1.2.2.2
    exact hv.2.2.1; exact hv.2.2.2.1; exact hv.2.2.2.2.1; exact hv.2.2.2.2.2
  let qB := commonDenom bList
  have hqB_pos : 0 < qB := commonDenom_pos hbList_v
  let r0 := qDiv2 (qSub box.h1 box.h0)
  let r1 := qDiv2 (qSub box.d21 box.d20)
  let r2 := qDiv2 (qSub box.d31 box.d30)
  have hr0v : r0.Valid := qDiv2_valid (qSub_valid hbox.2.1 hbox.1)
  have hr1v : r1.Valid := qDiv2_valid (qSub_valid hbox.2.2.2.1 hbox.2.2.1)
  have hr2v : r2.Valid := qDiv2_valid (qSub_valid hbox.2.2.2.2.2.1 hbox.2.2.2.2.1)
  have hr_all : ∀ q ∈ [r0, r1, r2], q.Valid := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl; exact hr0v; exact hr1v; exact hr2v
  let qR := commonDenom [r0, r1, r2]
  have hqR_pos : 0 < qR := commonDenom_pos hr_all
  let corners := boxCorners3Q box
  have hcorn_v : ∀ c ∈ corners, c.1.Valid ∧ c.2.1.Valid ∧ c.2.2.Valid := by
    intro c hc; simp only [corners, boxCorners3Q, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by first | exact hbox.1 | exact hbox.2.1,
             by first | exact hbox.2.2.1 | exact hbox.2.2.2.1,
             by first | exact hbox.2.2.2.2.1 | exact hbox.2.2.2.2.2.1⟩
  let c1List := corners.map fun (_, d2c, d3c) => if c1Lin then c1LinQ d2c d3c else qCmax
  let aList := corners.map fun (hc, d2c, d3c) => if aLin then aLinQ hc d2c d3c else qCmax
  have hca_v : ∀ q ∈ c1List ++ aList, q.Valid := by
    intro q hq
    rcases List.mem_append.mp hq with h1 | h2
    · obtain ⟨⟨hc, d2c, d3c⟩, hmem, rfl⟩ := List.mem_map.mp h1
      have ⟨_, h2v, h3v⟩ := hcorn_v _ hmem
      cases c1Lin; exact qConst_valid.2.2.2.2.2.2.2.2.2.2.2.2.1; exact c1LinQ_valid h2v h3v
    · obtain ⟨⟨hc, d2c, d3c⟩, hmem, rfl⟩ := List.mem_map.mp h2
      have ⟨h1v, h2v, h3v⟩ := hcorn_v _ hmem
      cases aLin; exact qConst_valid.2.2.2.2.2.2.2.2.2.2.2.2.1; exact aLinQ_valid h1v h2v h3v
  let qC := commonDenom (c1List ++ aList)
  have hqC_pos : 0 < qC := commonDenom_pos hca_v
  let uQuads := corners.map fun (hc, d2c, d3c) => muOfGapQ hc d2c d3c
  let uFlat := uQuads.flatMap fun (u0, u1, u2, u3) => [u0, u1, u2, u3]
  have huFlat_v : ∀ q ∈ uFlat, q.Valid := by
    intro q hq
    obtain ⟨m, hm, hqm⟩ := List.mem_flatMap.mp hq
    obtain ⟨⟨hc, d2c, d3c⟩, hmem, rfl⟩ := List.mem_map.mp hm
    have ⟨h1, h2, h3⟩ := hcorn_v _ hmem
    have ⟨m0, m1, m2, m3⟩ := muOfGapQ_valid h1 h2 h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl <;> assumption
  let qU := commonDenom uFlat
  have hqU_pos : 0 < qU := commonDenom_pos huFlat_v
  let qP := qB * qC
  have hqP_pos : 0 < qP := Int.mul_pos hqB_pos hqC_pos
  let qT := 50 * qB
  have hqT_pos : 0 < qT := by omega
  let denQ := 22 * u.pW * qP * qP * dF * dF * qU
  let denP := 22 * u.pW * qT * qT * dF * dF * qR * qR
  have hdenQ_pos : (0 : ℝ) < (denQ : ℝ) := by
    have : 0 < denQ := by dsimp only [denQ]; positivity
    exact_mod_cast this
  have hdenP_pos : (0 : ℝ) < (denP : ℝ) := by
    have : 0 < denP := by dsimp only [denP]; positivity
    exact_mod_cast this
  let b00 := scaleNum v.b0.x0 qB; let b01 := scaleNum v.b0.x1 qB
  let b02 := scaleNum v.b0.x2 qB; let b03 := scaleNum v.b0.x3 qB
  let b10 := scaleNum v.b1.x0 qB; let b11 := scaleNum v.b1.x1 qB
  let b12 := scaleNum v.b1.x2 qB; let b13 := scaleNum v.b1.x3 qB
  let b20 := scaleNum v.b2.x0 qB; let b21 := scaleNum v.b2.x1 qB
  let b22 := scaleNum v.b2.x2 qB; let b23 := scaleNum v.b2.x3 qB
  have hb00 : (b00 : ℝ) / (qB : ℝ) = v.b0.x0.toReal := scaleNum_toReal hv.1.1 hqB_pos (commonDenom_dvd hbList_v (by simp [bList]))
  have hb01 : (b01 : ℝ) / (qB : ℝ) = v.b0.x1.toReal := scaleNum_toReal hv.1.2.1 hqB_pos (commonDenom_dvd hbList_v (by simp [bList]))
  have hb02 : (b02 : ℝ) / (qB : ℝ) = v.b0.x2.toReal := scaleNum_toReal hv.1.2.2.1 hqB_pos (commonDenom_dvd hbList_v (by simp [bList]))
  have hb03 : (b03 : ℝ) / (qB : ℝ) = v.b0.x3.toReal := scaleNum_toReal hv.1.2.2.2 hqB_pos (commonDenom_dvd hbList_v (by simp [bList]))
  have hb10 : (b10 : ℝ) / (qB : ℝ) = v.b1.x0.toReal := scaleNum_toReal hv.2.1.1 hqB_pos (commonDenom_dvd hbList_v (by simp [bList]))
  have hb11 : (b11 : ℝ) / (qB : ℝ) = v.b1.x1.toReal := scaleNum_toReal hv.2.1.2.1 hqB_pos (commonDenom_dvd hbList_v (by simp [bList]))
  have hb12 : (b12 : ℝ) / (qB : ℝ) = v.b1.x2.toReal := scaleNum_toReal hv.2.1.2.2.1 hqB_pos (commonDenom_dvd hbList_v (by simp [bList]))
  have hb13 : (b13 : ℝ) / (qB : ℝ) = v.b1.x3.toReal := scaleNum_toReal hv.2.1.2.2.2 hqB_pos (commonDenom_dvd hbList_v (by simp [bList]))
  have hb20 : (b20 : ℝ) / (qB : ℝ) = v.b2.x0.toReal := scaleNum_toReal hv.2.2.1 hqB_pos (commonDenom_dvd hbList_v (by simp [bList]))
  have hb21 : (b21 : ℝ) / (qB : ℝ) = v.b2.x1.toReal := scaleNum_toReal hv.2.2.2.1 hqB_pos (commonDenom_dvd hbList_v (by simp [bList]))
  have hb22 : (b22 : ℝ) / (qB : ℝ) = v.b2.x2.toReal := scaleNum_toReal hv.2.2.2.2.1 hqB_pos (commonDenom_dvd hbList_v (by simp [bList]))
  have hb23 : (b23 : ℝ) / (qB : ℝ) = v.b2.x3.toReal := scaleNum_toReal hv.2.2.2.2.2 hqB_pos (commonDenom_dvd hbList_v (by simp [bList]))
  let Qfn (hh dd2 dd3 : ℝ) : ℝ :=
    dualLB4 (lamOfDual d dLam) (FOfDual u dF) (muOfGaps hh dd2 dd3)
      (evalVMapReal v (if c1Lin then c1LinReal dd2 dd3 else 11 / 25)
        (if aLin then aLinReal hh dd2 dd3 else 11 / 25))
  let d10 : Int := if c1Lin then 0 else 0
  let d11 : Int := if c1Lin then 22 else 0
  let d12 : Int := if c1Lin then 11 else 0
  let da0 : Int := if aLin then 26 else 0
  let da1 : Int := if aLin then 26 else 0
  let da2 : Int := if aLin then 13 else 0
  let hInt (d1r dar dm0 dm1 dm2 dm3 : Int) : Int :=
    if d1r == 0 && dar == 0 then 0
    else hessianDiagNumInt u dF qT (b10 * d1r + b20 * dar) (b11 * d1r + b21 * dar)
           (b12 * d1r + b22 * dar) (b13 * d1r + b23 * dar) dm0 dm1 dm2 dm3
  let H0 : ℝ := (hInt d10 da0 1 0 0 0 : ℝ) / (11 * (u.pW : ℝ) * (qT : ℝ) ^ 2 * (dF : ℝ) ^ 2)
  let H1 : ℝ := (hInt d11 da1 1 1 0 0 : ℝ) / (11 * (u.pW : ℝ) * (qT : ℝ) ^ 2 * (dF : ℝ) ^ 2)
  let H2 : ℝ := (hInt d12 da2 1 1 1 0 : ℝ) / (11 * (u.pW : ℝ) * (qT : ℝ) ^ 2 * (dF : ℝ) ^ 2)
  have hvmap_aff : ∀ (c10 a0 : ℝ) (d1r dar : Int) (t : ℝ),
      evalVMapReal v (c10 + t * ((d1r : ℝ) / 50)) (a0 + t * ((dar : ℝ) / 50)) =
      fun i => evalVMapReal v c10 a0 i +
        t * (![((b10 * d1r + b20 * dar : Int) : ℝ) / (qT : ℝ),
               ((b11 * d1r + b21 * dar : Int) : ℝ) / (qT : ℝ),
               ((b12 * d1r + b22 * dar : Int) : ℝ) / (qT : ℝ),
               ((b13 * d1r + b23 * dar : Int) : ℝ) / (qT : ℝ)] i) := by
    intro c10 a0 d1r dar t
    have hqB_ne : (qB : ℝ) ≠ 0 := by exact_mod_cast hqB_pos.ne'
    ext i
    match i with
    | 0 =>
      simp only [evalVMapReal, qT, Matrix.cons_val_zero]; rw [← hb10, ← hb20]; push_cast; field_simp [hqB_ne]; ring
    | 1 =>
      simp only [evalVMapReal, qT, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [← hb11, ← hb21]; push_cast; field_simp [hqB_ne]; ring
    | 2 =>
      simp only [evalVMapReal, qT, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; rw [← hb12, ← hb22]; push_cast; field_simp [hqB_ne]; ring
    | 3 =>
      simp only [evalVMapReal, qT, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; rw [← hb13, ← hb23]; push_cast; field_simp [hqB_ne]; ring
  have haxis_quad : ∀ (d1r dar dm0 dm1 dm2 dm3 : Int) (mu0 p0 : Fin 4 → ℝ),
      ∃ B C : ℝ, ∀ t : ℝ,
        dualLB4 (lamOfDual d dLam) (FOfDual u dF)
          (fun j => mu0 j + t * (![(dm0 : ℝ), (dm1 : ℝ), (dm2 : ℝ), (dm3 : ℝ)] j))
          (fun i => p0 i + t * (![((b10 * d1r + b20 * dar : Int) : ℝ) / (qT : ℝ),
                                  ((b11 * d1r + b21 * dar : Int) : ℝ) / (qT : ℝ),
                                  ((b12 * d1r + b22 * dar : Int) : ℝ) / (qT : ℝ),
                                  ((b13 * d1r + b23 * dar : Int) : ℝ) / (qT : ℝ)] i)) =
        ((hInt d1r dar dm0 dm1 dm2 dm3 : ℝ) / (11 * (u.pW : ℝ) * (qT : ℝ) ^ 2 * (dF : ℝ) ^ 2) / 2) * t ^ 2 +
          B * t + C := by
    intro d1r dar dm0 dm1 dm2 dm3 mu0 p0
    by_cases h0 : (d1r == 0 && dar == 0) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at h0
      rcases h0 with ⟨rfl, rfl⟩
      have hhi0 : hInt 0 0 dm0 dm1 dm2 dm3 = 0 := by simp [hInt]
      rw [hhi0]; simp only [Int.cast_zero, zero_div, zero_mul, zero_add]
      refine ⟨-(∑ j : Fin 4, (∑ i : Fin 4, p0 i * FOfDual u dF i j) *
                (![(dm0 : ℝ), (dm1 : ℝ), (dm2 : ℝ), (dm3 : ℝ)] j)),
              dualLB4 (lamOfDual d dLam) (FOfDual u dF) mu0 p0, fun t => ?_⟩
      have hp_eq : (fun i => p0 i + t * (![((b10 * 0 + b20 * 0 : Int) : ℝ) / (qT : ℝ),
          ((b11 * 0 + b21 * 0 : Int) : ℝ) / (qT : ℝ),
          ((b12 * 0 + b22 * 0 : Int) : ℝ) / (qT : ℝ),
          ((b13 * 0 + b23 * 0 : Int) : ℝ) / (qT : ℝ)] i)) = p0 := by
        ext i; fin_cases i <;> simp
      rw [hp_eq]; unfold dualLB4; simp only [Fin.sum_univ_four]; ring
    · have hhi : hInt d1r dar dm0 dm1 dm2 dm3 =
          hessianDiagNumInt u dF qT (b10 * d1r + b20 * dar) (b11 * d1r + b21 * dar)
            (b12 * d1r + b22 * dar) (b13 * d1r + b23 * dar) dm0 dm1 dm2 dm3 := by
        dsimp only [hInt]; rw [ite_eq_right (fun hc => False.elim (h0 hc))]
      rw [hhi]
      exact hessianDiagNumInt_sound hu hqT_pos _ _ _ _ dm0 dm1 dm2 dm3 mu0 p0
  have hQ0 : ∀ dd2 dd3, ∃ B C, ∀ hh, Qfn hh dd2 dd3 = (H0 / 2) * hh ^ 2 + B * hh + C := by
    intro dd2 dd3
    obtain ⟨B, C, hq⟩ := haxis_quad d10 da0 1 0 0 0 (muOfGaps 0 dd2 dd3)
      (evalVMapReal v (if c1Lin then c1LinReal dd2 dd3 else 11 / 25)
        (if aLin then aLinReal 0 dd2 dd3 else 11 / 25))
    refine ⟨B, C, fun hh => ?_⟩
    have hmu : muOfGaps hh dd2 dd3 = fun j => muOfGaps 0 dd2 dd3 j + hh * (![(1 : ℝ), 0, 0, 0] j) := by
      ext j; match j with | 0 => simp [muOfGaps]; ring | 1 | 2 | 3 => simp [muOfGaps]
    have hc1_eq : (if c1Lin then c1LinReal dd2 dd3 else (11 / 25 : ℝ)) =
        (if c1Lin then c1LinReal dd2 dd3 else 11 / 25) + hh * ((d10 : ℝ) / 50) := by
      cases c1Lin <;> simp [d10]
    have ha_eq : (if aLin then aLinReal hh dd2 dd3 else (11 / 25 : ℝ)) =
        (if aLin then aLinReal 0 dd2 dd3 else 11 / 25) + hh * ((da0 : ℝ) / 50) := by
      cases aLin <;> simp [da0, aLinReal]; ring
    dsimp only [Qfn, H0]; rw [hmu, hc1_eq, ha_eq, hvmap_aff]
    simpa using hq hh
  have hQ1 : ∀ hh dd3, ∃ B C, ∀ dd2, Qfn hh dd2 dd3 = (H1 / 2) * dd2 ^ 2 + B * dd2 + C := by
    intro hh dd3
    obtain ⟨B, C, hq⟩ := haxis_quad d11 da1 1 1 0 0 (muOfGaps hh 0 dd3)
      (evalVMapReal v (if c1Lin then c1LinReal 0 dd3 else 11 / 25)
        (if aLin then aLinReal hh 0 dd3 else 11 / 25))
    refine ⟨B, C, fun dd2 => ?_⟩
    have hmu : muOfGaps hh dd2 dd3 = fun j => muOfGaps hh 0 dd3 j + dd2 * (![(1 : ℝ), 1, 0, 0] j) := by
      ext j; match j with | 0 | 1 => simp [muOfGaps]; ring | 2 | 3 => simp [muOfGaps]
    have hc1_eq : (if c1Lin then c1LinReal dd2 dd3 else (11 / 25 : ℝ)) =
        (if c1Lin then c1LinReal 0 dd3 else 11 / 25) + dd2 * ((d11 : ℝ) / 50) := by
      cases c1Lin <;> simp [d11, c1LinReal]; ring
    have ha_eq : (if aLin then aLinReal hh dd2 dd3 else (11 / 25 : ℝ)) =
        (if aLin then aLinReal hh 0 dd3 else 11 / 25) + dd2 * ((da1 : ℝ) / 50) := by
      cases aLin <;> simp [da1, aLinReal]; ring
    dsimp only [Qfn, H1]; rw [hmu, hc1_eq, ha_eq, hvmap_aff]
    simpa using hq dd2
  have hQ2 : ∀ hh dd2, ∃ B C, ∀ dd3, Qfn hh dd2 dd3 = (H2 / 2) * dd3 ^ 2 + B * dd3 + C := by
    intro hh dd2
    obtain ⟨B, C, hq⟩ := haxis_quad d12 da2 1 1 1 0 (muOfGaps hh dd2 0)
      (evalVMapReal v (if c1Lin then c1LinReal dd2 0 else 11 / 25)
        (if aLin then aLinReal hh dd2 0 else 11 / 25))
    refine ⟨B, C, fun dd3 => ?_⟩
    have hmu : muOfGaps hh dd2 dd3 = fun j => muOfGaps hh dd2 0 j + dd3 * (![(1 : ℝ), 1, 1, 0] j) := by
      ext j
      match j with
      | 0 => simp only [muOfGaps, Matrix.cons_val_zero]; ring
      | 1 => simp only [muOfGaps, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      | 2 => simp only [muOfGaps, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
      | 3 => simp only [muOfGaps, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
    have hc1_eq : (if c1Lin then c1LinReal dd2 dd3 else (11 / 25 : ℝ)) =
        (if c1Lin then c1LinReal dd2 0 else 11 / 25) + dd3 * ((d12 : ℝ) / 50) := by
      cases c1Lin <;> simp [d12, c1LinReal]; ring
    have ha_eq : (if aLin then aLinReal hh dd2 dd3 else (11 / 25 : ℝ)) =
        (if aLin then aLinReal hh dd2 0 else 11 / 25) + dd3 * ((da2 : ℝ) / 50) := by
      cases aLin <;> simp [da2, aLinReal]; ring
    dsimp only [Qfn, H2]; rw [hmu, hc1_eq, ha_eq, hvmap_aff]
    simpa using hq dd3
  have hr0_eq : ((scaleNum r0 qR : Int) : ℝ) / (qR : ℝ) = (box.h1.toReal - box.h0.toReal) / 2 := by
    rw [scaleNum_toReal hr0v hqR_pos (commonDenom_dvd hr_all (by simp))]
    dsimp only [r0]; rw [qDiv2_toReal (qSub_valid hbox.2.1 hbox.1), qSub_toReal hbox.2.1 hbox.1]
  have hr1_eq : ((scaleNum r1 qR : Int) : ℝ) / (qR : ℝ) = (box.d21.toReal - box.d20.toReal) / 2 := by
    rw [scaleNum_toReal hr1v hqR_pos (commonDenom_dvd hr_all (by simp))]
    dsimp only [r1]; rw [qDiv2_toReal (qSub_valid hbox.2.2.2.1 hbox.2.2.1), qSub_toReal hbox.2.2.2.1 hbox.2.2.1]
  have hr2_eq : ((scaleNum r2 qR : Int) : ℝ) / (qR : ℝ) = (box.d31.toReal - box.d30.toReal) / 2 := by
    rw [scaleNum_toReal hr2v hqR_pos (commonDenom_dvd hr_all (by simp))]
    dsimp only [r2]; rw [qDiv2_toReal (qSub_valid hbox.2.2.2.2.2.1 hbox.2.2.2.2.1),
      qSub_toReal hbox.2.2.2.2.2.1 hbox.2.2.2.2.1]
  apply box3_quad_lower Qfn H0 H1 H2 hQ0 hQ1 hQ2 hin.1 hin.2.1 hin.2.2.1 hin.2.2.2.1 hin.2.2.2.2.1 hin.2.2.2.2.2
  intro hh hhh dd2 hdd2 dd3 hdd3
  obtain ⟨⟨hc, d2c, d3c⟩, hmem, rfl, rfl, rfl⟩ := exists_boxCorner box hhh hdd2 hdd3
  have hcb := (List.all_eq_true.mp hchk) (hc, d2c, d3c) hmem
  have ⟨hcv1, hcv2, hcv3⟩ := hcorn_v (hc, d2c, d3c) hmem
  let penTerm (d1r dar ri dm0 dm1 dm2 dm3 : Int) : Int :=
    if d1r == 0 && dar == 0 then 0
    else
      let hNum := hessianDiagNumInt u dF qT (b10 * d1r + b20 * dar) (b11 * d1r + b21 * dar)
        (b12 * d1r + b22 * dar) (b13 * d1r + b23 * dar) dm0 dm1 dm2 dm3
      if hNum > 0 then hNum * ri * ri else 0
  let penNum : Int :=
    penTerm d10 da0 (scaleNum r0 qR) 1 0 0 0 +
    penTerm d11 da1 (scaleNum r1 qR) 1 1 0 0 +
    penTerm d12 da2 (scaleNum r2 qR) 1 1 1 0
  have hpen_term : ∀ (d1r dar ri dm0 dm1 dm2 dm3 : Int) (rho : ℝ),
      (ri : ℝ) / (qR : ℝ) = rho →
      (1 / 2 : ℝ) * max ((hInt d1r dar dm0 dm1 dm2 dm3 : ℝ) / (11 * (u.pW : ℝ) * (qT : ℝ) ^ 2 * (dF : ℝ) ^ 2)) 0 * rho ^ 2 =
      (penTerm d1r dar ri dm0 dm1 dm2 dm3 : ℝ) / (denP : ℝ) := by
    intro d1r dar ri dm0 dm1 dm2 dm3 rho hrho
    have hD_pos : (0 : ℝ) < 11 * (u.pW : ℝ) * (qT : ℝ) ^ 2 * (dF : ℝ) ^ 2 := by
      have h1 : (0 : ℝ) < (u.pW : ℝ) := by exact_mod_cast hpW
      have h2 : (0 : ℝ) < (qT : ℝ) := by exact_mod_cast hqT_pos
      have h3 : (0 : ℝ) < (dF : ℝ) := by exact_mod_cast hdF
      positivity
    have hqR_ne : (qR : ℝ) ≠ 0 := by exact_mod_cast hqR_pos.ne'
    dsimp only [penTerm, hInt]
    by_cases h0 : (d1r == 0 && dar == 0) = true
    · simp [h0]
    · rw [ite_eq_right (fun hc => False.elim (h0 hc)), ite_eq_right (fun hc => False.elim (h0 hc))]
      set hNum := hessianDiagNumInt u dF qT (b10 * d1r + b20 * dar) (b11 * d1r + b21 * dar)
        (b12 * d1r + b22 * dar) (b13 * d1r + b23 * dar) dm0 dm1 dm2 dm3
      by_cases hpos : hNum > 0
      · have hpos_r : (0 : ℝ) < (hNum : ℝ) := by exact_mod_cast hpos
        simp only [hpos, ↓reduceIte, max_eq_left (div_pos hpos_r hD_pos).le]
        rw [← hrho]; dsimp only [denP]; push_cast
        field_simp [hD_pos.ne', hqR_ne]; ring
      · have hle_r : (hNum : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hpos
        simp only [hpos, ↓reduceIte, Int.cast_zero, zero_div, max_eq_right (div_nonpos_of_nonpos_of_nonneg hle_r hD_pos.le)]
        ring
  have hpen_eq :
      (1 / 2) * max H0 0 * ((box.h1.toReal - box.h0.toReal) / 2) ^ 2 +
      (1 / 2) * max H1 0 * ((box.d21.toReal - box.d20.toReal) / 2) ^ 2 +
      (1 / 2) * max H2 0 * ((box.d31.toReal - box.d30.toReal) / 2) ^ 2 =
      (penNum : ℝ) / (denP : ℝ) := by
    rw [hpen_term d10 da0 _ 1 0 0 0 _ hr0_eq, hpen_term d11 da1 _ 1 1 0 0 _ hr1_eq,
        hpen_term d12 da2 _ 1 1 1 0 _ hr2_eq]
    dsimp only [penNum]; push_cast; ring
  let c1v := if c1Lin then c1LinQ d2c d3c else qCmax
  let av := if aLin then aLinQ hc d2c d3c else qCmax
  have hc1v_mem : c1v ∈ c1List ++ aList := List.mem_append_left _ (List.mem_map.mpr ⟨(hc, d2c, d3c), hmem, rfl⟩)
  have hav_mem : av ∈ c1List ++ aList := List.mem_append_right _ (List.mem_map.mpr ⟨(hc, d2c, d3c), hmem, rfl⟩)
  have hc1v_real : c1v.toReal = if c1Lin then c1LinReal d2c.toReal d3c.toReal else 11 / 25 := by
    cases c1Lin; exact qCmax_toReal; exact c1LinQ_toReal hcv2 hcv3
  have hav_real : av.toReal = if aLin then aLinReal hc.toReal d2c.toReal d3c.toReal else 11 / 25 := by
    cases aLin; exact qCmax_toReal; exact aLinQ_toReal hcv1 hcv2 hcv3
  let c1k := scaleNum c1v qC; let ak := scaleNum av qC
  have hc1k_r : (c1k : ℝ) / (qC : ℝ) = c1v.toReal := scaleNum_toReal (hca_v _ hc1v_mem) hqC_pos (commonDenom_dvd hca_v hc1v_mem)
  have hak_r : (ak : ℝ) / (qC : ℝ) = av.toReal := scaleNum_toReal (hca_v _ hav_mem) hqC_pos (commonDenom_dvd hca_v hav_mem)
  let p0 := b00 * qC + b10 * c1k + b20 * ak
  let p1 := b01 * qC + b11 * c1k + b21 * ak
  let p2 := b02 * qC + b12 * c1k + b22 * ak
  let p3 := b03 * qC + b13 * c1k + b23 * ak
  let mq := muOfGapQ hc d2c d3c
  have hmq_v := muOfGapQ_valid hcv1 hcv2 hcv3
  have hmq_mem : ∀ x ∈ [mq.1, mq.2.1, mq.2.2.1, mq.2.2.2], x ∈ uFlat := fun x hx =>
    List.mem_flatMap.mpr ⟨mq, List.mem_map.mpr ⟨(hc, d2c, d3c), hmem, rfl⟩, hx⟩
  have hu0_eq := scaleNum_toReal hmq_v.1 hqU_pos (commonDenom_dvd huFlat_v (hmq_mem mq.1 (by simp)))
  have hu1_eq := scaleNum_toReal hmq_v.2.1 hqU_pos (commonDenom_dvd huFlat_v (hmq_mem mq.2.1 (by simp)))
  have hu2_eq := scaleNum_toReal hmq_v.2.2.1 hqU_pos (commonDenom_dvd huFlat_v (hmq_mem mq.2.2.1 (by simp)))
  have hu3_eq := scaleNum_toReal hmq_v.2.2.2 hqU_pos (commonDenom_dvd huFlat_v (hmq_mem mq.2.2.2 (by simp)))
  let qVal := evalDual4NumInt u dF qP qU p0 p1 p2 p3
    (scaleNum mq.1 qU) (scaleNum mq.2.1 qU) (scaleNum mq.2.2.1 qU) (scaleNum mq.2.2.2 qU)
  have hQ_eq : (qVal : ℝ) / (denQ : ℝ) = Qfn hc.toReal d2c.toReal d3c.toReal := by
    have hsound := evalDual4NumInt_sound hu hqP_pos hqU_pos p0 p1 p2 p3
      (scaleNum mq.1 qU) (scaleNum mq.2.1 qU) (scaleNum mq.2.2.1 qU) (scaleNum mq.2.2.2 qU)
    have hden_eq : (denQ : ℝ) = 22 * (u.pW : ℝ) * (qP : ℝ) ^ 2 * (dF : ℝ) ^ 2 * (qU : ℝ) := by
      dsimp only [denQ]; push_cast; ring
    rw [hden_eq]; dsimp only [qVal]; rw [hsound]
    dsimp only [Qfn]
    have hmu_eq : ![(scaleNum mq.1 qU : ℝ) / (qU : ℝ), (scaleNum mq.2.1 qU : ℝ) / (qU : ℝ),
        (scaleNum mq.2.2.1 qU : ℝ) / (qU : ℝ), (scaleNum mq.2.2.2 qU : ℝ) / (qU : ℝ)] =
        muOfGaps hc.toReal d2c.toReal d3c.toReal := by
      rw [hu0_eq, hu1_eq, hu2_eq, hu3_eq]; exact muOfGapQ_toReal hcv1 hcv2 hcv3
    have hp_eq : ![(p0 : ℝ) / (qP : ℝ), (p1 : ℝ) / (qP : ℝ),
        (p2 : ℝ) / (qP : ℝ), (p3 : ℝ) / (qP : ℝ)] =
        evalVMapReal v (if c1Lin then c1LinReal d2c.toReal d3c.toReal else 11 / 25)
          (if aLin then aLinReal hc.toReal d2c.toReal d3c.toReal else 11 / 25) := by
      have hqB_ne : (qB : ℝ) ≠ 0 := by exact_mod_cast hqB_pos.ne'
      have hqC_ne : (qC : ℝ) ≠ 0 := by exact_mod_cast hqC_pos.ne'
      rw [← hc1v_real, ← hav_real, ← hc1k_r, ← hak_r]
      ext i
      match i with
      | 0 =>
        simp only [p0, qP, evalVMapReal, Matrix.cons_val_zero]; rw [← hb00, ← hb10, ← hb20]; push_cast; field_simp [hqB_ne, hqC_ne]
      | 1 =>
        simp only [p1, qP, evalVMapReal, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [← hb01, ← hb11, ← hb21]; push_cast; field_simp [hqB_ne, hqC_ne]
      | 2 =>
        simp only [p2, qP, evalVMapReal, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; rw [← hb02, ← hb12, ← hb22]; push_cast; field_simp [hqB_ne, hqC_ne]
      | 3 =>
        simp only [p3, qP, evalVMapReal, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; rw [← hb03, ← hb13, ← hb23]; push_cast; field_simp [hqB_ne, hqC_ne]
    rw [hmu_eq, hp_eq]
  have hgoal_lhs :
      (3 / 32 : ℝ) + (1 / 2) * max H0 0 * ((box.h1.toReal - box.h0.toReal) / 2) ^ 2 +
        (1 / 2) * max H1 0 * ((box.d21.toReal - box.d20.toReal) / 2) ^ 2 +
        (1 / 2) * max H2 0 * ((box.d31.toReal - box.d30.toReal) / 2) ^ 2 =
      3 / 32 + (penNum : ℝ) / (denP : ℝ) := by linarith only [hpen_eq]
  rw [hgoal_lhs, ← hQ_eq]
  have hcb' : (if penNum == 0 then decide (3 * denQ ≤ 32 * qVal)
      else decide (3 * denQ * denP ≤ 32 * (qVal * denP - penNum * denQ))) = true := by
    cases c1Lin <;> cases aLin <;> exact hcb
  by_cases hpen0 : penNum = 0
  · have hpen0b : (penNum == 0) = true := beq_iff_eq.mpr hpen0
    simp only [hpen0b, ↓reduceIte] at hcb'
    have hq_ineq : (3 : ℝ) * (denQ : ℝ) ≤ 32 * (qVal : ℝ) := by
      exact_mod_cast of_decide_eq_true hcb'
    rw [hpen0, Int.cast_zero, zero_div, add_zero, div_le_div_iff₀ (by norm_num) hdenQ_pos]
    linarith only [hq_ineq]
  · have hpen0b : (penNum == 0) = false := beq_false_of_ne hpen0
    simp only [hpen0b, Bool.false_eq_true, ↓reduceIte] at hcb'
    have hq_ineq : (3 : ℝ) * (denQ : ℝ) * (denP : ℝ) ≤
        32 * ((qVal : ℝ) * (denP : ℝ) - (penNum : ℝ) * (denQ : ℝ)) := by
      exact_mod_cast of_decide_eq_true hcb'
    rw [← le_sub_iff_add_le, div_sub_div _ _ hdenQ_pos.ne' hdenP_pos.ne',
      div_le_div_iff₀ (by norm_num) (mul_pos hdenQ_pos hdenP_pos)]
    linarith only [hq_ineq]

/-- Soundness of `verifyInteriorDual` across all 3 possible saturation modes (`(!c1Lin && aLin)` is
proved impossible because `c1LinReal d2 d3 ≤ aLinReal h d2 d3` for all `h, d2, d3 ≥ 0`!). -/
theorem verifyInteriorDual_sound {sh : PieceShape} (hsh : sh.Valid) {box : Box3Q} (hbox : box.Valid)
    {d : Dual4Int} {dLam dF : Int} (hchk : verifyInteriorDual sh.verts box d dLam dF = true)
    {h d2 d3 : ℝ} {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hinB : InBox3Q box h d2 d3) (hpS : Simplex p)
    (hinP : InPieceShape sh (c1Of d2 d3) (aOf h d2 d3) p) (hg : UnitGap M) :
    (3 / 32 : ℝ) ≤ Phi4 (muOfGaps h d2 d3) p M := by
  unfold verifyInteriorDual at hchk
  cases hu : unpackDual4Int d dLam dF with
  | none => simp [hu] at hchk
  | some u =>
    rw [hu] at hchk; dsimp only at hchk
    obtain ⟨_, _, _, hlam, hFoff, hFrow, _, _⟩ := unpackDual4Int_sound hu
    refine le_trans ?_ (primal_dual_sound hpS hg hlam hFoff hFrow)
    -- Helper: lift verifyCoupledMode on sh.verts to InPieceShape via dualLB4_ge_of_inConv
    have hlift : ∀ (c1Lin aLin : Bool),
        verifyCoupledMode sh.verts c1Lin aLin box u dF = true →
        (if c1Lin then c1LinReal d2 d3 else 11 / 25) = c1Of d2 d3 →
        (if aLin then aLinReal h d2 d3 else 11 / 25) = aOf h d2 d3 →
        (3 / 32 : ℝ) ≤ dualLB4 (lamOfDual d dLam) (FOfDual u dF) (muOfGaps h d2 d3) p := by
      intro c1Lin aLin hmode hc1e hae
      simp only [verifyCoupledMode, List.all_eq_true] at hmode
      cases sh with
      | tet t =>
        refine dualLB4_ge_of_inConv hlam.1 hinP fun k => ?_
        rw [← hc1e, ← hae]
        match k with
        | 0 => exact verifyCoupledVert_sound hsh.1 hbox hu (hmode _ (by simp [PieceShape.verts])) hinB
        | 1 => exact verifyCoupledVert_sound hsh.2.1 hbox hu (hmode _ (by simp [PieceShape.verts])) hinB
        | 2 => exact verifyCoupledVert_sound hsh.2.2.1 hbox hu (hmode _ (by simp [PieceShape.verts])) hinB
        | 3 => exact verifyCoupledVert_sound hsh.2.2.2 hbox hu (hmode _ (by simp [PieceShape.verts])) hinB
      | prism pr =>
        refine dualLB4_ge_of_inConv hlam.1 hinP.toInConv fun k => ?_
        rw [← hc1e, ← hae]
        match k with
        | 0 => exact verifyCoupledVert_sound hsh.1 hbox hu (hmode _ (by simp [PieceShape.verts])) hinB
        | 1 => exact verifyCoupledVert_sound hsh.2.1 hbox hu (hmode _ (by simp [PieceShape.verts])) hinB
        | 2 => exact verifyCoupledVert_sound hsh.2.2.1 hbox hu (hmode _ (by simp [PieceShape.verts])) hinB
        | 3 => exact verifyCoupledVert_sound hsh.2.2.2.1 hbox hu (hmode _ (by simp [PieceShape.verts])) hinB
        | 4 => exact verifyCoupledVert_sound hsh.2.2.2.2.1 hbox hu (hmode _ (by simp [PieceShape.verts])) hinB
        | 5 => exact verifyCoupledVert_sound hsh.2.2.2.2.2 hbox hu (hmode _ (by simp [PieceShape.verts])) hinB
    have hh0 : 0 ≤ h := le_trans hbox.2.2.2.2.2.2.1 hinB.1
    have hd20 : 0 ≤ d2 := le_trans hbox.2.2.2.2.2.2.2.2.1 hinB.2.2.1
    have hd30 : 0 ≤ d3 := le_trans hbox.2.2.2.2.2.2.2.2.2.2.1 hinB.2.2.2.2.1
    have hc1_le_a : c1LinReal d2 d3 ≤ aLinReal h d2 d3 := by unfold c1LinReal aLinReal; linarith
    have hc1Lo_le_aLo : (c1LinQ box.d20 box.d30).toReal ≤ (aLinQ box.h0 box.d20 box.d30).toReal := by
      rw [c1LinQ_toReal hbox.2.2.1 hbox.2.2.2.2.1, aLinQ_toReal hbox.1 hbox.2.2.1 hbox.2.2.2.2.1]
      unfold c1LinReal aLinReal
      linarith [hbox.2.2.2.2.2.2.1, hbox.2.2.2.2.2.2.2.2.1, hbox.2.2.2.2.2.2.2.2.2.2.1]
    have hc1Hi_le_aHi : (c1LinQ box.d21 box.d31).toReal ≤ (aLinQ box.h1 box.d21 box.d31).toReal := by
      rw [c1LinQ_toReal hbox.2.2.2.1 hbox.2.2.2.2.2.1, aLinQ_toReal hbox.2.1 hbox.2.2.2.1 hbox.2.2.2.2.2.1]
      unfold c1LinReal aLinReal
      have hh1 : 0 ≤ box.h1.toReal := le_trans hbox.2.2.2.2.2.2.1 hbox.2.2.2.2.2.2.2.1
      have hd21 : 0 ≤ box.d21.toReal := le_trans hbox.2.2.2.2.2.2.2.2.1 hbox.2.2.2.2.2.2.2.2.2.1
      have hd31 : 0 ≤ box.d31.toReal := le_trans hbox.2.2.2.2.2.2.2.2.2.2.1 hbox.2.2.2.2.2.2.2.2.2.2.2
      linarith
    have hc1Lo_le : (c1LinQ box.d20 box.d30).toReal ≤ c1LinReal d2 d3 := by
      rw [c1LinQ_toReal hbox.2.2.1 hbox.2.2.2.2.1]; unfold c1LinReal; linarith [hinB.2.2.1, hinB.2.2.2.2.1]
    have hc1_le_hi : c1LinReal d2 d3 ≤ (c1LinQ box.d21 box.d31).toReal := by
      rw [c1LinQ_toReal hbox.2.2.2.1 hbox.2.2.2.2.2.1]; unfold c1LinReal; linarith [hinB.2.2.2.1, hinB.2.2.2.2.2]
    have haLo_le : (aLinQ box.h0 box.d20 box.d30).toReal ≤ aLinReal h d2 d3 := by
      rw [aLinQ_toReal hbox.1 hbox.2.2.1 hbox.2.2.2.2.1]; unfold aLinReal; linarith [hinB.1, hinB.2.2.1, hinB.2.2.2.2.1]
    have ha_le_hi : aLinReal h d2 d3 ≤ (aLinQ box.h1 box.d21 box.d31).toReal := by
      rw [aLinQ_toReal hbox.2.1 hbox.2.2.2.1 hbox.2.2.2.2.2.1]; unfold aLinReal; linarith [hinB.2.1, hinB.2.2.2.1, hinB.2.2.2.2.2]
    have hcm := qConst_valid.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hc1Lo_v := c1LinQ_valid hbox.2.2.1 hbox.2.2.2.2.1
    have hc1Hi_v := c1LinQ_valid hbox.2.2.2.1 hbox.2.2.2.2.2.1
    have haLo_v := aLinQ_valid hbox.1 hbox.2.2.1 hbox.2.2.2.2.1
    have haHi_v := aLinQ_valid hbox.2.1 hbox.2.2.2.1 hbox.2.2.2.2.2.1
    have hc1Of_eq : c1Of d2 d3 = min (c1LinReal d2 d3) (11 / 25) := rfl
    have haOf_eq : aOf h d2 d3 = min (aLinReal h d2 d3) (11 / 25) := by unfold aOf aLinReal; rfl
    by_cases haHi : qLe (aLinQ box.h1 box.d21 box.d31) qCmax = true
    · -- aLinHi ≤ 11/25, hence c1LinHi ≤ aLinHi ≤ 11/25 as well! Both pure linear!
      have haHi_r : (aLinQ box.h1 box.d21 box.d31).toReal ≤ 11 / 25 := by
        simpa [qCmax_toReal] using (qLe_iff haHi_v hcm).mp haHi
      have hc1Hi : qLe (c1LinQ box.d21 box.d31) qCmax = true :=
        (qLe_iff hc1Hi_v hcm).mpr (by rw [qCmax_toReal]; linarith)
      simp only [haHi, hc1Hi, ↓reduceIte, Bool.and_true, Bool.and_false, Bool.not_true,
        Bool.not_false, Bool.false_or, Bool.true_or, Bool.and_self] at hchk
      exact hlift true true hchk
        (by rw [hc1Of_eq, min_eq_left (by linarith)]; rfl)
        (by rw [haOf_eq, min_eq_left (by linarith)]; rfl)
    · have haHi_f : qLe (aLinQ box.h1 box.d21 box.d31) qCmax = false := Bool.eq_false_iff.mpr haHi
      by_cases haLo : qLe qCmax (aLinQ box.h0 box.d20 box.d30) = true
      · -- a is pure saturated (11/25 ≤ aLo ≤ a)
        have haLo_r : 11 / 25 ≤ (aLinQ box.h0 box.d20 box.d30).toReal := by
          simpa [qCmax_toReal] using (qLe_iff hcm haLo_v).mp haLo
        have ha_sat : (11 / 25 : ℝ) = aOf h d2 d3 := by rw [haOf_eq, min_eq_right (by linarith)]
        by_cases hc1Hi : qLe (c1LinQ box.d21 box.d31) qCmax = true
        · have hc1Hi_r : (c1LinQ box.d21 box.d31).toReal ≤ 11 / 25 := by
            simpa [qCmax_toReal] using (qLe_iff hc1Hi_v hcm).mp hc1Hi
          simp only [haHi_f, haLo, hc1Hi, Bool.false_eq_true, ↓reduceIte, Bool.and_true,
            Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or,
            Bool.true_and, Bool.and_self] at hchk
          exact hlift true false hchk
            (by rw [hc1Of_eq, min_eq_left (by linarith)]; rfl) ha_sat
        · have hc1Hi_f : qLe (c1LinQ box.d21 box.d31) qCmax = false := Bool.eq_false_iff.mpr hc1Hi
          by_cases hc1Lo : qLe qCmax (c1LinQ box.d20 box.d30) = true
          · have hc1Lo_r : 11 / 25 ≤ (c1LinQ box.d20 box.d30).toReal := by
              simpa [qCmax_toReal] using (qLe_iff hcm hc1Lo_v).mp hc1Lo
            simp only [haHi_f, haLo, hc1Hi_f, hc1Lo, Bool.false_eq_true, ↓reduceIte, Bool.and_true,
              Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or,
              Bool.true_and, Bool.and_self] at hchk
            exact hlift false false hchk
              (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hc1Of_eq, min_eq_right (by linarith)]) ha_sat
          · have hc1Lo_f : qLe qCmax (c1LinQ box.d20 box.d30) = false := Bool.eq_false_iff.mpr hc1Lo
            simp only [haHi_f, haLo, hc1Hi_f, hc1Lo_f, Bool.false_eq_true, ↓reduceIte, Bool.and_true,
              Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or,
              Bool.true_and, Bool.and_eq_true] at hchk
            by_cases hc1_le : c1LinReal d2 d3 ≤ 11 / 25
            · exact hlift true false hchk.1 (by rw [hc1Of_eq, min_eq_left hc1_le]; rfl) ha_sat
            · exact hlift false false hchk.2
                (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hc1Of_eq, min_eq_right (le_of_not_ge hc1_le)]) ha_sat
      · -- a straddles 11/25 (aLo < 11/25 < aHi), hence c1Lo ≤ aLo < 11/25 so qLe qCmax c1Lo = false!
        have haLo_f : qLe qCmax (aLinQ box.h0 box.d20 box.d30) = false := Bool.eq_false_iff.mpr haLo
        have haLo_lt : (aLinQ box.h0 box.d20 box.d30).toReal < 11 / 25 := by
          by_contra hge; push Not at hge
          exact haLo ((qLe_iff hcm haLo_v).mpr (by rw [qCmax_toReal]; exact hge))
        have hc1Lo_f : qLe qCmax (c1LinQ box.d20 box.d30) = false := by
          rw [Bool.eq_false_iff]; intro hle
          have := (qLe_iff hcm hc1Lo_v).mp hle
          rw [qCmax_toReal] at this; linarith
        by_cases hc1Hi : qLe (c1LinQ box.d21 box.d31) qCmax = true
        · have hc1Hi_r : (c1LinQ box.d21 box.d31).toReal ≤ 11 / 25 := by
            simpa [qCmax_toReal] using (qLe_iff hc1Hi_v hcm).mp hc1Hi
          simp only [haHi_f, haLo_f, hc1Hi, Bool.false_eq_true, ↓reduceIte, Bool.and_true,
            Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or, Bool.and_eq_true] at hchk
          by_cases ha_le : aLinReal h d2 d3 ≤ 11 / 25
          · exact hlift true true hchk.1
              (by rw [hc1Of_eq, min_eq_left (by linarith)]; rfl)
              (by rw [haOf_eq, min_eq_left ha_le]; rfl)
          · exact hlift true false hchk.2
              (by rw [hc1Of_eq, min_eq_left (by linarith)]; rfl)
              (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [haOf_eq, min_eq_right (le_of_not_ge ha_le)])
        · have hc1Hi_f : qLe (c1LinQ box.d21 box.d31) qCmax = false := Bool.eq_false_iff.mpr hc1Hi
          simp only [haHi_f, haLo_f, hc1Hi_f, hc1Lo_f, Bool.false_eq_true, ↓reduceIte, Bool.and_true,
            Bool.not_true, Bool.false_or, Bool.and_eq_true] at hchk
          by_cases ha_le : aLinReal h d2 d3 ≤ 11 / 25
          · exact hlift true true hchk.1.1
              (by rw [hc1Of_eq, min_eq_left (by linarith)]; rfl)
              (by rw [haOf_eq, min_eq_left ha_le]; rfl)
          · by_cases hc1_le : c1LinReal d2 d3 ≤ 11 / 25
            · exact hlift true false hchk.1.2
                (by rw [hc1Of_eq, min_eq_left hc1_le]; rfl)
                (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [haOf_eq, min_eq_right (le_of_not_ge ha_le)])
            · exact hlift false false hchk.2
                (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hc1Of_eq, min_eq_right (le_of_not_ge hc1_le)])
                (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [haOf_eq, min_eq_right (le_of_not_ge ha_le)])

/-- Regime membership predicate matching `coupled_3regime_tiling`. -/
def InRegime (regime : Nat) (c1 a : ℝ) : Prop :=
  if regime = 1 then a ≤ 1 / 3
  else if regime = 2 then 1 / 3 ≤ a ∧ c1 + 2 * a ≤ 1
  else if regime = 3 then 1 ≤ c1 + 2 * a
  else False

/-- Soundness of `checkInteriorEmpty`: when it returns `true`, the regime is empty on `box`! -/
theorem checkInteriorEmpty_sound {regime : Nat} {box : Box3Q} (hbox : box.Valid)
    (hchk : checkInteriorEmpty regime box = true)
    {h d2 d3 : ℝ} (hinB : InBox3Q box h d2 d3) :
    ¬ InRegime regime (c1Of d2 d3) (aOf h d2 d3) := by
  have hc1l_v := c1ClampQ_valid hbox.2.2.1 hbox.2.2.2.2.1
  have hc1h_v := c1ClampQ_valid hbox.2.2.2.1 hbox.2.2.2.2.2.1
  have hal_v := aClampQ_valid hbox.1 hbox.2.2.1 hbox.2.2.2.2.1
  have hah_v := aClampQ_valid hbox.2.1 hbox.2.2.2.1 hbox.2.2.2.2.2.1
  have hc1l_le : (c1ClampQ box.d20 box.d30).toReal ≤ c1Of d2 d3 := by
    rw [c1ClampQ_toReal hbox.2.2.1 hbox.2.2.2.2.1]; unfold c1Of
    exact min_le_min (by linarith [hinB.2.2.1, hinB.2.2.2.2.1]) le_rfl
  have hc1_le_h : c1Of d2 d3 ≤ (c1ClampQ box.d21 box.d31).toReal := by
    rw [c1ClampQ_toReal hbox.2.2.2.1 hbox.2.2.2.2.2.1]; unfold c1Of
    exact min_le_min (by linarith [hinB.2.2.2.1, hinB.2.2.2.2.2]) le_rfl
  have hal_le : (aClampQ box.h0 box.d20 box.d30).toReal ≤ aOf h d2 d3 := by
    rw [aClampQ_toReal hbox.1 hbox.2.2.1 hbox.2.2.2.2.1]; unfold aOf
    exact min_le_min (by linarith [hinB.1, hinB.2.2.1, hinB.2.2.2.2.1]) le_rfl
  have ha_le_h : aOf h d2 d3 ≤ (aClampQ box.h1 box.d21 box.d31).toReal := by
    rw [aClampQ_toReal hbox.2.1 hbox.2.2.2.1 hbox.2.2.2.2.2.1]; unfold aOf
    exact min_le_min (by linarith [hinB.2.1, hinB.2.2.2.1, hinB.2.2.2.2.2]) le_rfl
  have hq3 := qConst_valid.2.2.2.1
  have hq1 := qConst_valid.2.1
  have hq2 := qOfInt_valid 2
  unfold checkInteriorEmpty at hchk
  unfold InRegime
  by_cases hr1 : regime = 1
  · subst hr1; simp only [beq_self_eq_true, ↓reduceIte] at hchk ⊢
    have hlt := (qLt_iff hq3 hal_v).mp hchk
    rw [qThird_toReal] at hlt; linarith
  · have hr1b : (regime == 1) = false := beq_false_of_ne hr1
    simp only [hr1, hr1b, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
    by_cases hr2 : regime = 2
    · subst hr2; simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true] at hchk ⊢
      intro ⟨ha13, hsum1⟩
      rcases hchk with hlt1 | hlt2
      · have := (qLt_iff hah_v hq3).mp hlt1; rw [qThird_toReal] at this; linarith
      · have hsum_v := qAdd_valid hc1l_v (qMul_valid hq2 hal_v)
        have := (qLt_iff hq1 hsum_v).mp hlt2
        rw [qOne_toReal, qAdd_toReal hc1l_v (qMul_valid hq2 hal_v), qMul_toReal hq2 hal_v, qOfInt_toReal] at this
        norm_num at this; linarith
    · have hr2b : (regime == 2) = false := beq_false_of_ne hr2
      simp only [hr2, hr2b, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
      by_cases hr3 : regime = 3
      · subst hr3; simp only [beq_self_eq_true, ↓reduceIte] at hchk ⊢
        have hsum_v := qAdd_valid hc1h_v (qMul_valid hq2 hah_v)
        have := (qLt_iff hsum_v hq1).mp hchk
        rw [qOne_toReal, qAdd_toReal hc1h_v (qMul_valid hq2 hah_v), qMul_toReal hq2 hah_v, qOfInt_toReal] at this
        norm_num at this; linarith
      · have hr3b : (regime == 3) = false := beq_false_of_ne hr3
        simp [hr3b] at hchk

private lemma affine_abs_le_of_ends {A B x0 x1 x c r : ℝ} (h0 : x0 ≤ x) (h1 : x ≤ x1)
    (hb0 : |A + B * x0 - c| ≤ r) (hb1 : |A + B * x1 - c| ≤ r) : |A + B * x - c| ≤ r := by
  rw [abs_le] at hb0 hb1 ⊢
  by_cases hB : 0 ≤ B
  · constructor <;> nlinarith
  · constructor <;> nlinarith

private lemma evalVMapQ_valid {v : VMapQ} (hv : v.Valid) {c1 a : Q} (hc1 : c1.Valid) (ha : a.Valid) :
    (evalVMapQ v c1 a).Valid :=
  ⟨qAdd_valid hv.1.1 (qAdd_valid (qMul_valid hv.2.1.1 hc1) (qMul_valid hv.2.2.1 ha)),
   qAdd_valid hv.1.2.1 (qAdd_valid (qMul_valid hv.2.1.2.1 hc1) (qMul_valid hv.2.2.2.1 ha)),
   qAdd_valid hv.1.2.2.1 (qAdd_valid (qMul_valid hv.2.1.2.2.1 hc1) (qMul_valid hv.2.2.2.2.1 ha)),
   qAdd_valid hv.1.2.2.2 (qAdd_valid (qMul_valid hv.2.1.2.2.2 hc1) (qMul_valid hv.2.2.2.2.2 ha))⟩

private lemma evalVMapQ_toReal {v : VMapQ} (hv : v.Valid) {c1 a : Q} (hc1 : c1.Valid) (ha : a.Valid) :
    (evalVMapQ v c1 a).x0.toReal = evalVMapReal v c1.toReal a.toReal 0 ∧
    (evalVMapQ v c1 a).x1.toReal = evalVMapReal v c1.toReal a.toReal 1 ∧
    (evalVMapQ v c1 a).x2.toReal = evalVMapReal v c1.toReal a.toReal 2 ∧
    (evalVMapQ v c1 a).x3.toReal = evalVMapReal v c1.toReal a.toReal 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [evalVMapQ, evalVMapReal, Matrix.cons_val_zero]
    rw [qAdd_toReal hv.1.1 (qAdd_valid (qMul_valid hv.2.1.1 hc1) (qMul_valid hv.2.2.1 ha)),
        qAdd_toReal (qMul_valid hv.2.1.1 hc1) (qMul_valid hv.2.2.1 ha),
        qMul_toReal hv.2.1.1 hc1, qMul_toReal hv.2.2.1 ha]; ring
  · simp only [evalVMapQ, evalVMapReal, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [qAdd_toReal hv.1.2.1 (qAdd_valid (qMul_valid hv.2.1.2.1 hc1) (qMul_valid hv.2.2.2.1 ha)),
        qAdd_toReal (qMul_valid hv.2.1.2.1 hc1) (qMul_valid hv.2.2.2.1 ha),
        qMul_toReal hv.2.1.2.1 hc1, qMul_toReal hv.2.2.2.1 ha]; ring
  · simp only [evalVMapQ, evalVMapReal, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [qAdd_toReal hv.1.2.2.1 (qAdd_valid (qMul_valid hv.2.1.2.2.1 hc1) (qMul_valid hv.2.2.2.2.1 ha)),
        qAdd_toReal (qMul_valid hv.2.1.2.2.1 hc1) (qMul_valid hv.2.2.2.2.1 ha),
        qMul_toReal hv.2.1.2.2.1 hc1, qMul_toReal hv.2.2.2.2.1 ha]; ring
  · simp only [evalVMapQ, evalVMapReal, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [qAdd_toReal hv.1.2.2.2 (qAdd_valid (qMul_valid hv.2.1.2.2.2 hc1) (qMul_valid hv.2.2.2.2.2 ha)),
        qAdd_toReal (qMul_valid hv.2.1.2.2.2 hc1) (qMul_valid hv.2.2.2.2.2 ha),
        qMul_toReal hv.2.1.2.2.2 hc1, qMul_toReal hv.2.2.2.2.2 ha]; ring

private lemma abs_sub_le_of_inConv {N : ℕ} {V : Fin N → Fin 4 → ℝ} {p : Fin 4 → ℝ} {c r : ℝ}
    (hin : InConv V p) (hV : ∀ k j, |V k j - c| ≤ r) (j : Fin 4) : |p j - c| ≤ r := by
  obtain ⟨w, hw0, hws, hp⟩ := hin
  rw [hp j]
  have hid : (∑ k : Fin N, w k * V k j) - c = ∑ k : Fin N, w k * (V k j - c) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hws, one_mul]
  rw [hid]
  have htri : |∑ k : Fin N, w k * (V k j - c)| ≤ ∑ k : Fin N, |w k * (V k j - c)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hbd : ∑ k : Fin N, |w k * (V k j - c)| ≤ ∑ k : Fin N, w k * r := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul, abs_of_nonneg (hw0 k)]
    exact mul_le_mul_of_nonneg_left (hV k j) (hw0 k)
  rw [← Finset.sum_mul, hws, one_mul] at hbd
  exact le_trans htri hbd

/-- Soundness of `checkInteriorCenter` via `part4_giant_origin_center_ball`! -/
theorem checkInteriorCenter_sound {sh : PieceShape} (hsh : sh.Valid) {box : Box3Q} (hbox : box.Valid)
    (hchk : checkInteriorCenter sh.verts box = true)
    {h d2 d3 : ℝ} {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hinB : InBox3Q box h d2 d3) (hpS : InS1Adapt h d2 d3 p)
    (hinP : InPieceShape sh (c1Of d2 d3) (aOf h d2 d3) p) (hg : UnitGap M) :
    (3 / 32 : ℝ) ≤ Phi4 (muOfGaps h d2 d3) p M := by
  unfold checkInteriorCenter at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨hrad, hall⟩ := hchk
  have hh0 : 0 ≤ h := le_trans hbox.2.2.2.2.2.2.1 hinB.1
  have hd20 : 0 ≤ d2 := le_trans hbox.2.2.2.2.2.2.2.2.1 hinB.2.2.1
  have hd30 : 0 ≤ d3 := le_trans hbox.2.2.2.2.2.2.2.2.2.2.1 hinB.2.2.2.2.1
  have hrad_r : h + 2 * d2 + 3 * d3 ≤ 9 / 25 := by
    have h1 := (qLe_iff (boxRadQ_valid hbox) qConst_valid.2.2.2.2.2.2.2.2.2.1).mp hrad
    rw [boxRadQ_toReal hbox, qCenterR_toReal] at h1
    linarith [hinB.2.1, hinB.2.2.2.1, hinB.2.2.2.2.2]
  refine part4_giant_origin_center_ball hh0 hd20 hd30 hrad_r hpS ?_ hg
  let c1l := c1ClampQ box.d20 box.d30
  let c1h := c1ClampQ box.d21 box.d31
  let al := aClampQ box.h0 box.d20 box.d30
  let ah := aClampQ box.h1 box.d21 box.d31
  have hc1l_v := c1ClampQ_valid hbox.2.2.1 hbox.2.2.2.2.1
  have hc1h_v := c1ClampQ_valid hbox.2.2.2.1 hbox.2.2.2.2.2.1
  have hal_v := aClampQ_valid hbox.1 hbox.2.2.1 hbox.2.2.2.2.1
  have hah_v := aClampQ_valid hbox.2.1 hbox.2.2.2.1 hbox.2.2.2.2.2.1
  have hc1l_le : c1l.toReal ≤ c1Of d2 d3 := by
    rw [c1ClampQ_toReal hbox.2.2.1 hbox.2.2.2.2.1]; unfold c1Of
    exact min_le_min (by linarith [hinB.2.2.1, hinB.2.2.2.2.1]) le_rfl
  have hc1_le_h : c1Of d2 d3 ≤ c1h.toReal := by
    rw [c1ClampQ_toReal hbox.2.2.2.1 hbox.2.2.2.2.2.1]; unfold c1Of
    exact min_le_min (by linarith [hinB.2.2.2.1, hinB.2.2.2.2.2]) le_rfl
  have hal_le : al.toReal ≤ aOf h d2 d3 := by
    rw [aClampQ_toReal hbox.1 hbox.2.2.1 hbox.2.2.2.2.1]; unfold aOf
    exact min_le_min (by linarith [hinB.1, hinB.2.2.1, hinB.2.2.2.2.1]) le_rfl
  have ha_le_h : aOf h d2 d3 ≤ ah.toReal := by
    rw [aClampQ_toReal hbox.2.1 hbox.2.2.2.1 hbox.2.2.2.2.2.1]; unfold aOf
    exact min_le_min (by linarith [hinB.2.1, hinB.2.2.2.1, hinB.2.2.2.2.2]) le_rfl
  have hqQ := qConst_valid.2.2.1; have hqP := qConst_valid.2.2.2.2.2.2.2.1
  have hvert_ok : ∀ {v : VMapQ}, v.Valid → v ∈ sh.verts →
      ∀ j : Fin 4, |evalVMapReal v (c1Of d2 d3) (aOf h d2 d3) j - 1 / 4| ≤ 9 / 100 := by
    intro v hv hmem
    have h4 := hall v hmem
    have hextract : ∀ {cv av : Q} (hcv : cv.Valid) (hav : av.Valid),
        (((qLe (qAbs (qSub (evalVMapQ v cv av).x0 qQuarter)) qCenterP = true ∧
           qLe (qAbs (qSub (evalVMapQ v cv av).x1 qQuarter)) qCenterP = true) ∧
           qLe (qAbs (qSub (evalVMapQ v cv av).x2 qQuarter)) qCenterP = true) ∧
           qLe (qAbs (qSub (evalVMapQ v cv av).x3 qQuarter)) qCenterP = true) →
        ∀ j : Fin 4, |evalVMapReal v cv.toReal av.toReal j - 1 / 4| ≤ 9 / 100 := by
      intro cv av hcv hav hok j
      have hev := evalVMapQ_valid hv hcv hav
      have her := evalVMapQ_toReal hv hcv hav
      match j with
      | 0 =>
        have h1 := (qLe_iff (qAbs_valid (qSub_valid hev.1 hqQ)) hqP).mp hok.1.1.1
        rwa [qAbs_toReal (qSub_valid hev.1 hqQ), qSub_toReal hev.1 hqQ, her.1, qQuarter_toReal, qCenterP_toReal] at h1
      | 1 =>
        have h1 := (qLe_iff (qAbs_valid (qSub_valid hev.2.1 hqQ)) hqP).mp hok.1.1.2
        rwa [qAbs_toReal (qSub_valid hev.2.1 hqQ), qSub_toReal hev.2.1 hqQ, her.2.1, qQuarter_toReal, qCenterP_toReal] at h1
      | 2 =>
        have h1 := (qLe_iff (qAbs_valid (qSub_valid hev.2.2.1 hqQ)) hqP).mp hok.1.2
        rwa [qAbs_toReal (qSub_valid hev.2.2.1 hqQ), qSub_toReal hev.2.2.1 hqQ, her.2.2.1, qQuarter_toReal, qCenterP_toReal] at h1
      | 3 =>
        have h1 := (qLe_iff (qAbs_valid (qSub_valid hev.2.2.2 hqQ)) hqP).mp hok.2
        rwa [qAbs_toReal (qSub_valid hev.2.2.2 hqQ), qSub_toReal hev.2.2.2 hqQ, her.2.2.2, qQuarter_toReal, qCenterP_toReal] at h1
    have hll := hextract hc1l_v hal_v h4.1.1.1
    have hlh := hextract hc1l_v hah_v h4.1.1.2
    have hhl := hextract hc1h_v hal_v h4.1.2
    have hhh := hextract hc1h_v hah_v h4.2
    intro j
    have hstep : ∀ (a0 : ℝ),
        |evalVMapReal v c1l.toReal a0 j - 1 / 4| ≤ 9 / 100 →
        |evalVMapReal v c1h.toReal a0 j - 1 / 4| ≤ 9 / 100 →
        |evalVMapReal v (c1Of d2 d3) a0 j - 1 / 4| ≤ 9 / 100 := by
      intro a0 hlo hhi
      match j with
      | 0 =>
        have := affine_abs_le_of_ends (A := v.b0.x0.toReal + v.b2.x0.toReal * a0) (B := v.b1.x0.toReal)
          hc1l_le hc1_le_h (by simpa [evalVMapReal, add_assoc, add_comm, add_left_comm] using hlo)
          (by simpa [evalVMapReal, add_assoc, add_comm, add_left_comm] using hhi)
        simpa [evalVMapReal, add_assoc, add_comm, add_left_comm] using this
      | 1 =>
        have := affine_abs_le_of_ends (A := v.b0.x1.toReal + v.b2.x1.toReal * a0) (B := v.b1.x1.toReal)
          hc1l_le hc1_le_h (by simpa [evalVMapReal, add_assoc, add_comm, add_left_comm] using hlo)
          (by simpa [evalVMapReal, add_assoc, add_comm, add_left_comm] using hhi)
        simpa [evalVMapReal, add_assoc, add_comm, add_left_comm] using this
      | 2 =>
        have := affine_abs_le_of_ends (A := v.b0.x2.toReal + v.b2.x2.toReal * a0) (B := v.b1.x2.toReal)
          hc1l_le hc1_le_h (by simpa [evalVMapReal, add_assoc, add_comm, add_left_comm] using hlo)
          (by simpa [evalVMapReal, add_assoc, add_comm, add_left_comm] using hhi)
        simpa [evalVMapReal, add_assoc, add_comm, add_left_comm] using this
      | 3 =>
        have := affine_abs_le_of_ends (A := v.b0.x3.toReal + v.b2.x3.toReal * a0) (B := v.b1.x3.toReal)
          hc1l_le hc1_le_h (by simpa [evalVMapReal, add_assoc, add_comm, add_left_comm] using hlo)
          (by simpa [evalVMapReal, add_assoc, add_comm, add_left_comm] using hhi)
        simpa [evalVMapReal, add_assoc, add_comm, add_left_comm] using this
    have hml := hstep al.toReal (hll j) (hhl j)
    have hmh := hstep ah.toReal (hlh j) (hhh j)
    match j with
    | 0 => exact affine_abs_le_of_ends hal_le ha_le_h (by simpa [evalVMapReal] using hml) (by simpa [evalVMapReal] using hmh)
    | 1 => exact affine_abs_le_of_ends hal_le ha_le_h (by simpa [evalVMapReal] using hml) (by simpa [evalVMapReal] using hmh)
    | 2 => exact affine_abs_le_of_ends hal_le ha_le_h (by simpa [evalVMapReal] using hml) (by simpa [evalVMapReal] using hmh)
    | 3 => exact affine_abs_le_of_ends hal_le ha_le_h (by simpa [evalVMapReal] using hml) (by simpa [evalVMapReal] using hmh)
  cases sh with
  | tet t =>
    refine abs_sub_le_of_inConv hinP fun k => ?_
    match k with
    | 0 => exact hvert_ok hsh.1 (by simp [PieceShape.verts])
    | 1 => exact hvert_ok hsh.2.1 (by simp [PieceShape.verts])
    | 2 => exact hvert_ok hsh.2.2.1 (by simp [PieceShape.verts])
    | 3 => exact hvert_ok hsh.2.2.2 (by simp [PieceShape.verts])
  | prism pr =>
    refine abs_sub_le_of_inConv hinP.toInConv fun k => ?_
    match k with
    | 0 => exact hvert_ok hsh.1 (by simp [PieceShape.verts])
    | 1 => exact hvert_ok hsh.2.1 (by simp [PieceShape.verts])
    | 2 => exact hvert_ok hsh.2.2.1 (by simp [PieceShape.verts])
    | 3 => exact hvert_ok hsh.2.2.2.1 (by simp [PieceShape.verts])
    | 4 => exact hvert_ok hsh.2.2.2.2.1 (by simp [PieceShape.verts])
    | 5 => exact hvert_ok hsh.2.2.2.2.2 (by simp [PieceShape.verts])

/-- Interior of the adaptive safe set `InS1Adapt`: `p ∈ Δ_4`, `p 0 ≤ c1(d2, d3)`, `p 1, p 2, p 3 ≤ a(h, d2, d3)`. -/
def InS1Interior (h d2 d3 : ℝ) (p : Fin 4 → ℝ) : Prop :=
  Simplex p ∧ p 0 ≤ c1Of d2 d3 ∧ p 1 ≤ aOf h d2 d3 ∧ p 2 ≤ aOf h d2 d3 ∧ p 3 ≤ aOf h d2 d3

lemma InS1Interior.toAdapt {h d2 d3 : ℝ} {p : Fin 4 → ℝ} (hp : InS1Interior h d2 d3 p) :
    InS1Adapt h d2 d3 p := ⟨hp.1, Or.inl hp.2⟩

/-- Soundness of `checkInteriorBlockCenter` via `part4_giant_origin_center_ball`! -/
theorem checkInteriorBlockCenter_sound {box : Box3Q} (hbox : box.Valid)
    (hchk : checkInteriorBlockCenter box = true)
    {h d2 d3 : ℝ} {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hinB : InBox3Q box h d2 d3) (hpS : InS1Interior h d2 d3 p) (hg : UnitGap M) :
    (3 / 32 : ℝ) ≤ Phi4 (muOfGaps h d2 d3) p M := by
  unfold checkInteriorBlockCenter at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hrad, hah⟩ := hchk
  have hh0 : 0 ≤ h := le_trans hbox.2.2.2.2.2.2.1 hinB.1
  have hd20 : 0 ≤ d2 := le_trans hbox.2.2.2.2.2.2.2.2.1 hinB.2.2.1
  have hd30 : 0 ≤ d3 := le_trans hbox.2.2.2.2.2.2.2.2.2.2.1 hinB.2.2.2.2.1
  have hrad_r : h + 2 * d2 + 3 * d3 ≤ 9 / 25 := by
    have h1 := (qLe_iff (boxRadQ_valid hbox) qConst_valid.2.2.2.2.2.2.2.2.2.1).mp hrad
    rw [boxRadQ_toReal hbox, qCenterR_toReal] at h1
    linarith [hinB.2.1, hinB.2.2.2.1, hinB.2.2.2.2.2]
  have hah_v := aClampQ_valid hbox.2.1 hbox.2.2.2.1 hbox.2.2.2.2.2.1
  have ha_le : aOf h d2 d3 ≤ 7 / 25 := by
    have h1 := (qLe_iff hah_v qConst_valid.2.2.2.2.2.2.2.2.1).mp hah
    rw [aClampQ_toReal hbox.2.1 hbox.2.2.2.1 hbox.2.2.2.2.2.1, qSeven25_toReal] at h1
    have h2 : aOf h d2 d3 ≤ aOf box.h1.toReal box.d21.toReal box.d31.toReal := by
      unfold aOf; exact min_le_min (by linarith [hinB.2.1, hinB.2.2.2.1, hinB.2.2.2.2.2]) le_rfl
    linarith
  have hc1_le : c1Of d2 d3 ≤ aOf h d2 d3 := by
    unfold c1Of aOf; exact min_le_min (by linarith) le_rfl
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hpS.1.2
  have hp0 : p 0 ≤ 7 / 25 := le_trans hpS.2.1 (le_trans hc1_le ha_le)
  have hp1 : p 1 ≤ 7 / 25 := le_trans hpS.2.2.1 ha_le
  have hp2 : p 2 ≤ 7 / 25 := le_trans hpS.2.2.2.1 ha_le
  have hp3 : p 3 ≤ 7 / 25 := le_trans hpS.2.2.2.2 ha_le
  refine part4_giant_origin_center_ball hh0 hd20 hd30 hrad_r hpS.toAdapt ?_ hg
  intro j; rw [abs_le]
  match j with
  | 0 | 1 | 2 | 3 => constructor <;> linarith

/-! #### Part 7b: Validity & Coverage of Tetrahedron and Prism Splits -/

private lemma tet4Q_get_valid {t : Tet4Q} (ht : PieceShape.Valid (.tet t)) (i : Fin 4) :
    (t.get i).Valid := by
  fin_cases i
  · exact ht.1
  · exact ht.2.1
  · exact ht.2.2.1
  · exact ht.2.2.2

private lemma tet4Q_set_valid {t : Tet4Q} (ht : PieceShape.Valid (.tet t)) (i : Fin 4)
    {w : VMapQ} (hw : w.Valid) : PieceShape.Valid (.tet (t.set i w)) := by
  fin_cases i
  · exact ⟨hw, ht.2.1, ht.2.2.1, ht.2.2.2⟩
  · exact ⟨ht.1, hw, ht.2.2.1, ht.2.2.2⟩
  · exact ⟨ht.1, ht.2.1, hw, ht.2.2.2⟩
  · exact ⟨ht.1, ht.2.1, ht.2.2.1, hw⟩

lemma splitTet4Q_valid {t : Tet4Q} (ht : PieceShape.Valid (.tet t)) (ui uj : Fin 4) :
    PieceShape.Valid (.tet (splitTet4Q t ui uj).1) ∧
    PieceShape.Valid (.tet (splitTet4Q t ui uj).2) := by
  have hm := midVMapQ_valid (tet4Q_get_valid ht ui) (tet4Q_get_valid ht uj)
  exact ⟨tet4Q_set_valid ht uj hm, tet4Q_set_valid ht ui hm⟩

lemma splitTet4Q_cover {t : Tet4Q} (ht : PieceShape.Valid (.tet t)) {ui uj : Fin 4} (hne : ui ≠ uj)
    {c1 a : ℝ} {p : Fin 4 → ℝ} (hin : InPieceShape (.tet t) c1 a p) :
    InPieceShape (.tet (splitTet4Q t ui uj).1) c1 a p ∨
    InPieceShape (.tet (splitTet4Q t ui uj).2) c1 a p := by
  obtain ⟨w, hw0, hws, hp⟩ := hin
  have hget : ∀ k : Fin 4,
      (![evalVMapReal t.v0 c1 a, evalVMapReal t.v1 c1 a,
         evalVMapReal t.v2 c1 a, evalVMapReal t.v3 c1 a] : Fin 4 → Fin 4 → ℝ) k =
      evalVMapReal (t.get k) c1 a := by
    intro k; fin_cases k <;> rfl
  have hset_eq : ∀ (r : Fin 4) (m : VMapQ) (k j : Fin 4),
      (![evalVMapReal (t.set r m).v0 c1 a, evalVMapReal (t.set r m).v1 c1 a,
         evalVMapReal (t.set r m).v2 c1 a, evalVMapReal (t.set r m).v3 c1 a] : Fin 4 → Fin 4 → ℝ) k j =
      if k = r then evalVMapReal m c1 a j else evalVMapReal (t.get k) c1 a j := by
    intro r m k j; fin_cases r <;> fin_cases k <;> rfl
  by_cases hcmp : w uj ≤ w ui
  · left
    let w' : Fin 4 → ℝ := fun k =>
      if k = ui then w ui - w uj else if k = uj then 2 * w uj else w k
    refine ⟨w', ?_, ?_, ?_⟩
    · intro k; dsimp only [w']; split_ifs <;> linarith [hw0 k, hw0 uj]
    · have hsum_diff : ∑ k : Fin 4, w' k = ∑ k : Fin 4, w k := by
        rw [← Finset.add_sum_erase _ w' (Finset.mem_univ ui),
            ← Finset.add_sum_erase _ w' (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ uj⟩),
            ← Finset.add_sum_erase _ w (Finset.mem_univ ui),
            ← Finset.add_sum_erase _ w (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ uj⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase ui).erase uj, w' k =
            ∑ k ∈ (Finset.univ.erase ui).erase uj, w k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : k ≠ uj := (Finset.mem_erase.mp hk).1
          have hki : k ≠ ui := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [w', hki, hkj]
        rw [hrest]; simp only [w', ite_true, hne.symm, ite_false]; ring
      rw [hsum_diff, hws]
    · intro j; rw [hp j]
      dsimp only [splitTet4Q]
      simp_rw [hget, hset_eq, evalVMapReal_mid (tet4Q_get_valid ht ui) (tet4Q_get_valid ht uj) c1 a]
      rw [← Finset.add_sum_erase _ (fun r => w r * evalVMapReal (t.get r) c1 a j) (Finset.mem_univ ui),
          ← Finset.add_sum_erase _ (fun r => w r * evalVMapReal (t.get r) c1 a j)
              (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ uj⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ ui),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ uj⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase ui).erase uj,
            w' k * (if k = uj then (evalVMapReal (t.get ui) c1 a j + evalVMapReal (t.get uj) c1 a j) / 2
                    else evalVMapReal (t.get k) c1 a j) =
          ∑ k ∈ (Finset.univ.erase ui).erase uj, w k * evalVMapReal (t.get k) c1 a j := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k ≠ uj := (Finset.mem_erase.mp hk).1
        have hki : k ≠ ui := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [w', hki, hkj]
      rw [hrest]; simp only [w', ite_true, hne, hne.symm, ite_false]; ring
  · right
    push Not at hcmp
    let w' : Fin 4 → ℝ := fun k =>
      if k = uj then w uj - w ui else if k = ui then 2 * w ui else w k
    refine ⟨w', ?_, ?_, ?_⟩
    · intro k; dsimp only [w']; split_ifs <;> linarith [hw0 k, hw0 ui]
    · have hsum_diff : ∑ k : Fin 4, w' k = ∑ k : Fin 4, w k := by
        rw [← Finset.add_sum_erase _ w' (Finset.mem_univ ui),
            ← Finset.add_sum_erase _ w' (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ uj⟩),
            ← Finset.add_sum_erase _ w (Finset.mem_univ ui),
            ← Finset.add_sum_erase _ w (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ uj⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase ui).erase uj, w' k =
            ∑ k ∈ (Finset.univ.erase ui).erase uj, w k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : k ≠ uj := (Finset.mem_erase.mp hk).1
          have hki : k ≠ ui := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [w', hki, hkj]
        rw [hrest]; simp only [w', ite_true, hne, ite_false]; ring
      rw [hsum_diff, hws]
    · intro j; rw [hp j]
      dsimp only [splitTet4Q]
      simp_rw [hget, hset_eq, evalVMapReal_mid (tet4Q_get_valid ht ui) (tet4Q_get_valid ht uj) c1 a]
      rw [← Finset.add_sum_erase _ (fun r => w r * evalVMapReal (t.get r) c1 a j) (Finset.mem_univ ui),
          ← Finset.add_sum_erase _ (fun r => w r * evalVMapReal (t.get r) c1 a j)
              (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ uj⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ ui),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ uj⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase ui).erase uj,
            w' k * (if k = ui then (evalVMapReal (t.get ui) c1 a j + evalVMapReal (t.get uj) c1 a j) / 2
                    else evalVMapReal (t.get k) c1 a j) =
          ∑ k ∈ (Finset.univ.erase ui).erase uj, w k * evalVMapReal (t.get k) c1 a j := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k ≠ uj := (Finset.mem_erase.mp hk).1
        have hki : k ≠ ui := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [w', hki, hkj]
      rw [hrest]; simp only [w', ite_true, hne, hne.symm, ite_false]; ring

lemma splitPrism6TQ_valid {pr : Prism6Q} (hpr : PieceShape.Valid (.prism pr)) :
    PieceShape.Valid (.prism (splitPrism6TQ pr).1) ∧
    PieceShape.Valid (.prism (splitPrism6TQ pr).2) := by
  have hm0 := midVMapQ_valid hpr.1 hpr.2.2.2.1
  have hm1 := midVMapQ_valid hpr.2.1 hpr.2.2.2.2.1
  have hm2 := midVMapQ_valid hpr.2.2.1 hpr.2.2.2.2.2
  exact ⟨⟨hpr.1, hpr.2.1, hpr.2.2.1, hm0, hm1, hm2⟩,
         ⟨hm0, hm1, hm2, hpr.2.2.2.1, hpr.2.2.2.2.1, hpr.2.2.2.2.2⟩⟩

lemma splitPrism6TQ_cover {pr : Prism6Q} (hpr : PieceShape.Valid (.prism pr))
    {c1 a : ℝ} {p : Fin 4 → ℝ} (hin : InPieceShape (.prism pr) c1 a p) :
    InPieceShape (.prism (splitPrism6TQ pr).1) c1 a p ∨
    InPieceShape (.prism (splitPrism6TQ pr).2) c1 a p := by
  obtain ⟨t, w0, w1, w2, ht0, ht1, hw0, hw1, hw2, hws, hp⟩ := hin
  have hm0 := evalVMapReal_mid hpr.1 hpr.2.2.2.1 c1 a
  have hm1 := evalVMapReal_mid hpr.2.1 hpr.2.2.2.2.1 c1 a
  have hm2 := evalVMapReal_mid hpr.2.2.1 hpr.2.2.2.2.2 c1 a
  by_cases ht : t ≤ 1 / 2
  · left
    refine ⟨2 * t, w0, w1, w2, by linarith, by linarith, hw0, hw1, hw2, hws, fun j => ?_⟩
    rw [hp j]
    simp only [splitPrism6TQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hm0, hm1, hm2]
    ring
  · right
    refine ⟨2 * t - 1, w0, w1, w2, by linarith, by linarith, hw0, hw1, hw2, hws, fun j => ?_⟩
    rw [hp j]
    simp only [splitPrism6TQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hm0, hm1, hm2]
    ring

private lemma prism6Q_getB_valid {pr : Prism6Q} (hpr : PieceShape.Valid (.prism pr)) (i : Fin 3) :
    (pr.getB i).Valid := by
  fin_cases i; exact hpr.1; exact hpr.2.1; exact hpr.2.2.1

private lemma prism6Q_getT_valid {pr : Prism6Q} (hpr : PieceShape.Valid (.prism pr)) (i : Fin 3) :
    (pr.getT i).Valid := by
  fin_cases i; exact hpr.2.2.2.1; exact hpr.2.2.2.2.1; exact hpr.2.2.2.2.2

private lemma prism6Q_setPair_valid {pr : Prism6Q} (hpr : PieceShape.Valid (.prism pr)) (i : Fin 3)
    {mb mt : VMapQ} (hb : mb.Valid) (ht : mt.Valid) :
    PieceShape.Valid (.prism (pr.setPair i mb mt)) := by
  fin_cases i
  · exact ⟨hb, hpr.2.1, hpr.2.2.1, ht, hpr.2.2.2.2.1, hpr.2.2.2.2.2⟩
  · exact ⟨hpr.1, hb, hpr.2.2.1, hpr.2.2.2.1, ht, hpr.2.2.2.2.2⟩
  · exact ⟨hpr.1, hpr.2.1, hb, hpr.2.2.2.1, hpr.2.2.2.2.1, ht⟩

lemma splitPrism6EQ_valid {pr : Prism6Q} (hpr : PieceShape.Valid (.prism pr)) (ui uj : Fin 3) :
    PieceShape.Valid (.prism (splitPrism6EQ pr ui uj).1) ∧
    PieceShape.Valid (.prism (splitPrism6EQ pr ui uj).2) := by
  have hmb := midVMapQ_valid (prism6Q_getB_valid hpr ui) (prism6Q_getB_valid hpr uj)
  have hmt := midVMapQ_valid (prism6Q_getT_valid hpr ui) (prism6Q_getT_valid hpr uj)
  exact ⟨prism6Q_setPair_valid hpr uj hmb hmt, prism6Q_setPair_valid hpr ui hmb hmt⟩

private lemma prism6Q_getB_0 (p : Prism6Q) : p.getB 0 = p.b0 := rfl
private lemma prism6Q_getB_1 (p : Prism6Q) : p.getB 1 = p.b1 := rfl
private lemma prism6Q_getB_2 (p : Prism6Q) : p.getB 2 = p.b2 := rfl
private lemma prism6Q_getT_0 (p : Prism6Q) : p.getT 0 = p.t0 := rfl
private lemma prism6Q_getT_1 (p : Prism6Q) : p.getT 1 = p.t1 := rfl
private lemma prism6Q_getT_2 (p : Prism6Q) : p.getT 2 = p.t2 := rfl
private lemma prism6Q_setPair_0 (p : Prism6Q) (mb mt : VMapQ) : p.setPair 0 mb mt = { p with b0 := mb, t0 := mt } := rfl
private lemma prism6Q_setPair_1 (p : Prism6Q) (mb mt : VMapQ) : p.setPair 1 mb mt = { p with b1 := mb, t1 := mt } := rfl
private lemma prism6Q_setPair_2 (p : Prism6Q) (mb mt : VMapQ) : p.setPair 2 mb mt = { p with b2 := mb, t2 := mt } := rfl

lemma splitPrism6EQ_cover {pr : Prism6Q} (hpr : PieceShape.Valid (.prism pr)) {ui uj : Fin 3}
    (hne : ui ≠ uj) {c1 a : ℝ} {p : Fin 4 → ℝ} (hin : InPieceShape (.prism pr) c1 a p) :
    InPieceShape (.prism (splitPrism6EQ pr ui uj).1) c1 a p ∨
    InPieceShape (.prism (splitPrism6EQ pr ui uj).2) c1 a p := by
  obtain ⟨t, w0, w1, w2, ht0, ht1, hw0, hw1, hw2, hws, hp⟩ := hin
  match ui, uj with
  | 0, 0 | 1, 1 | 2, 2 => exact False.elim (hne rfl)
  | 0, 1 =>
    by_cases hcmp : w1 ≤ w0
    · left; refine ⟨t, w0 - w1, 2 * w1, w2, ht0, ht1, by linarith, by linarith, hw2, by linarith, fun j => ?_⟩
      rw [hp j]; simp only [splitPrism6EQ, prism6Q_getB_0, prism6Q_getB_1, prism6Q_getT_0, prism6Q_getT_1,
        prism6Q_setPair_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [evalVMapReal_mid hpr.1 hpr.2.1, evalVMapReal_mid hpr.2.2.2.1 hpr.2.2.2.2.1]; ring
    · right; refine ⟨t, 2 * w0, w1 - w0, w2, ht0, ht1, by linarith, by linarith, hw2, by linarith, fun j => ?_⟩
      rw [hp j]; simp only [splitPrism6EQ, prism6Q_getB_0, prism6Q_getB_1, prism6Q_getT_0, prism6Q_getT_1,
        prism6Q_setPair_0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [evalVMapReal_mid hpr.1 hpr.2.1, evalVMapReal_mid hpr.2.2.2.1 hpr.2.2.2.2.1]; ring
  | 0, 2 =>
    by_cases hcmp : w2 ≤ w0
    · left; refine ⟨t, w0 - w2, w1, 2 * w2, ht0, ht1, by linarith, hw1, by linarith, by linarith, fun j => ?_⟩
      rw [hp j]; simp only [splitPrism6EQ, prism6Q_getB_0, prism6Q_getB_2, prism6Q_getT_0, prism6Q_getT_2,
        prism6Q_setPair_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [evalVMapReal_mid hpr.1 hpr.2.2.1, evalVMapReal_mid hpr.2.2.2.1 hpr.2.2.2.2.2]; ring
    · right; refine ⟨t, 2 * w0, w1, w2 - w0, ht0, ht1, by linarith, hw1, by linarith, by linarith, fun j => ?_⟩
      rw [hp j]; simp only [splitPrism6EQ, prism6Q_getB_0, prism6Q_getB_2, prism6Q_getT_0, prism6Q_getT_2,
        prism6Q_setPair_0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [evalVMapReal_mid hpr.1 hpr.2.2.1, evalVMapReal_mid hpr.2.2.2.1 hpr.2.2.2.2.2]; ring
  | 1, 0 =>
    by_cases hcmp : w0 ≤ w1
    · left; refine ⟨t, 2 * w0, w1 - w0, w2, ht0, ht1, by linarith, by linarith, hw2, by linarith, fun j => ?_⟩
      rw [hp j]; simp only [splitPrism6EQ, prism6Q_getB_0, prism6Q_getB_1, prism6Q_getT_0, prism6Q_getT_1,
        prism6Q_setPair_0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [evalVMapReal_mid hpr.2.1 hpr.1, evalVMapReal_mid hpr.2.2.2.2.1 hpr.2.2.2.1]; ring
    · right; refine ⟨t, w0 - w1, 2 * w1, w2, ht0, ht1, by linarith, by linarith, hw2, by linarith, fun j => ?_⟩
      rw [hp j]; simp only [splitPrism6EQ, prism6Q_getB_0, prism6Q_getB_1, prism6Q_getT_0, prism6Q_getT_1,
        prism6Q_setPair_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [evalVMapReal_mid hpr.2.1 hpr.1, evalVMapReal_mid hpr.2.2.2.2.1 hpr.2.2.2.1]; ring
  | 1, 2 =>
    by_cases hcmp : w2 ≤ w1
    · left; refine ⟨t, w0, w1 - w2, 2 * w2, ht0, ht1, hw0, by linarith, by linarith, by linarith, fun j => ?_⟩
      rw [hp j]; simp only [splitPrism6EQ, prism6Q_getB_1, prism6Q_getB_2, prism6Q_getT_1, prism6Q_getT_2,
        prism6Q_setPair_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [evalVMapReal_mid hpr.2.1 hpr.2.2.1, evalVMapReal_mid hpr.2.2.2.2.1 hpr.2.2.2.2.2]; ring
    · right; refine ⟨t, w0, 2 * w1, w2 - w1, ht0, ht1, hw0, by linarith, by linarith, by linarith, fun j => ?_⟩
      rw [hp j]; simp only [splitPrism6EQ, prism6Q_getB_1, prism6Q_getB_2, prism6Q_getT_1, prism6Q_getT_2,
        prism6Q_setPair_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [evalVMapReal_mid hpr.2.1 hpr.2.2.1, evalVMapReal_mid hpr.2.2.2.2.1 hpr.2.2.2.2.2]; ring
  | 2, 0 =>
    by_cases hcmp : w0 ≤ w2
    · left; refine ⟨t, 2 * w0, w1, w2 - w0, ht0, ht1, by linarith, hw1, by linarith, by linarith, fun j => ?_⟩
      rw [hp j]; simp only [splitPrism6EQ, prism6Q_getB_0, prism6Q_getB_2, prism6Q_getT_0, prism6Q_getT_2,
        prism6Q_setPair_0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [evalVMapReal_mid hpr.2.2.1 hpr.1, evalVMapReal_mid hpr.2.2.2.2.2 hpr.2.2.2.1]; ring
    · right; refine ⟨t, w0 - w2, w1, 2 * w2, ht0, ht1, by linarith, hw1, by linarith, by linarith, fun j => ?_⟩
      rw [hp j]; simp only [splitPrism6EQ, prism6Q_getB_0, prism6Q_getB_2, prism6Q_getT_0, prism6Q_getT_2,
        prism6Q_setPair_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [evalVMapReal_mid hpr.2.2.1 hpr.1, evalVMapReal_mid hpr.2.2.2.2.2 hpr.2.2.2.1]; ring
  | 2, 1 =>
    by_cases hcmp : w1 ≤ w2
    · left; refine ⟨t, w0, 2 * w1, w2 - w1, ht0, ht1, hw0, by linarith, by linarith, by linarith, fun j => ?_⟩
      rw [hp j]; simp only [splitPrism6EQ, prism6Q_getB_1, prism6Q_getB_2, prism6Q_getT_1, prism6Q_getT_2,
        prism6Q_setPair_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [evalVMapReal_mid hpr.2.2.1 hpr.2.1, evalVMapReal_mid hpr.2.2.2.2.2 hpr.2.2.2.2.1]; ring
    · right; refine ⟨t, w0, w1 - w2, 2 * w2, ht0, ht1, hw0, by linarith, by linarith, by linarith, fun j => ?_⟩
      rw [hp j]; simp only [splitPrism6EQ, prism6Q_getB_1, prism6Q_getB_2, prism6Q_getT_1, prism6Q_getT_2,
        prism6Q_setPair_2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [evalVMapReal_mid hpr.2.2.1 hpr.2.1, evalVMapReal_mid hpr.2.2.2.2.2 hpr.2.2.2.2.1]; ring

/-! #### Part 7c: Soundness of Recursive `checkInteriorPiece` -/

/-- **Main Part 7 Piece Soundness Theorem:**
If `checkInteriorPiece regime dLam dF tr sh box = true` on a valid `sh` and `box`, then EVERY point
`(h, d2, d3) ∈ box` and `p ∈ InS1Adapt ∩ InRegime ∩ InPieceShape` satisfies `Phi4 ≥ 3/32`! -/
theorem checkInteriorPiece_sound {regime : Nat} {dLam dF : Int} (tr : InteriorTree) :
    ∀ (sh : PieceShape) (box : Box3Q),
      sh.Valid → box.Valid →
      checkInteriorPiece regime dLam dF tr sh box = true →
      ∀ {h d2 d3 : ℝ} {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ},
        InBox3Q box h d2 d3 →
        InS1Adapt h d2 d3 p →
        InRegime regime (c1Of d2 d3) (aOf h d2 d3) →
        InPieceShape sh (c1Of d2 d3) (aOf h d2 d3) p →
        UnitGap M →
        (3 / 32 : ℝ) ≤ Phi4 (muOfGaps h d2 d3) p M := by
  induction tr with
  | empty =>
    intro sh box _ hbox hchk h d2 d3 p M hinB _ hreg _ _
    exact False.elim (checkInteriorEmpty_sound hbox hchk hinB hreg)
  | center =>
    intro sh box hsh hbox hchk h d2 d3 p M hinB hpS _ hinP hg
    exact checkInteriorCenter_sound hsh hbox hchk hinB hpS hinP hg
  | dual d =>
    intro sh box hsh hbox hchk h d2 d3 p M hinB hpS _ hinP hg
    exact verifyInteriorDual_sound hsh hbox hchk hinB hpS.1 hinP hg
  | splitPT l r ihl ihr =>
    intro sh box hsh hbox hchk h d2 d3 p M hinB hpS hreg hinP hg
    cases sh with
    | tet t => simp [checkInteriorPiece] at hchk
    | prism pr =>
      simp only [checkInteriorPiece, Bool.and_eq_true] at hchk
      have ⟨hv1, hv2⟩ := splitPrism6TQ_valid hsh
      rcases splitPrism6TQ_cover hsh hinP with h1 | h2
      · exact ihl _ _ hv1 hbox hchk.1 hinB hpS hreg h1 hg
      · exact ihr _ _ hv2 hbox hchk.2 hinB hpS hreg h2 hg
  | splitTet ui uj l r ihl ihr =>
    intro sh box hsh hbox hchk h d2 d3 p M hinB hpS hreg hinP hg
    cases sh with
    | prism pr => simp [checkInteriorPiece] at hchk
    | tet t =>
      simp only [checkInteriorPiece, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have ⟨hv1, hv2⟩ := splitTet4Q_valid hsh ui uj
      rcases splitTet4Q_cover hsh hchk.1 hinP with h1 | h2
      · exact ihl _ _ hv1 hbox hchk.2.1 hinB hpS hreg h1 hg
      · exact ihr _ _ hv2 hbox hchk.2.2 hinB hpS hreg h2 hg
  | splitPE ui uj l r ihl ihr =>
    intro sh box hsh hbox hchk h d2 d3 p M hinB hpS hreg hinP hg
    cases sh with
    | tet t => simp [checkInteriorPiece] at hchk
    | prism pr =>
      simp only [checkInteriorPiece, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have ⟨hv1, hv2⟩ := splitPrism6EQ_valid hsh ui uj
      rcases splitPrism6EQ_cover hsh hchk.1 hinP with h1 | h2
      · exact ihl _ _ hv1 hbox hchk.2.1 hinB hpS hreg h1 hg
      · exact ihr _ _ hv2 hbox hchk.2.2 hinB hpS hreg h2 hg
  | splitH l r ihl ihr =>
    intro sh box hsh hbox hchk h d2 d3 p M hinB hpS hreg hinP hg
    simp only [checkInteriorPiece, Bool.and_eq_true] at hchk
    have ⟨hb1, hb2⟩ := splitBoxH_valid hbox
    rcases splitBoxH_cover hbox hinB with h1 | h2
    · exact ihl _ _ hsh hb1 hchk.1 h1 hpS hreg hinP hg
    · exact ihr _ _ hsh hb2 hchk.2 h2 hpS hreg hinP hg
  | splitD2 l r ihl ihr =>
    intro sh box hsh hbox hchk h d2 d3 p M hinB hpS hreg hinP hg
    simp only [checkInteriorPiece, Bool.and_eq_true] at hchk
    have ⟨hb1, hb2⟩ := splitBoxD2_valid hbox
    rcases splitBoxD2_cover hbox hinB with h1 | h2
    · exact ihl _ _ hsh hb1 hchk.1 h1 hpS hreg hinP hg
    · exact ihr _ _ hsh hb2 hchk.2 h2 hpS hreg hinP hg
  | splitD3 l r ihl ihr =>
    intro sh box hsh hbox hchk h d2 d3 p M hinB hpS hreg hinP hg
    simp only [checkInteriorPiece, Bool.and_eq_true] at hchk
    have ⟨hb1, hb2⟩ := splitBoxD3_valid hbox
    rcases splitBoxD3_cover hbox hinB with h1 | h2
    · exact ihl _ _ hsh hb1 hchk.1 h1 hpS hreg hinP hg
    · exact ihr _ _ hsh hb2 hchk.2 h2 hpS hreg hinP hg

/-! #### Part 7d: Root 3-Regime Parametrized Prism Tiling & `checkInteriorBlock_sound` -/

private lemma mkVec4Q_valid (a0 a1 a2 a3 : Int) : (mkVec4Q a0 a1 a2 a3).Valid :=
  ⟨qOfInt_valid a0, qOfInt_valid a1, qOfInt_valid a2, qOfInt_valid a3⟩

private lemma vmap_root_valid :
    vmV1.Valid ∧ vmV2.Valid ∧ vmV3.Valid ∧ vmV4.Valid ∧
    vmU2.Valid ∧ vmU3.Valid ∧ vmU4.Valid ∧
    vmQ2.Valid ∧ vmQ3.Valid ∧ vmQ4.Valid ∧
    vmZ1.Valid ∧ vmZ2.Valid ∧ vmZ3.Valid ∧ vmZ4.Valid ∧ vmZ5.Valid ∧ vmZ6.Valid := by
  refine ⟨⟨mkVec4Q_valid .., mkVec4Q_valid .., mkVec4Q_valid ..⟩,
    ⟨mkVec4Q_valid .., mkVec4Q_valid .., mkVec4Q_valid ..⟩,
    ⟨mkVec4Q_valid .., mkVec4Q_valid .., mkVec4Q_valid ..⟩,
    ⟨mkVec4Q_valid .., mkVec4Q_valid .., mkVec4Q_valid ..⟩,
    ⟨mkVec4Q_valid .., mkVec4Q_valid .., mkVec4Q_valid ..⟩,
    ⟨mkVec4Q_valid .., mkVec4Q_valid .., mkVec4Q_valid ..⟩,
    ⟨mkVec4Q_valid .., mkVec4Q_valid .., mkVec4Q_valid ..⟩,
    ⟨mkVec4Q_valid .., mkVec4Q_valid .., mkVec4Q_valid ..⟩,
    ⟨mkVec4Q_valid .., mkVec4Q_valid .., mkVec4Q_valid ..⟩,
    ⟨mkVec4Q_valid .., mkVec4Q_valid .., mkVec4Q_valid ..⟩,
    ⟨mkVec4Q_valid .., mkVec4Q_valid .., mkVec4Q_valid ..⟩,
    ⟨mkVec4Q_valid .., mkVec4Q_valid .., mkVec4Q_valid ..⟩,
    ⟨mkVec4Q_valid .., mkVec4Q_valid .., mkVec4Q_valid ..⟩,
    ⟨mkVec4Q_valid .., mkVec4Q_valid .., mkVec4Q_valid ..⟩,
    ⟨mkVec4Q_valid .., mkVec4Q_valid .., mkVec4Q_valid ..⟩,
    ⟨mkVec4Q_valid .., mkVec4Q_valid .., mkVec4Q_valid ..⟩⟩

private lemma evalVMapReal_mkVec4Q (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1_ c2 c3 : Int) (c1 a : ℝ) :
    evalVMapReal ⟨mkVec4Q a0 a1 a2 a3, mkVec4Q b0 b1 b2 b3, mkVec4Q c0 c1_ c2 c3⟩ c1 a =
    ![(a0 : ℝ) + c1 * (b0 : ℝ) + a * (c0 : ℝ),
      (a1 : ℝ) + c1 * (b1 : ℝ) + a * (c1_ : ℝ),
      (a2 : ℝ) + c1 * (b2 : ℝ) + a * (c2 : ℝ),
      (a3 : ℝ) + c1 * (b3 : ℝ) + a * (c3 : ℝ)] := by
  ext j
  match j with
  | 0 | 1 | 2 | 3 => simp [evalVMapReal, mkVec4Q, qOfInt, Q.toReal]; ring

private lemma eval_vmV1 (c1 a : ℝ) : evalVMapReal vmV1 c1 a = intV1 c1 a := by
  rw [vmV1, evalVMapReal_mkVec4Q]; ext j; fin_cases j <;> dsimp [intV1] <;> push_cast <;> ring
private lemma eval_vmV2 (c1 a : ℝ) : evalVMapReal vmV2 c1 a = intV2 c1 a := by
  rw [vmV2, evalVMapReal_mkVec4Q]; ext j; fin_cases j <;> dsimp [intV2] <;> push_cast <;> ring
private lemma eval_vmV3 (c1 a : ℝ) : evalVMapReal vmV3 c1 a = intV3 c1 a := by
  rw [vmV3, evalVMapReal_mkVec4Q]; ext j; fin_cases j <;> dsimp [intV3] <;> push_cast <;> ring
private lemma eval_vmV4 (c1 a : ℝ) : evalVMapReal vmV4 c1 a = intV4 c1 a := by
  rw [vmV4, evalVMapReal_mkVec4Q]; ext j; fin_cases j <;> dsimp [intV4] <;> push_cast <;> ring
private lemma eval_vmU2 (c1 a : ℝ) : evalVMapReal vmU2 c1 a = intU2 c1 a := by
  rw [vmU2, evalVMapReal_mkVec4Q]; ext j; fin_cases j <;> dsimp [intU2] <;> push_cast <;> ring
private lemma eval_vmU3 (c1 a : ℝ) : evalVMapReal vmU3 c1 a = intU3 c1 a := by
  rw [vmU3, evalVMapReal_mkVec4Q]; ext j; fin_cases j <;> dsimp [intU3] <;> push_cast <;> ring
private lemma eval_vmU4 (c1 a : ℝ) : evalVMapReal vmU4 c1 a = intU4 c1 a := by
  rw [vmU4, evalVMapReal_mkVec4Q]; ext j; fin_cases j <;> dsimp [intU4] <;> push_cast <;> ring
private lemma eval_vmQ2 (c1 a : ℝ) : evalVMapReal vmQ2 c1 a = intQ2 c1 a := by
  rw [vmQ2, evalVMapReal_mkVec4Q]; ext j; fin_cases j <;> dsimp [intQ2] <;> push_cast <;> ring
private lemma eval_vmQ3 (c1 a : ℝ) : evalVMapReal vmQ3 c1 a = intQ3 c1 a := by
  rw [vmQ3, evalVMapReal_mkVec4Q]; ext j; fin_cases j <;> dsimp [intQ3] <;> push_cast <;> ring
private lemma eval_vmQ4 (c1 a : ℝ) : evalVMapReal vmQ4 c1 a = intQ4 c1 a := by
  rw [vmQ4, evalVMapReal_mkVec4Q]; ext j; fin_cases j <;> dsimp [intQ4] <;> push_cast <;> ring
private lemma eval_vmZ1 (c1 a : ℝ) : evalVMapReal vmZ1 c1 a = intZ1 c1 a := by
  rw [vmZ1, evalVMapReal_mkVec4Q]; ext j; fin_cases j <;> dsimp [intZ1] <;> push_cast <;> ring
private lemma eval_vmZ2 (c1 a : ℝ) : evalVMapReal vmZ2 c1 a = intZ2 c1 a := by
  rw [vmZ2, evalVMapReal_mkVec4Q]; ext j; fin_cases j <;> dsimp [intZ2] <;> push_cast <;> ring
private lemma eval_vmZ3 (c1 a : ℝ) : evalVMapReal vmZ3 c1 a = intZ3 c1 a := by
  rw [vmZ3, evalVMapReal_mkVec4Q]; ext j; fin_cases j <;> dsimp [intZ3] <;> push_cast <;> ring
private lemma eval_vmZ4 (c1 a : ℝ) : evalVMapReal vmZ4 c1 a = intZ4 c1 a := by
  rw [vmZ4, evalVMapReal_mkVec4Q]; ext j; fin_cases j <;> dsimp [intZ4] <;> push_cast <;> ring
private lemma eval_vmZ5 (c1 a : ℝ) : evalVMapReal vmZ5 c1 a = intZ5 c1 a := by
  rw [vmZ5, evalVMapReal_mkVec4Q]; ext j; fin_cases j <;> dsimp [intZ5] <;> push_cast <;> ring
private lemma eval_vmZ6 (c1 a : ℝ) : evalVMapReal vmZ6 c1 a = intZ6 c1 a := by
  rw [vmZ6, evalVMapReal_mkVec4Q]; ext j; fin_cases j <;> dsimp [intZ6] <;> push_cast <;> ring

/-- Bilinear prism version of `regime2_tiling` (preserves the exact `(t, w)` invariant required by
`splitPrism6TQ_cover` and `splitPrism6EQ_cover`). -/
private theorem regime2_inPrism {c1 a : ℝ} {p : Fin 4 → ℝ}
    (hc1_pos : 0 < c1) (ha_lo : 1 / 3 ≤ a)
    (hp : Simplex p) (h0 : p 0 ≤ c1) (h1 : p 1 ≤ a) (h2 : p 2 ≤ a) (h3 : p 3 ≤ a) :
    InPrism ![intU2 c1 a, intU3 c1 a, intU4 c1 a] ![intV2 c1 a, intV3 c1 a, intV4 c1 a] p := by
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.2
  let t : ℝ := p 0 / c1
  have ht0 : 0 ≤ t := div_nonneg (hp.1 0) hc1_pos.le
  have ht1 : t ≤ 1 := (div_le_one hc1_pos).mpr h0
  have htc : t * c1 = p 0 := div_mul_cancel₀ _ hc1_pos.ne'
  let D : ℝ := 3 * a + p 0 - 1
  by_cases hD0 : D = 0
  · have hp0 : p 0 = 0 := by dsimp only [D] at hD0; linarith [hp.1 0]
    have ht0_eq : t = 0 := by dsimp only [t]; rw [hp0, zero_div]
    refine ⟨t, 0, 0, 1, ht0, ht1, le_rfl, le_rfl, by norm_num, by norm_num, fun j => ?_⟩
    match j with
    | 0 | 1 | 2 | 3 =>
      simp only [intU2, intU3, intU4, intV2, intV3, intV4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      rw [ht0_eq]; dsimp only [D] at hD0; linarith
  · have hDpos : 0 < D := lt_of_le_of_ne (by dsimp only [D]; linarith [hp.1 0]) (Ne.symm hD0)
    refine ⟨t, (a - p 1) / D, (a - p 2) / D, (a - p 3) / D, ht0, ht1,
      div_nonneg (by linarith) hDpos.le, div_nonneg (by linarith) hDpos.le,
      div_nonneg (by linarith) hDpos.le, by field_simp [hDpos.ne']; dsimp only [D]; linarith, fun j => ?_⟩
    match j with
    | 0 =>
      simp only [intU2, intU3, intU4, intV2, intV3, intV4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hDpos.ne']; dsimp only [D]; linear_combination -(3 * a + p 0 - 1) * htc + t * c1 * hsum
    | 1 =>
      simp only [intU2, intU3, intU4, intV2, intV3, intV4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hDpos.ne']; dsimp only [D]; linear_combination (a - p 1) * htc + a * hsum
    | 2 =>
      simp only [intU2, intU3, intU4, intV2, intV3, intV4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hDpos.ne']; dsimp only [D]; linear_combination (a - p 2) * htc + a * hsum
    | 3 =>
      simp only [intU2, intU3, intU4, intV2, intV3, intV4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      field_simp [hDpos.ne']; dsimp only [D]; linear_combination (a - p 3) * htc + a * hsum

/-- Bilinear prism version of `regime3_tiling`. -/
private theorem regime3_inPrism {c1 a : ℝ} {p : Fin 4 → ℝ}
    (ha_lo : 1 / 3 ≤ a) (ha_lt : a < 1 / 2) (hca_lt : c1 + a < 1)
    (hp : Simplex p) (h0 : p 0 ≤ c1) (h1 : p 1 ≤ a) (h2 : p 2 ≤ a) (h3 : p 3 ≤ a) :
    InPrism ![intU2 c1 a, intU3 c1 a, intU4 c1 a] ![intQ2 c1 a, intQ3 c1 a, intQ4 c1 a] p ∨
    InPrism ![intQ4 c1 a, intQ4 c1 a, intQ2 c1 a] ![intZ1 c1 a, intZ2 c1 a, intZ3 c1 a] p ∨
    InPrism ![intQ4 c1 a, intQ2 c1 a, intQ2 c1 a] ![intZ1 c1 a, intZ3 c1 a, intZ4 c1 a] p ∨
    InPrism ![intQ4 c1 a, intQ2 c1 a, intQ3 c1 a] ![intZ1 c1 a, intZ4 c1 a, intZ5 c1 a] p ∨
    InPrism ![intQ4 c1 a, intQ3 c1 a, intQ3 c1 a] ![intZ1 c1 a, intZ5 c1 a, intZ6 c1 a] p := by
  have ha_pos : 0 < a := by linarith
  have hsum : p 0 + p 1 + p 2 + p 3 = 1 := by simpa [Fin.sum_univ_four] using hp.2
  have h1m2a_pos : 0 < 1 - 2 * a := by linarith
  by_cases hlow : p 0 ≤ 1 - 2 * a
  · left
    let t : ℝ := p 0 / (1 - 2 * a)
    have ht0 : 0 ≤ t := div_nonneg (hp.1 0) h1m2a_pos.le
    have ht1 : t ≤ 1 := (div_le_one h1m2a_pos).mpr hlow
    have htm : t * (1 - 2 * a) = p 0 := div_mul_cancel₀ _ h1m2a_pos.ne'
    let D : ℝ := 3 * a + p 0 - 1
    by_cases hD0 : D = 0
    · have hp0 : p 0 = 0 := by dsimp only [D] at hD0; linarith [hp.1 0]
      have ht0_eq : t = 0 := by dsimp only [t]; rw [hp0, zero_div]
      refine ⟨t, 0, 0, 1, ht0, ht1, le_rfl, le_rfl, by norm_num, by norm_num, fun j => ?_⟩
      match j with
      | 0 | 1 | 2 | 3 =>
        simp only [intU2, intU3, intU4, intQ2, intQ3, intQ4,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        rw [ht0_eq]; dsimp only [D] at hD0; linarith
    · have hDpos : 0 < D := lt_of_le_of_ne (by dsimp only [D]; linarith) (Ne.symm hD0)
      refine ⟨t, (a - p 1) / D, (a - p 2) / D, (a - p 3) / D, ht0, ht1,
        div_nonneg (by linarith) hDpos.le, div_nonneg (by linarith) hDpos.le,
        div_nonneg (by linarith) hDpos.le, by field_simp [hDpos.ne']; dsimp only [D]; linarith, fun j => ?_⟩
      match j with
      | 0 =>
        simp only [intU2, intU3, intU4, intQ2, intQ3, intQ4,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        field_simp [hDpos.ne']; dsimp only [D]; linear_combination -(3 * a + p 0 - 1) * htm + t * (1 - 2 * a) * hsum
      | 1 =>
        simp only [intU2, intU3, intU4, intQ2, intQ3, intQ4,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        field_simp [hDpos.ne']; dsimp only [D]; linear_combination (a - p 1) * htm + a * hsum
      | 2 =>
        simp only [intU2, intU3, intU4, intQ2, intQ3, intQ4,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        field_simp [hDpos.ne']; dsimp only [D]; linear_combination (a - p 2) * htm + a * hsum
      | 3 =>
        simp only [intU2, intU3, intU4, intQ2, intQ3, intQ4,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        field_simp [hDpos.ne']; dsimp only [D]; linear_combination (a - p 3) * htm + a * hsum
  · push Not at hlow
    have hgap : 0 < c1 + 2 * a - 1 := by linarith
    let t : ℝ := (p 0 - (1 - 2 * a)) / (c1 + 2 * a - 1)
    have ht0 : 0 < t := div_pos (by linarith) hgap
    have ht1 : t ≤ 1 := (div_le_one hgap).mpr (by linarith)
    have htm : t * (c1 + 2 * a - 1) = p 0 - (1 - 2 * a) := div_mul_cancel₀ _ hgap.ne'
    let r : ℝ := 1 - p 0 - a
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    have har_pos : 0 < a - r := by dsimp only [r]; linarith
    have hp123 : p 1 + p 2 + p 3 = a + r := by dsimp only [r]; linarith
    have h_p0 : (1 - t) * (1 - 2 * a) + t * c1 = p 0 := by linear_combination htm
    have h_r : (1 - t) * a + t * (1 - c1 - a) = r := by dsimp only [r]; linear_combination -htm
    have h_a : (1 - t) * a + t * a = a := by ring
    by_cases hline1 : a ^ 2 ≤ (a - r) * p 1 + a * p 2
    · right; left
      let w0 := (a - p 2) / (a - r)
      let w1 := ((a - r) * p 1 + a * p 2 - a ^ 2) / (r * (a - r))
      let w2 := p 3 / r
      refine ⟨t, w0, w1, w2, ht0.le, ht1,
        div_nonneg (by linarith) har_pos.le,
        div_nonneg (by linarith) (mul_nonneg hr_pos.le har_pos.le),
        div_nonneg (hp.1 3) hr_pos.le,
        by dsimp only [w0, w1, w2]; field_simp [hr_pos.ne', har_pos.ne']; linear_combination (a - r) * hp123,
        fun j => ?_⟩
      match j with
      | 0 =>
        simp only [intQ4, intQ2, intZ1, intZ2, intZ3, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [h_p0]; dsimp only [w0, w1, w2]; field_simp [hr_pos.ne', har_pos.ne']
        linear_combination -p 0 * (a - r) * hp123
      | 1 =>
        simp only [intQ4, intQ2, intZ1, intZ2, intZ3, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
        rw [h_a, h_r]; dsimp only [w0, w1, w2]; field_simp [hr_pos.ne', har_pos.ne']; ring
      | 2 =>
        simp only [intQ4, intQ2, intZ1, intZ2, intZ3, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [h_r, h_a]; dsimp only [w0, w1, w2]; field_simp [hr_pos.ne', har_pos.ne']
        linear_combination -a * (a - r) * hp123
      | 3 =>
        simp only [intQ4, intQ2, intZ1, intZ2, intZ3, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
        rw [h_r]; dsimp only [w0, w1, w2]; field_simp [hr_pos.ne', har_pos.ne']; ring
    · push Not at hline1
      by_cases hline2 : r ≤ p 2
      · right; right; left
        let w0 := p 1 / a
        let w1 := (p 2 - r) / (a - r)
        let w2 := (a ^ 2 - (a - r) * p 1 - a * p 2) / (a * (a - r))
        refine ⟨t, w0, w1, w2, ht0.le, ht1,
          div_nonneg (hp.1 1) ha_pos.le,
          div_nonneg (by linarith) har_pos.le,
          div_nonneg (by linarith) (mul_nonneg ha_pos.le har_pos.le),
          by dsimp only [w0, w1, w2]; field_simp [ha_pos.ne', har_pos.ne']; ring,
          fun j => ?_⟩
        match j with
        | 0 =>
          simp only [intQ4, intQ2, intZ1, intZ3, intZ4, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          rw [h_p0]; dsimp only [w0, w1, w2]; field_simp [ha_pos.ne', har_pos.ne']; ring
        | 1 =>
          simp only [intQ4, intQ2, intZ1, intZ3, intZ4, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
          rw [h_a]; dsimp only [w0, w1, w2]; field_simp [ha_pos.ne', har_pos.ne']
        | 2 =>
          simp only [intQ4, intQ2, intZ1, intZ3, intZ4, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          rw [h_r, h_a]; dsimp only [w0, w1, w2]; field_simp [ha_pos.ne', har_pos.ne']; ring
        | 3 =>
          simp only [intQ4, intQ2, intZ1, intZ3, intZ4, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
          rw [h_r, h_a]; dsimp only [w0, w1, w2]; field_simp [ha_pos.ne', har_pos.ne']
          linear_combination (a - r) * hp123
      · push Not at hline2
        by_cases hline3 : a * r ≤ a * p 2 + r * p 3
        · right; right; right; left
          let w0 := (a - p 3) / a
          let w1 := (a * p 2 + r * p 3 - a * r) / (a * r)
          let w2 := (r - p 2) / r
          refine ⟨t, w0, w1, w2, ht0.le, ht1,
            div_nonneg (by linarith) ha_pos.le,
            div_nonneg (by linarith) (mul_nonneg ha_pos.le hr_pos.le),
            div_nonneg (by linarith) hr_pos.le,
            by dsimp only [w0, w1, w2]; field_simp [ha_pos.ne', hr_pos.ne']; ring,
            fun j => ?_⟩
          match j with
          | 0 =>
            simp only [intQ4, intQ2, intQ3, intZ1, intZ4, intZ5, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            rw [h_p0]; dsimp only [w0, w1, w2]; field_simp [ha_pos.ne', hr_pos.ne']; ring
          | 1 =>
            simp only [intQ4, intQ2, intQ3, intZ1, intZ4, intZ5, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
            rw [h_a, h_r]; dsimp only [w0, w1, w2]; field_simp [ha_pos.ne', hr_pos.ne']
            linear_combination hp123
          | 2 =>
            simp only [intQ4, intQ2, intQ3, intZ1, intZ4, intZ5, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
            rw [h_r]; dsimp only [w0, w1, w2]; field_simp [ha_pos.ne', hr_pos.ne']; ring
          | 3 =>
            simp only [intQ4, intQ2, intQ3, intZ1, intZ4, intZ5, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
            rw [h_a]; dsimp only [w0, w1, w2]; field_simp [ha_pos.ne', hr_pos.ne']; ring
        · push Not at hline3
          right; right; right; right
          let w0 := p 2 / r
          let w1 := (a - p 1) / (a - r)
          let w2 := (a * r - a * p 2 - r * p 3) / (r * (a - r))
          refine ⟨t, w0, w1, w2, ht0.le, ht1,
            div_nonneg (hp.1 2) hr_pos.le,
            div_nonneg (by linarith) har_pos.le,
            div_nonneg (by linarith) (mul_nonneg hr_pos.le har_pos.le),
            by dsimp only [w0, w1, w2]; field_simp [hr_pos.ne', har_pos.ne']; linear_combination -r * hp123,
            fun j => ?_⟩
          match j with
          | 0 =>
            simp only [intQ4, intQ3, intZ1, intZ5, intZ6, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            rw [h_p0]; dsimp only [w0, w1, w2]; field_simp [hr_pos.ne', har_pos.ne']
            linear_combination p 0 * r * hp123
          | 1 =>
            simp only [intQ4, intQ3, intZ1, intZ5, intZ6, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            rw [h_a, h_r]; dsimp only [w0, w1, w2]; field_simp [hr_pos.ne', har_pos.ne']
            linear_combination a * r * hp123
          | 2 =>
            simp only [intQ4, intQ3, intZ1, intZ5, intZ6, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
            rw [h_r]; dsimp only [w0, w1, w2]; field_simp [hr_pos.ne', har_pos.ne']
          | 3 =>
            simp only [intQ4, intQ3, intZ1, intZ5, intZ6, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
            rw [h_a, h_r]; dsimp only [w0, w1, w2]; field_simp [hr_pos.ne', har_pos.ne']
            linear_combination a * hp123

/-- **Master Part 7 Block Soundness Theorem:**
If `checkInteriorBlock dLam dF blk box = true` on a valid `box`, then EVERY point `(h, d2, d3) ∈ box`
and EVERY interior allocation `p ∈ InS1Interior h d2 d3` satisfies `3 / 32 ≤ Phi4 (muOfGaps h d2 d3) p M`! -/
theorem checkInteriorBlock_sound {dLam dF : Int} {blk : InteriorBlock} {box : Box3Q}
    (hbox : box.Valid) (hchk : checkInteriorBlock dLam dF blk box = true)
    {h d2 d3 : ℝ} {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hinB : InBox3Q box h d2 d3) (hpS : InS1Interior h d2 d3 p) (hg : UnitGap M) :
    (3 / 32 : ℝ) ≤ Phi4 (muOfGaps h d2 d3) p M := by
  cases blk with
  | center =>
    exact checkInteriorBlockCenter_sound hbox hchk hinB hpS hg
  | regimes r1 r2 r3 =>
    unfold checkInteriorBlock at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hok1, hok2⟩, hok3⟩ := hchk
    have hh0 : 0 ≤ h := le_trans hbox.2.2.2.2.2.2.1 hinB.1
    have hd20 : 0 ≤ d2 := le_trans hbox.2.2.2.2.2.2.2.2.1 hinB.2.2.1
    have hd30 : 0 ≤ d3 := le_trans hbox.2.2.2.2.2.2.2.2.2.2.1 hinB.2.2.2.2.1
    have hc1_lo : 1 / 4 ≤ c1Of d2 d3 := by unfold c1Of; exact le_min (by linarith) (by norm_num)
    have hc1_le : c1Of d2 d3 ≤ aOf h d2 d3 := by unfold c1Of aOf; exact min_le_min (by linarith) le_rfl
    have ha_hi : aOf h d2 d3 ≤ 11 / 25 := min_le_right _ _
    have hc1l_v := c1ClampQ_valid hbox.2.2.1 hbox.2.2.2.2.1
    have hc1h_v := c1ClampQ_valid hbox.2.2.2.1 hbox.2.2.2.2.2.1
    have hal_v := aClampQ_valid hbox.1 hbox.2.2.1 hbox.2.2.2.2.1
    have hah_v := aClampQ_valid hbox.2.1 hbox.2.2.2.1 hbox.2.2.2.2.2.1
    have hc1l_le : (c1ClampQ box.d20 box.d30).toReal ≤ c1Of d2 d3 := by
      rw [c1ClampQ_toReal hbox.2.2.1 hbox.2.2.2.2.1]; unfold c1Of
      exact min_le_min (by linarith [hinB.2.2.1, hinB.2.2.2.2.1]) le_rfl
    have hc1_le_h : c1Of d2 d3 ≤ (c1ClampQ box.d21 box.d31).toReal := by
      rw [c1ClampQ_toReal hbox.2.2.2.1 hbox.2.2.2.2.2.1]; unfold c1Of
      exact min_le_min (by linarith [hinB.2.2.2.1, hinB.2.2.2.2.2]) le_rfl
    have hal_le : (aClampQ box.h0 box.d20 box.d30).toReal ≤ aOf h d2 d3 := by
      rw [aClampQ_toReal hbox.1 hbox.2.2.1 hbox.2.2.2.2.1]; unfold aOf
      exact min_le_min (by linarith [hinB.1, hinB.2.2.1, hinB.2.2.2.2.1]) le_rfl
    have ha_le_h : aOf h d2 d3 ≤ (aClampQ box.h1 box.d21 box.d31).toReal := by
      rw [aClampQ_toReal hbox.2.1 hbox.2.2.2.1 hbox.2.2.2.2.2.1]; unfold aOf
      exact min_le_min (by linarith [hinB.2.1, hinB.2.2.2.1, hinB.2.2.2.2.2]) le_rfl
    have hq3 := qConst_valid.2.2.2.1
    have hq1 := qConst_valid.2.1
    have hq2 := qOfInt_valid 2
    obtain ⟨hv1, hv2, hv3, hv4, hu2, hu3, hu4, hq2v, hq3v, hq4v, hz1, hz2, hz3, hz4, hz5, hz6⟩ := vmap_root_valid
    by_cases ha13 : aOf h d2 d3 ≤ 1 / 3
    · -- Regime 1!
      have hn1 : needRegime1 box = true := by
        unfold needRegime1
        exact (qLe_iff hal_v hq3).mpr (by rw [qThird_toReal]; linarith)
      simp only [hn1, ↓reduceIte] at hok1
      cases r1 with
      | none => simp at hok1
      | some tr =>
        have hin1 : InPieceShape pieceR1Q (c1Of d2 d3) (aOf h d2 d3) p := by
          simp only [InPieceShape, pieceR1Q, eval_vmV1, eval_vmV2, eval_vmV3, eval_vmV4]
          exact regime1_tiling hc1_lo (by linarith) ha13 hpS.1 hpS.2.1 hpS.2.2.1 hpS.2.2.2.1 hpS.2.2.2.2
        exact checkInteriorPiece_sound tr pieceR1Q box ⟨hv1, hv2, hv3, hv4⟩ hbox hok1 hinB hpS.toAdapt
          (by unfold InRegime; simpa using ha13) hin1 hg
    · push Not at ha13
      by_cases hsum1 : c1Of d2 d3 + 2 * aOf h d2 d3 ≤ 1
      · -- Regime 2!
        have hn2 : needRegime2 box = true := by
          unfold needRegime2
          simp only [Bool.and_eq_true]
          refine ⟨(qLe_iff hq3 hah_v).mpr (by rw [qThird_toReal]; linarith), ?_⟩
          have hsum_v := qAdd_valid hc1l_v (qMul_valid hq2 hal_v)
          refine (qLe_iff hsum_v hq1).mpr ?_
          rw [qOne_toReal, qAdd_toReal hc1l_v (qMul_valid hq2 hal_v), qMul_toReal hq2 hal_v, qOfInt_toReal]
          norm_num; linarith
        simp only [hn2, ↓reduceIte] at hok2
        cases r2 with
        | none => simp at hok2
        | some tr =>
          have hin2 : InPieceShape pieceR2Q (c1Of d2 d3) (aOf h d2 d3) p := by
            simp only [InPieceShape, pieceR2Q, eval_vmU2, eval_vmU3, eval_vmU4, eval_vmV2, eval_vmV3, eval_vmV4]
            exact regime2_inPrism (by linarith) ha13.le hpS.1 hpS.2.1 hpS.2.2.1 hpS.2.2.2.1 hpS.2.2.2.2
          exact checkInteriorPiece_sound tr pieceR2Q box ⟨hu2, hu3, hu4, hv2, hv3, hv4⟩ hbox hok2 hinB hpS.toAdapt
            (by unfold InRegime; exact ⟨ha13.le, hsum1⟩) hin2 hg
      · -- Regime 3!
        push Not at hsum1
        have hn3 : needRegime3 box = true := by
          unfold needRegime3
          have hsum_v := qAdd_valid hc1h_v (qMul_valid hq2 hah_v)
          refine (qLe_iff hq1 hsum_v).mpr ?_
          rw [qOne_toReal, qAdd_toReal hc1h_v (qMul_valid hq2 hah_v), qMul_toReal hq2 hah_v, qOfInt_toReal]
          norm_num; linarith
        simp only [hn3, ↓reduceIte] at hok3
        cases r3 with
        | none => simp at hok3
        | some t5 =>
          rcases t5 with ⟨t0, t1, t2, t3, t4⟩
          simp only [Bool.and_eq_true] at hok3
          have hreg3 : InRegime 3 (c1Of d2 d3) (aOf h d2 d3) := by simp [InRegime, hsum1.le]
          rcases regime3_inPrism ha13.le (by linarith) (by linarith) hpS.1 hpS.2.1 hpS.2.2.1 hpS.2.2.2.1 hpS.2.2.2.2 with
            hp0 | hp1 | hp2 | hp3 | hp4
          · exact checkInteriorPiece_sound t0 pieceR3_0Q box ⟨hu2, hu3, hu4, hq2v, hq3v, hq4v⟩ hbox
              hok3.1.1.1.1 hinB hpS.toAdapt hreg3
              (by simpa [InPieceShape, pieceR3_0Q, eval_vmU2, eval_vmU3, eval_vmU4, eval_vmQ2, eval_vmQ3, eval_vmQ4] using hp0) hg
          · exact checkInteriorPiece_sound t1 pieceR3_1Q box ⟨hq4v, hq4v, hq2v, hz1, hz2, hz3⟩ hbox
              hok3.1.1.1.2 hinB hpS.toAdapt hreg3
              (by simpa [InPieceShape, pieceR3_1Q, eval_vmQ4, eval_vmQ2, eval_vmZ1, eval_vmZ2, eval_vmZ3] using hp1) hg
          · exact checkInteriorPiece_sound t2 pieceR3_2Q box ⟨hq4v, hq2v, hq2v, hz1, hz3, hz4⟩ hbox
              hok3.1.1.2 hinB hpS.toAdapt hreg3
              (by simpa [InPieceShape, pieceR3_2Q, eval_vmQ4, eval_vmQ2, eval_vmZ1, eval_vmZ3, eval_vmZ4] using hp2) hg
          · exact checkInteriorPiece_sound t3 pieceR3_3Q box ⟨hq4v, hq2v, hq3v, hz1, hz4, hz5⟩ hbox
              hok3.1.2 hinB hpS.toAdapt hreg3
              (by simpa [InPieceShape, pieceR3_3Q, eval_vmQ4, eval_vmQ2, eval_vmQ3, eval_vmZ1, eval_vmZ4, eval_vmZ5] using hp3) hg
          · exact checkInteriorPiece_sound t4 pieceR3_4Q box ⟨hq4v, hq3v, hq3v, hz1, hz5, hz6⟩ hbox
              hok3.2 hinB hpS.toAdapt hreg3
              (by simpa [InPieceShape, pieceR3_4Q, eval_vmQ4, eval_vmQ3, eval_vmZ1, eval_vmZ5, eval_vmZ6] using hp4) hg

end K4

end GaussianBAI
end
