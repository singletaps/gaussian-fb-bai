import GaussianBAI
import ReviewSpec

/-!
Theorem 5, conditional assembly in ordered gap coordinates.
The hypothesis is a Boolean acceptance result on arbitrary typed data.
No native result is imported as a proof. The theorem concerns the deterministic
bound only, and does not refer to sampling or error exponents.
-/
set_option autoImplicit false

namespace BAIReview
open GaussianBAI GaussianBAI.K4

private lemma interval_sound {cuts : List Q} {top : Q}
    (ht : top.Valid) (axis : axisOK cuts top = true)
    {test : Nat → Q → Q → Bool} (all : eachInterval cuts test = true)
    {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ top.toReal) :
    ∃ i a b, a.Valid ∧ b.Valid ∧ 0 ≤ a.toReal ∧
      a.toReal ≤ x ∧ x ≤ b.toReal ∧ test i a b = true := by
  simp only [axisOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at axis
  have valid : ∀ q ∈ cuts, q.Valid := fun q hq => (axis.1 q hq).1
  obtain ⟨i, hi', ha, hb⟩ := checkGridCoverBool_sound qConst_valid.1 ht valid axis.2
    (by simpa only [qZero_toReal] using lo) hi
  have hi0 : i < cuts.length := by omega
  have ha' := axis.1 _ (List.getElem_mem (l := cuts) hi0)
  have hb' := axis.1 _ (List.getElem_mem (l := cuts) hi')
  refine ⟨i, cuts[i], cuts[i+1], ha'.1, hb'.1, ?_, ha, hb, ?_⟩
  · unfold Q.toReal
    exact div_nonneg (by exact_mod_cast ha'.2) (by exact_mod_cast le_of_lt ha'.1)
  · simp only [eachInterval, List.all_eq_true, List.mem_range] at all
    have h := all i (by omega)
    simpa only [List.getElem?_eq_getElem hi0, List.getElem?_eq_getElem hi', Option.getD_some] using h

private lemma grid_sound {α : Type} {g : Grid α} {test : α → Box3Q → Bool}
    (checked : g.check test = true)
    {h y z : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 6 / 5)
    (y0 : 0 ≤ y) (y1 : y ≤ 1) (z0 : 0 ≤ z) (z1 : z ≤ 5 / 2) :
    ∃ row box, box.Valid ∧ InBox3Q box h y z ∧ test row box = true := by
  simp only [Grid.check, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨ah, ay⟩, az⟩, _⟩, rows⟩ := checked
  have v6 : qSixFifths.Valid := by norm_num [Q.Valid, qSixFifths]
  have v5 : qFiveHalves.Valid := by norm_num [Q.Valid, qFiveHalves]
  obtain ⟨i,a,b,av,bv,a0,al,bu,hrow⟩ := interval_sound v6 ah rows h0
    (by simpa [qSixFifths, Q.toReal] using h1)
  obtain ⟨j,c,d,cv,dv,c0,cl,du,yrow⟩ := interval_sound qConst_valid.2.1 ay hrow y0
    (by simpa [qOne_toReal] using y1)
  obtain ⟨k,e,f,ev,fv,e0,el,fu,zrow⟩ := interval_sound v5 az yrow z0
    (by simpa [qFiveHalves, Q.toReal] using z1)
  split at zrow
  · contradiction
  · rename_i row _
    exact ⟨row, ⟨a,b,c,d,e,f⟩, ⟨av,bv,cv,dv,ev,fv,a0,al.trans bu,c0,cl.trans du,e0,el.trans fu⟩,
      ⟨al,bu,cl,du,el,fu⟩, zrow⟩

private lemma root_mem {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) : InTri3Q rootTri3Q a b c := by
  refine ⟨a,b,c,ha,hb,hc,hs,?_⟩
  simp [rootTri3Q, qOne_toReal, qZero_toReal]

/-- Every probability vector on a cut face has parameters in the root triangle. -/
private lemma slice_parameters (i : Fin 4) {p : Fin 4 → ℝ} {c : ℝ}
    (hp : Simplex p) (hc : c < 1) (he : p i = c) :
    ∃ x y z, InTri3Q rootTri3Q x y z ∧ slicePoint i c x y z = p := by
  have hs : p 0 + p 1 + p 2 + p 3 = 1 := by
    simpa only [Fin.sum_univ_four] using hp.2
  have hpos : 0 < 1 - c := sub_pos.mpr hc
  let r := fun j => p j / (1 - c)
  have hr (j) : 0 ≤ r j := div_nonneg (hp.1 j) hpos.le
  have cancel (j) : (1-c) * r j = p j := mul_div_cancel₀ _ hpos.ne'
  have hin (u v w : Fin 4) (sum : p u + p v + p w = 1 - c) :
      InTri3Q rootTri3Q (r u) (r v) (r w) := by
    apply root_mem (hr u) (hr v) (hr w)
    dsimp [r]
    rw [← add_div, ← add_div, sum, div_self hpos.ne']
  match i with
  | 0 =>
    refine ⟨r 1,r 2,r 3,hin 1 2 3 (by linarith),?_⟩
    ext j; fin_cases j <;> simp [slicePoint, cancel, he]
  | 1 =>
    refine ⟨r 0,r 2,r 3,hin 0 2 3 (by linarith),?_⟩
    ext j; fin_cases j <;> simp [slicePoint, cancel, he]
  | 2 =>
    refine ⟨r 0,r 1,r 3,hin 0 1 3 (by linarith),?_⟩
    ext j; fin_cases j <;> simp [slicePoint, cancel, he]
  | 3 =>
    refine ⟨r 0,r 1,r 2,hin 0 1 2 (by linarith),?_⟩
    ext j; fin_cases j <;> simp [slicePoint, cancel, he]

/-- Complete deterministic lower bound, conditional only on the finite check. -/
theorem bundle_sound {c : Bundle} (accepted : checkBundle c = true)
    {h y z : ℝ} (h0 : 0 ≤ h) (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    {p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (hp : InS1Adapt h y z p) (hg : UnitGap M) :
    (3 / 32 : ℝ) ≤ Phi4 (muOfGaps h y z) p M := by
  by_cases ha : 6 / 5 ≤ h
  · exact tailA_bound ha y0 z0 hp hg
  by_cases hb : 1 ≤ y
  · exact tailB1_bound h0 hb z0 hp hg
  have h1 := le_of_not_ge ha
  have y1 := le_of_not_ge hb
  by_cases hd : 5 / 2 ≤ z
  · exact tailB2_bound h0 h1 y0 y1 hd hp hg
  have z1 := le_of_not_ge hd
  obtain ⟨hs, hi⟩ := Bool.and_eq_true_iff.mp accepted
  have face (i : Fin 4) (he : p i = sliceClampReal i h y z) :
      (3 / 32 : ℝ) ≤ Phi4 (muOfGaps h y z) p M := by
    have hmem : i ∈ ([0,1,2,3] : List (Fin 4)) := by fin_cases i <;> decide
    have grid := List.all_eq_true.mp hs i hmem
    obtain ⟨t,box,v,inbox,ok⟩ := grid_sound grid h0 h1 y0 y1 z0 z1
    have hc : sliceClampReal i h y z < 1 := by
      unfold sliceClampReal
      split
      · exact lt_of_le_of_lt (c1Of_bounds y0 z0).2 (by norm_num)
      · exact lt_of_le_of_lt (aOf_bounds h0 y0 z0).2 (by norm_num)
    obtain ⟨a,b,d,ht,rfl⟩ := slice_parameters i hp.1 hc he
    exact checkSliceTree_sound i 10000 100000 t rootTri3Q box rootTri3Q_valid v ok inbox ht hg
  rcases hp.2 with interior | e0 | e1 | e2 | e3
  · obtain ⟨blk,box,v,inbox,ok⟩ := grid_sound hi h0 h1 y0 y1 z0 z1
    exact checkInteriorBlock_sound v ok inbox ⟨hp.1,interior⟩ hg
  · exact face 0 e0
  · exact face 1 e1
  · exact face 2 e2
  · exact face 3 e3

/-- Remove the common location. The arm labels are in descending empirical order. -/
theorem ordered_bound {c : Bundle} (accepted : checkBundle c = true)
    {μ p : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ}
    (h01 : μ 1 ≤ μ 0) (h12 : μ 2 ≤ μ 1) (h23 : μ 3 ≤ μ 2)
    (hp : InS1Adapt (μ 0 - μ 1) (μ 1 - μ 2) (μ 2 - μ 3) p)
    (hg : UnitGap M) : (3 / 32 : ℝ) ≤ Phi4 μ p M := by
  rw [← Phi4_shift μ p M (μ 3) hp.1]
  have eq : (fun j => μ j - μ 3) = muOfGaps (μ 0 - μ 1) (μ 1 - μ 2) (μ 2 - μ 3) := by
    ext j; fin_cases j <;> simp [muOfGaps]
  rw [eq]
  apply bundle_sound accepted (sub_nonneg.mpr h01) (sub_nonneg.mpr h12) (sub_nonneg.mpr h23) hp
  intro i j hij
  dsimp only
  linarith [hg i j hij]

/-- The three gaps and the weights are read in a common descending order.
An arbitrary valid tie breaking is permitted. -/
def Adaptive (μ p : Fin 4 → ℝ) : Prop :=
  ∃ e : Fin 4 ≃ Fin 4, Antitone (μ ∘ e) ∧
    InS1Adapt (μ (e 0) - μ (e 1)) (μ (e 1) - μ (e 2)) (μ (e 2) - μ (e 3)) (p ∘ e)

private lemma relabel_le (e : Fin 4 ≃ Fin 4) (μ p : Fin 4 → ℝ) (M : Fin 4 → Fin 4 → ℝ) :
    Phi4 (μ ∘ e) (p ∘ e) (fun i j => M (e i) (e j)) ≤ Phi4 μ p M := by
  have pilot : (∑ i, (p ∘ e) i * ∑ j, (M (e i) (e j) - (μ ∘ e) j)^2) =
      ∑ i, p i * ∑ j, (M i j - μ j)^2 := by
    rw [← e.sum_comp (fun i => p i * ∑ j, (M i j - μ j)^2)]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact congrArg (fun v => p (e i) * v) (e.sum_comp (fun j => (M (e i) j - μ j)^2))
  have col (j : Fin 4) :
      halfVar (p ∘ e) (fun i k => M (e i) (e k)) j ≤
        max4 (halfVar p M 0) (halfVar p M 1) (halfVar p M 2) (halfVar p M 3) := by
    obtain ⟨k,hk⟩ := exists_halfVar_perm e (p := p) (M := M) ⟨j,le_rfl⟩
    exact hk.trans (le_max4_fin (halfVar p M) k)
  unfold Phi4
  rw [pilot]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (max_le (max_le (col 0) (col 1)) (max_le (col 2) (col 3))) (by norm_num))

/-- The deterministic inequality (K4) without a restriction on the location or
original coordinate order. The data hypothesis is intentionally explicit. -/
theorem global_bound {c : Bundle} (accepted : checkBundle c = true)
    (μ p : Fin 4 → ℝ) (M : Fin 4 → Fin 4 → ℝ)
    (hp : Adaptive μ p) (hg : UnitGap M) :
    (3 / 32 : ℝ) ≤ Phi4 μ p M := by
  obtain ⟨e,ho,hcut⟩ := hp
  refine le_trans ?_ (relabel_le e μ p M)
  exact ordered_bound accepted (ho (by decide : (0 : Fin 4) ≤ 1))
    (ho (by decide : (1 : Fin 4) ≤ 2)) (ho (by decide : (2 : Fin 4) ≤ 3)) hcut
    (fun i j hij => hg _ _ (e.injective.ne hij))

end BAIReview

#print axioms BAIReview.bundle_sound
#print axioms BAIReview.ordered_bound
#print axioms BAIReview.global_bound
