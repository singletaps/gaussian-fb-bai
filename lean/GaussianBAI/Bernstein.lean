module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact 1D and 2D Polynomial & Bernstein Verifier (Pure Kernel, Zero Axioms)

Provides proved-sound exact integer polynomial evaluation, Bernstein-to-power
conversion, and pure-integer De Casteljau midpoint subdivision on `[0, 1]^2`.
All positivity checks reduce to kernel `decide` over `ℤ` (no `native_decide`,
no floating point).
-/

@[expose] public section

namespace GaussianBAI.Bernstein

/-- Evaluate 1D integer polynomial `∑_{k} c_k x^k` via Horner's rule. -/
def evalPoly1D : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * evalPoly1D cs x

/-- Evaluate 2D integer polynomial `∑_{i, j} c_{ij} u^i v^j` via nested Horner's rule. -/
def evalPoly2D : List (List ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | row :: rows, u, v => evalPoly1D row v + u * evalPoly2D rows u v

/-- Add two 1D integer polynomials coefficient-wise. -/
def addPoly1D : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addPoly1D xs ys

/-- Scale a 1D integer polynomial by an integer `s`. -/
def scalePoly1D (s : ℤ) : List ℤ → List ℤ :=
  List.map (fun c => s * c)

/-- Multiply a 1D integer polynomial by `(1 - x)`. -/
def mulOneSubX (p : List ℤ) : List ℤ :=
  addPoly1D p (0 :: scalePoly1D (-1) p)

/-- Multiply a 1D integer polynomial by `x`. -/
def mulX (p : List ℤ) : List ℤ :=
  0 :: p

/-- Power-basis expansion of `x^k * (1 - x)^m`. -/
def bernBasis1D (k m : ℕ) : List ℤ :=
  let rec powOneSub : ℕ → List ℤ
    | 0 => [1]
    | r + 1 => mulOneSubX (powOneSub r)
  let rec powX : ℕ → List ℤ → List ℤ
    | 0, p => p
    | r + 1, p => mulX (powX r p)
  powX k (powOneSub m)

/-- Helper for `bernToPower1D`. -/
def bernToPower1DGo (n k : ℕ) : List ℤ → List ℤ
  | [] => []
  | c :: rest => addPoly1D (scalePoly1D c (bernBasis1D k (n - k))) (bernToPower1DGo n (k + 1) rest)

/-- Convert scaled 1D Bernstein coefficients `[c_0, ..., c_n]` representing
`∑_{k=0}^n c_k x^k (1 - x)^{n - k}` into exact power-basis coefficients. -/
def bernToPower1D (cs : List ℤ) : List ℤ :=
  bernToPower1DGo (cs.length - 1) 0 cs

/-- Helper for `evalScaledBern1D`. -/
def evalScaledBern1DGo (n k : ℕ) : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: rest, x => (c : ℝ) * x ^ k * (1 - x) ^ (n - k) + evalScaledBern1DGo n (k + 1) rest x

/-- Evaluate scaled 1D Bernstein polynomial `∑_{k=0}^n c_k x^k (1 - x)^{n - k}`. -/
def evalScaledBern1D (cs : List ℤ) (x : ℝ) : ℝ :=
  evalScaledBern1DGo (cs.length - 1) 0 cs x

/-- Add two 2D integer polynomials coefficient-wise. -/
def addPoly2D : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => addPoly1D x y :: addPoly2D xs ys

/-- Multiply a 2D polynomial by a 1D polynomial in `u`: `p(u) * q(v)`. -/
def outerPoly2D : List ℤ → List ℤ → List (List ℤ)
  | [], _ => []
  | a :: as, q => scalePoly1D a q :: outerPoly2D as q

/-- Helper for `bernToPower2D`. -/
def bernToPower2DGo (n i : ℕ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | row :: rows =>
      addPoly2D (outerPoly2D (bernBasis1D i (n - i)) (bernToPower1D row))
        (bernToPower2DGo n (i + 1) rows)

/-- Convert scaled 2D Bernstein matrix `B` (`(n+1) × (m+1)`) representing
`∑_{i, j} B_{ij} u^i (1 - u)^{n - i} v^j (1 - v)^{m - j}` into power-basis coefficients. -/
def bernToPower2D (B : List (List ℤ)) : List (List ℤ) :=
  bernToPower2DGo (B.length - 1) 0 B

/-- Helper for `evalScaledBern2D`. -/
def evalScaledBern2DGo (n i : ℕ) : List (List ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | row :: rows, u, v =>
      u ^ i * (1 - u) ^ (n - i) * evalScaledBern1D row v + evalScaledBern2DGo n (i + 1) rows u v

/-- Evaluate scaled 2D Bernstein polynomial `∑_{i, j} B_{ij} u^i (1 - u)^{n - i} v^j (1 - v)^{m - j}`. -/
def evalScaledBern2D (B : List (List ℤ)) (u v : ℝ) : ℝ :=
  evalScaledBern2DGo (B.length - 1) 0 B u v

/-- Normalize a 1D polynomial by trimming trailing zeros (preserves evaluation). -/
def trim1D : List ℤ → List ℤ
  | [] => []
  | c :: cs =>
      let t := trim1D cs
      if t.isEmpty && c == 0 then [] else c :: t

/-- Normalize a 2D polynomial by trimming trailing zeros in every row and trailing empty rows. -/
def trim2D : List (List ℤ) → List (List ℤ)
  | [] => []
  | r :: rs =>
      let rt := trim1D r
      let rst := trim2D rs
      if rst.isEmpty && rt.isEmpty then [] else rt :: rst

/-! ### Soundness proofs for 1D & 2D polynomial / Bernstein arithmetic -/

lemma evalPoly1D_add (p q : List ℤ) (x : ℝ) :
    evalPoly1D (addPoly1D p q) x = evalPoly1D p x + evalPoly1D q x := by
  induction p generalizing q with
  | nil => simp [addPoly1D, evalPoly1D]
  | cons a as ih =>
    cases q with
    | nil => simp [addPoly1D, evalPoly1D]
    | cons b bs =>
      simp only [addPoly1D, evalPoly1D, ih, Int.cast_add]
      ring

lemma evalPoly1D_scale (s : ℤ) (p : List ℤ) (x : ℝ) :
    evalPoly1D (scalePoly1D s p) x = (s : ℝ) * evalPoly1D p x := by
  induction p with
  | nil => simp [scalePoly1D, evalPoly1D]
  | cons a as ih =>
    simp only [scalePoly1D, List.map_cons, evalPoly1D, Int.cast_mul]
    change (s : ℝ) * (a : ℝ) + x * evalPoly1D (scalePoly1D s as) x = _
    rw [ih]
    ring

lemma evalPoly1D_mulOneSubX (p : List ℤ) (x : ℝ) :
    evalPoly1D (mulOneSubX p) x = (1 - x) * evalPoly1D p x := by
  unfold mulOneSubX
  rw [evalPoly1D_add]
  simp only [evalPoly1D, evalPoly1D_scale, Int.cast_zero, Int.cast_neg, Int.cast_one]
  ring

lemma evalPoly1D_mulX (p : List ℤ) (x : ℝ) :
    evalPoly1D (mulX p) x = x * evalPoly1D p x := by
  simp [mulX, evalPoly1D]

lemma evalPoly1D_powOneSub (m : ℕ) (x : ℝ) :
    evalPoly1D (bernBasis1D.powOneSub m) x = (1 - x) ^ m := by
  induction m with
  | zero => simp [bernBasis1D.powOneSub, evalPoly1D]
  | succ m ih =>
    simp only [bernBasis1D.powOneSub, evalPoly1D_mulOneSubX, ih, pow_succ]
    ring

lemma evalPoly1D_powX (k : ℕ) (p : List ℤ) (x : ℝ) :
    evalPoly1D (bernBasis1D.powX k p) x = x ^ k * evalPoly1D p x := by
  induction k with
  | zero => simp [bernBasis1D.powX]
  | succ k ih =>
    simp only [bernBasis1D.powX, evalPoly1D_mulX, ih, pow_succ]
    ring

lemma evalPoly1D_bernBasis1D (k m : ℕ) (x : ℝ) :
    evalPoly1D (bernBasis1D k m) x = x ^ k * (1 - x) ^ m := by
  unfold bernBasis1D
  rw [evalPoly1D_powX, evalPoly1D_powOneSub]

lemma evalPoly1D_bernToPower1D_go (n k : ℕ) (cs : List ℤ) (x : ℝ) :
    evalPoly1D (bernToPower1DGo n k cs) x = evalScaledBern1DGo n k cs x := by
  induction cs generalizing k with
  | nil => simp [bernToPower1DGo, evalScaledBern1DGo, evalPoly1D]
  | cons c rest ih =>
    simp only [bernToPower1DGo, evalScaledBern1DGo, evalPoly1D_add, evalPoly1D_scale,
      evalPoly1D_bernBasis1D, ih]
    ring

theorem evalPoly1D_bernToPower1D (cs : List ℤ) (x : ℝ) :
    evalPoly1D (bernToPower1D cs) x = evalScaledBern1D cs x :=
  evalPoly1D_bernToPower1D_go (cs.length - 1) 0 cs x

lemma evalPoly2D_add (P Q : List (List ℤ)) (u v : ℝ) :
    evalPoly2D (addPoly2D P Q) u v = evalPoly2D P u v + evalPoly2D Q u v := by
  induction P generalizing Q with
  | nil => simp [addPoly2D, evalPoly2D]
  | cons r rs ih =>
    cases Q with
    | nil => simp [addPoly2D, evalPoly2D]
    | cons s ss =>
      simp only [addPoly2D, evalPoly2D, evalPoly1D_add, ih]
      ring

lemma evalPoly2D_outer (p q : List ℤ) (u v : ℝ) :
    evalPoly2D (outerPoly2D p q) u v = evalPoly1D p u * evalPoly1D q v := by
  induction p with
  | nil => simp [outerPoly2D, evalPoly2D, evalPoly1D]
  | cons a as ih =>
    simp only [outerPoly2D, evalPoly2D, evalPoly1D, evalPoly1D_scale, ih]
    ring

lemma evalPoly2D_bernToPower2D_go (n i : ℕ) (B : List (List ℤ)) (u v : ℝ) :
    evalPoly2D (bernToPower2DGo n i B) u v = evalScaledBern2DGo n i B u v := by
  induction B generalizing i with
  | nil => simp [bernToPower2DGo, evalScaledBern2DGo, evalPoly2D]
  | cons row rows ih =>
    simp only [bernToPower2DGo, evalScaledBern2DGo, evalPoly2D_add, evalPoly2D_outer,
      evalPoly1D_bernBasis1D, evalPoly1D_bernToPower1D, ih]

theorem evalPoly2D_bernToPower2D (B : List (List ℤ)) (u v : ℝ) :
    evalPoly2D (bernToPower2D B) u v = evalScaledBern2D B u v :=
  evalPoly2D_bernToPower2D_go (B.length - 1) 0 B u v

lemma evalPoly1D_trim1D (p : List ℤ) (x : ℝ) :
    evalPoly1D (trim1D p) x = evalPoly1D p x := by
  induction p with
  | nil => simp [trim1D]
  | cons c cs ih =>
    simp only [trim1D]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      have h0 : evalPoly1D (trim1D cs) x = 0 := by rw [h.1]; rfl
      rw [ih] at h0
      simp [evalPoly1D, h.2, h0]
    · simp [evalPoly1D, ih]

lemma evalPoly2D_trim2D (P : List (List ℤ)) (u v : ℝ) :
    evalPoly2D (trim2D P) u v = evalPoly2D P u v := by
  induction P with
  | nil => simp [trim2D]
  | cons r rs ih =>
    simp only [trim2D]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      have hr : evalPoly1D (trim1D r) v = 0 := by rw [h.2]; rfl
      have hrs : evalPoly2D (trim2D rs) u v = 0 := by rw [h.1]; rfl
      rw [evalPoly1D_trim1D] at hr
      rw [ih] at hrs
      simp [evalPoly2D, hr, hrs]
    · simp [evalPoly2D, evalPoly1D_trim1D, ih]

/-- Nonnegativity of a scaled 1D Bernstein polynomial when all coefficients are nonnegative. -/
lemma evalScaledBern1D_go_nonneg (n k : ℕ) (cs : List ℤ)
    (hcs : cs.all (fun c => decide (0 ≤ c)) = true)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ evalScaledBern1DGo n k cs x := by
  induction cs generalizing k with
  | nil => simp [evalScaledBern1DGo]
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hcs
    simp only [evalScaledBern1DGo]
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hcs.1
    have h1x : 0 ≤ 1 - x := by linarith
    have hterm : 0 ≤ (c : ℝ) * x ^ k * (1 - x) ^ (n - k) := by positivity
    have hrest := ih (k + 1) hcs.2
    linarith

theorem evalScaledBern1D_nonneg (cs : List ℤ)
    (hcs : cs.all (fun c => decide (0 ≤ c)) = true)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ evalScaledBern1D cs x :=
  evalScaledBern1D_go_nonneg (cs.length - 1) 0 cs hcs hx0 hx1

/-- Nonnegativity of a scaled 2D Bernstein polynomial when all coefficients are nonnegative. -/
lemma evalScaledBern2D_go_nonneg (n i : ℕ) (B : List (List ℤ))
    (hB : B.all (fun row => row.all (fun c => decide (0 ≤ c))) = true)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalScaledBern2DGo n i B u v := by
  induction B generalizing i with
  | nil => simp [evalScaledBern2DGo]
  | cons row rows ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hB
    simp only [evalScaledBern2DGo]
    have hrow := evalScaledBern1D_nonneg row hB.1 hv0 hv1
    have h1u : 0 ≤ 1 - u := by linarith
    have hterm : 0 ≤ u ^ i * (1 - u) ^ (n - i) * evalScaledBern1D row v := by positivity
    have hrest := ih (i + 1) hB.2
    linarith

theorem evalScaledBern2D_nonneg (B : List (List ℤ))
    (hB : B.all (fun row => row.all (fun c => decide (0 ≤ c))) = true)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalScaledBern2D B u v :=
  evalScaledBern2D_go_nonneg (B.length - 1) 0 B hB hu0 hu1 hv0 hv1

/-- One-shot 2D Bernstein certificate theorem: if `trim2D (bernToPower2D B) = trim2D P`
and every entry of `B` is nonnegative, then `0 ≤ evalPoly2D P u v` on `[0, 1]^2`. -/
theorem evalPoly2D_nonneg_of_bern2D {P B : List (List ℤ)}
    (heq : trim2D (bernToPower2D B) = trim2D P)
    (hpos : B.all (fun row => row.all (fun c => decide (0 ≤ c))) = true)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P u v := by
  have h1 : evalPoly2D P u v = evalScaledBern2D B u v := by
    rw [← evalPoly2D_trim2D P u v, ← heq, evalPoly2D_trim2D, evalPoly2D_bernToPower2D]
  rw [h1]
  exact evalScaledBern2D_nonneg B hpos hu0 hu1 hv0 hv1

/-! ### Pure-integer De Casteljau midpoint subdivision (1D and 2D) -/

/-- One step of unnormalized integer midpoint averaging: `[a_0, a_1, ..., a_k] ↦ [a_0+a_1, ..., a_{k-1}+a_k]`. -/
def dcIntStep : List ℤ → List ℤ
  | [] => []
  | [_] => []
  | a :: b :: rest => (a + b) :: dcIntStep (b :: rest)

/-- Build the full De Casteljau integer triangle (list of levels from base `0` up to apex `n`). -/
def dcTriangle : ℕ → List ℤ → List (List ℤ)
  | 0, xs => [xs]
  | k + 1, xs => xs :: dcTriangle k (dcIntStep xs)

/-- Left half of a degree-`n` standard Bernstein list, uniformly scaled by `2^n`. -/
def dcLeft1D (xs : List ℤ) : List ℤ :=
  let n := xs.length - 1
  let tri := dcTriangle n xs
  let rec go (k : ℕ) : List (List ℤ) → List ℤ
    | [] => []
    | row :: rows => (row.headD 0 * (2 : ℤ) ^ (n - k)) :: go (k + 1) rows
  go 0 tri

/-- Right half of a degree-`n` standard Bernstein list, uniformly scaled by `2^n`. -/
def dcRight1D (xs : List ℤ) : List ℤ :=
  let n := xs.length - 1
  let tri := dcTriangle n xs
  let rec go (k : ℕ) : List (List ℤ) → List ℤ
    | [] => []
    | row :: rows => (row.getLastD 0 * (2 : ℤ) ^ (n - k)) :: go (k + 1) rows
  (go 0 tri).reverse

/-- Convert standard 1D Bernstein coefficients `[b_0, ..., b_n]` (where
`f(u) = ∑ b_k C(n, k) u^k (1-u)^{n-k}`) to scaled Bernstein coefficients `[b_k * C(n, k)]`. -/
def stdToScaled1D (bs : List ℤ) : List ℤ :=
  let n := bs.length - 1
  let rec go (k : ℕ) : List ℤ → List ℤ
    | [] => []
    | b :: rest => (b * (Nat.choose n k : ℤ)) :: go (k + 1) rest
  go 0 bs

/-- Convert standard 2D Bernstein matrix `B` (`(n+1) × (m+1)`) to scaled 2D Bernstein matrix. -/
def stdToScaled2D (B : List (List ℤ)) : List (List ℤ) :=
  let n := B.length - 1
  let rec go (i : ℕ) : List (List ℤ) → List (List ℤ)
    | [] => []
    | row :: rows =>
        scalePoly1D (Nat.choose n i : ℤ) (stdToScaled1D row) :: go (i + 1) rows
  go 0 B

/-- Evaluate standard 1D Bernstein polynomial via De Casteljau's recurrence. -/
def dcEvalStep (u : ℝ) : List ℝ → List ℝ
  | [] => []
  | [_] => []
  | a :: b :: rest => ((1 - u) * a + u * b) :: dcEvalStep u (b :: rest)

def evalDC1D : ℕ → List ℝ → ℝ → ℝ
  | 0, xs, _ => xs.headD 0
  | k + 1, xs, u => evalDC1D k (dcEvalStep u xs) u

/-- Standard 1D Bernstein polynomial evaluated via explicit binomial sum. -/
def evalStdBern1D (bs : List ℤ) (u : ℝ) : ℝ :=
  evalScaledBern1D (stdToScaled1D bs) u

/-- Standard 2D Bernstein polynomial evaluated via explicit binomial sum. -/
def evalStdBern2D (B : List (List ℤ)) (u v : ℝ) : ℝ :=
  evalScaledBern2D (stdToScaled2D B) u v

/-- Matrix transpose for rectangular `List (List ℤ)` (used for `v`-axis subdivision). -/
def transpose2D : List (List ℤ) → List (List ℤ)
  | [] => []
  | [r] => r.map fun x => [x]
  | r :: rs =>
      let tr := transpose2D rs
      List.zipWith List.cons r tr

/-- Subdivide a 2D standard Bernstein matrix along `u` (`left` / `right`) or `v` (`left` / `right`). -/
def dcLeftV2D (B : List (List ℤ)) : List (List ℤ) := B.map dcLeft1D
def dcRightV2D (B : List (List ℤ)) : List (List ℤ) := B.map dcRight1D
def dcLeftU2D (B : List (List ℤ)) : List (List ℤ) := transpose2D ((transpose2D B).map dcLeft1D)
def dcRightU2D (B : List (List ℤ)) : List (List ℤ) := transpose2D ((transpose2D B).map dcRight1D)

/-- Compact binary subdivision tree for 2D De Casteljau certificates. -/
inductive BernTree : Type
  | leaf : BernTree
  | splitU : BernTree → BernTree → BernTree
  | splitV : BernTree → BernTree → BernTree
  deriving Repr, DecidableEq

/-- Check that every leaf of a 2D De Casteljau subdivision tree has all nonnegative coefficients. -/
def checkBernTree2D : BernTree → List (List ℤ) → Bool
  | .leaf, B => B.all (fun row => row.all (fun c => decide (0 ≤ c)))
  | .splitU l r, B => checkBernTree2D l (dcLeftU2D B) && checkBernTree2D r (dcRightU2D B)
  | .splitV l r, B => checkBernTree2D l (dcLeftV2D B) && checkBernTree2D r (dcRightV2D B)

end GaussianBAI.Bernstein
