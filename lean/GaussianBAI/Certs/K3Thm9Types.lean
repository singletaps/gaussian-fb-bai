module

/-!
# Exact Integer Tree Types & Pure-Kernel Verifier for Theorem 9 (7,408 Leaves)

Zero Mathlib imports, pure `Int`/`Bool` arithmetic with zero GCDs and zero
divisions, so every shard compiles rapidly in parallel via kernel `decide`.
-/

@[expose] public section
set_option maxHeartbeats 4000000

namespace GaussianBAI.Certs.K3Thm9

/-- Binary decision tree for Case B1 (`p₀ ∈ [5/12, 89/200]`, `q` on slice `r` of `c_B1`). -/
inductive B1Tree : Type
  | leaf (a0 a1 a2 b0 b1 b2 : Int) (sgn : Bool) (c0 c1 c2 c3 : Int)
  | splitP (left right : B1Tree)
  | splitQ (left right : B1Tree)
  deriving Repr, DecidableEq

/-- Binary decision tree for Case A (`(p₀, p₁)` in micro-trapezoid `T_A`, `q` on slice `r` of `c_A`). -/
inductive ATree : Type
  | leaf (a0 a1 a2 b0 b1 b2 : Int) (sgn : Bool) (c0 c1 c2 c3 : Int)
  | splitT (bi bj : Fin 3) (left right : ATree)
  | splitQ (left right : ATree)
  deriving Repr, DecidableEq

/-- Slice `r` of cutoff vector `(c0, c1, c2) / 100` at parameter `sn / dq` (`100 ∣ dq`). -/
def qSliceVert (r : Fin 3) (cNum sn dq : Int) : Int × Int × Int :=
  let cr := cNum * (dq / 100)
  let rem := dq - cr
  match r with
  | 0 => (cr, sn, dq)
  | 1 => (sn, cr, dq)
  | 2 => (sn, rem - sn, dq)

/-- Exact integer check at a single vertex pair `(p, q)` that `Q_j ≻ 0` (all 3 columns)
and `Ψ(p, q) ≥ 5431 / 50000 = 10862 / 100000` (with zero divisions and zero GCDs). -/
def checkVertInt9 (pn0 pn1 dp qn0 qn1 dq : Int)
    (a0 a1 a2 b0 b1 b2 : Int) (sgn : Bool) (c0 c1 c2 c3 : Int) : Bool :=
  let g00 := c0 + c1 + c3
  let g01 := -c0 - (if sgn then 0 else c3)
  let g10 := -c0 - (if sgn then c3 else 0)
  let g11 := c0 + c2 + c3
  let g20 := -c1 - (if sgn then 0 else c3)
  let g21 := -c2 - (if sgn then c3 else 0)
  let wsum := 2 * c0 + 2 * c1 + 2 * c2 + 3 * c3
  let pp00 := pn0 * (dp - pn0)
  let pp01 := -pn0 * pn1
  let pp11 := pn1 * (dp - pn1)
  let qq00 := qn0 * (dq - qn0)
  let qq01 := -qn0 * qn1
  let qq11 := qn1 * (dq - qn1)
  let dp2 := dp * dp
  let dq2 := dq * dq
  let S := 10000 * dp2 * dq2
  let q00_0 := a0 * pp00 * dq2 + b0 * qq00 * dp2
  let q01_0 := a0 * pp01 * dq2 + b0 * qq01 * dp2
  let q11_0 := a0 * pp11 * dq2 + b0 * qq11 * dp2
  let d0 := q00_0 * q11_0 - q01_0 * q01_0
  let q00_1 := a1 * pp00 * dq2 + b1 * qq00 * dp2
  let q01_1 := a1 * pp01 * dq2 + b1 * qq01 * dp2
  let q11_1 := a1 * pp11 * dq2 + b1 * qq11 * dp2
  let d1 := q00_1 * q11_1 - q01_1 * q01_1
  let q00_2 := a2 * pp00 * dq2 + b2 * qq00 * dp2
  let q01_2 := a2 * pp01 * dq2 + b2 * qq01 * dp2
  let q11_2 := a2 * pp11 * dq2 + b2 * qq11 * dp2
  let d2 := q00_2 * q11_2 - q01_2 * q01_2
  if q00_0 ≤ 0 || d0 ≤ 0 || q00_1 ≤ 0 || d1 ≤ 0 || q00_2 ≤ 0 || d2 ≤ 0 then
    false
  else
    let n0 := q11_0 * g00 * g00 - 2 * q01_0 * g00 * g01 + q00_0 * g01 * g01
    let n1 := q11_1 * g10 * g10 - 2 * q01_1 * g10 * g11 + q00_1 * g11 * g11
    let n2 := q11_2 * g20 * g20 - 2 * q01_2 * g20 * g21 + q00_2 * g21 * g21
    let lhs := S * (n0 * d1 * d2 + n1 * d0 * d2 + n2 * d0 * d1)
    let rhs := 200000 * (wsum - 10862) * d0 * d1 * d2
    decide (lhs ≤ rhs)

/-- Validate nonnegativity and normalization of leaf dual weights. -/
def checkDualParams (a0 a1 a2 b0 b1 b2 c0 c1 c2 c3 : Int) : Bool :=
  decide (0 ≤ a0 ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ b0 ∧ 0 ≤ b1 ∧ 0 ≤ b2) &&
  decide (a0 + a1 + a2 + b0 + b1 + b2 = 10000) &&
  decide (0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3)

def cB1Num : Fin 3 → Int
  | 0 => 37
  | 1 => 44
  | 2 => 19

def cANum : Fin 3 → Int
  | 0 => 38
  | 1 => 38
  | 2 => 24

/-- Recursive pure-integer checker for Case B1. -/
def checkB1Tree (r : Fin 3) : B1Tree → Int → Int → Int → Int → Int → Int → Bool
  | .leaf a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3, pa, pb, dp, sa, sb, dq =>
      let p2n := 5 * (dp / 12)
      let (qa0, qa1, _) := qSliceVert r (cB1Num r) sa dq
      let (qb0, qb1, _) := qSliceVert r (cB1Num r) sb dq
      checkDualParams a0 a1 a2 b0 b1 b2 c0 c1 c2 c3 &&
      checkVertInt9 pa p2n dp qa0 qa1 dq a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 &&
      checkVertInt9 pa p2n dp qb0 qb1 dq a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 &&
      checkVertInt9 pb p2n dp qa0 qa1 dq a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 &&
      checkVertInt9 pb p2n dp qb0 qb1 dq a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3
  | .splitP l ri, pa, pb, dp, sa, sb, dq =>
      checkB1Tree r l (2 * pa) (pa + pb) (2 * dp) sa sb dq &&
      checkB1Tree r ri (pa + pb) (2 * pb) (2 * dp) sa sb dq
  | .splitQ l ri, pa, pb, dp, sa, sb, dq =>
      checkB1Tree r l pa pb dp (2 * sa) (sa + sb) (2 * dq) &&
      checkB1Tree r ri pa pb dp (sa + sb) (2 * sb) (2 * dq)

/-- Exact integer triangle for `(p₀, p₁)` in Case A (common denominator `dp`). -/
structure PTri where
  x0 : Int
  y0 : Int
  x1 : Int
  y1 : Int
  x2 : Int
  y2 : Int
  dp : Int
  deriving Repr, DecidableEq

def bisectPTriLeft (T : PTri) (bi bj : Fin 3) : PTri :=
  let xs : Fin 3 → Int := fun | 0 => T.x0 | 1 => T.x1 | 2 => T.x2
  let ys : Fin 3 → Int := fun | 0 => T.y0 | 1 => T.y1 | 2 => T.y2
  let xm := xs bi + xs bj
  let ym := ys bi + ys bj
  let nx (k : Fin 3) := if k == bj then xm else 2 * xs k
  let ny (k : Fin 3) := if k == bj then ym else 2 * ys k
  ⟨nx 0, ny 0, nx 1, ny 1, nx 2, ny 2, 2 * T.dp⟩

def bisectPTriRight (T : PTri) (bi bj : Fin 3) : PTri :=
  let xs : Fin 3 → Int := fun | 0 => T.x0 | 1 => T.x1 | 2 => T.x2
  let ys : Fin 3 → Int := fun | 0 => T.y0 | 1 => T.y1 | 2 => T.y2
  let xm := xs bi + xs bj
  let ym := ys bi + ys bj
  let nx (k : Fin 3) := if k == bi then xm else 2 * xs k
  let ny (k : Fin 3) := if k == bi then ym else 2 * ys k
  ⟨nx 0, ny 0, nx 1, ny 1, nx 2, ny 2, 2 * T.dp⟩

/-- Recursive pure-integer checker for Case A. -/
def checkATree (r : Fin 3) : ATree → PTri → Int → Int → Int → Bool
  | .leaf a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3, T, sa, sb, dq =>
      let (qa0, qa1, _) := qSliceVert r (cANum r) sa dq
      let (qb0, qb1, _) := qSliceVert r (cANum r) sb dq
      checkDualParams a0 a1 a2 b0 b1 b2 c0 c1 c2 c3 &&
      checkVertInt9 T.x0 T.y0 T.dp qa0 qa1 dq a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 &&
      checkVertInt9 T.x0 T.y0 T.dp qb0 qb1 dq a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 &&
      checkVertInt9 T.x1 T.y1 T.dp qa0 qa1 dq a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 &&
      checkVertInt9 T.x1 T.y1 T.dp qb0 qb1 dq a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 &&
      checkVertInt9 T.x2 T.y2 T.dp qa0 qa1 dq a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3 &&
      checkVertInt9 T.x2 T.y2 T.dp qb0 qb1 dq a0 a1 a2 b0 b1 b2 sgn c0 c1 c2 c3
  | .splitT bi bj l ri, T, sa, sb, dq =>
      decide (bi ≠ bj) &&
      checkATree r l (bisectPTriLeft T bi bj) sa sb dq &&
      checkATree r ri (bisectPTriRight T bi bj) sa sb dq
  | .splitQ l ri, T, sa, sb, dq =>
      checkATree r l T (2 * sa) (sa + sb) (2 * dq) &&
      checkATree r ri T (sa + sb) (2 * sb) (2 * dq)

end GaussianBAI.Certs.K3Thm9
