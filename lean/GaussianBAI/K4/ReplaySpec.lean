module

public import GaussianBAI.K4.IntDual

/-!
# Shared Zero-Mathlib Specification for K = 4 Parts 6–7 Certificate Verification

This module defines the exact arbitrary-precision rational (`Q`) arithmetic,
leaf checkers (`verifySliceDual`, `checkSliceCenter`, `checkSliceCorner`,
`verifyInteriorDual`, `checkInteriorEmpty`, `checkInteriorCenter`,
`checkInteriorBlockCenter`), geometric bisection operators, and recursive tree
checkers (`checkSliceTree`, `checkInteriorPiece`, `checkInteriorBlock`) shared
verbatim between:
- `GaussianBAI.K4.IntDualSound` (pure Lean 4 kernel soundness & coverage proofs), and
- `GaussianBAI.K4.Replay` (the compiled Lean 4 native replayer `k4_replay`).

Keeping this module free of Mathlib imports lets `k4_replay` build in seconds while
every single leaf evaluation, saturation branch, pruning check, and geometric split
executed by `k4_replay` is kernel-proved sound in `GaussianBAI.K4.IntDualSound`.
-/

@[expose] public section
namespace GaussianBAI

namespace K4

/-! ### Exact Arbitrary-Precision Rational Arithmetic (Zero `Float`) -/

structure Q where
  n : Int
  d : Int
  deriving Repr, BEq, DecidableEq, Inhabited

def qNorm (n d : Int) : Q :=
  let (n', d') := if d < 0 then (-n, -d) else (n, d)
  if n' == 0 then ⟨0, 1⟩
  else
    let g : Int := Int.ofNat (Nat.gcd n'.natAbs d'.natAbs)
    ⟨n' / g, d' / g⟩

def qOfInt (x : Int) : Q := ⟨x, 1⟩
def qAdd (a b : Q) : Q := qNorm (a.n * b.d + b.n * a.d) (a.d * b.d)
def qSub (a b : Q) : Q := qNorm (a.n * b.d - b.n * a.d) (a.d * b.d)
def qMul (a b : Q) : Q := qNorm (a.n * b.n) (a.d * b.d)
def qDiv2 (a : Q) : Q := qNorm a.n (2 * a.d)
def qMid (a b : Q) : Q := qDiv2 (qAdd a b)
def qLe (a b : Q) : Bool := decide (a.n * b.d ≤ b.n * a.d)
def qLt (a b : Q) : Bool := decide (a.n * b.d < b.n * a.d)
def qEq (a b : Q) : Bool := decide (a.n * b.d = b.n * a.d)
def qMin (a b : Q) : Q := if qLe a b then a else b
def qAbs (a : Q) : Q := ⟨Int.ofNat a.n.natAbs, a.d⟩

def lcmPos (a b : Int) : Int := Int.ofNat (Nat.lcm a.natAbs b.natAbs)

def commonDenom (xs : List Q) : Int :=
  xs.foldl (fun acc q => lcmPos acc q.d) 1

def scaleNum (q : Q) (D : Int) : Int := q.n * (D / q.d)

/-! ### Exact Rational Constants for K = 4 -/

def qZero : Q := ⟨0, 1⟩
def qOne : Q := ⟨1, 1⟩
def qQuarter : Q := ⟨1, 4⟩
def qThird : Q := ⟨1, 3⟩
def qFifth : Q := ⟨1, 5⟩
def qTenth : Q := ⟨1, 10⟩
def qTwentieth : Q := ⟨1, 20⟩
def qCenterP : Q := ⟨9, 100⟩
def qSeven25 : Q := ⟨7, 25⟩
def qCenterR : Q := ⟨9, 25⟩
def qK1 : Q := ⟨11, 25⟩
def qK2 : Q := ⟨13, 25⟩
def qCmax : Q := ⟨11, 25⟩
def qSixFifths : Q := ⟨6, 5⟩
def qFiveHalves : Q := ⟨5, 2⟩

/-! ### 3D Gap Boxes, Cutoffs, and Grid Coverage -/

structure Box3Q where
  h0 : Q
  h1 : Q
  d20 : Q
  d21 : Q
  d30 : Q
  d31 : Q
  deriving Repr, BEq

def splitBoxH (b : Box3Q) : Box3Q × Box3Q :=
  let m := qMid b.h0 b.h1
  ({ b with h1 := m }, { b with h0 := m })

def splitBoxD2 (b : Box3Q) : Box3Q × Box3Q :=
  let m := qMid b.d20 b.d21
  ({ b with d21 := m }, { b with d20 := m })

def splitBoxD3 (b : Box3Q) : Box3Q × Box3Q :=
  let m := qMid b.d30 b.d31
  ({ b with d31 := m }, { b with d30 := m })

def c1LinQ (d2 d3 : Q) : Q := qAdd qQuarter (qMul qK1 (qAdd d2 (qDiv2 d3)))
def aLinQ (h d2 d3 : Q) : Q := qAdd qQuarter (qMul qK2 (qAdd h (qAdd d2 (qDiv2 d3))))
def c1ClampQ (d2 d3 : Q) : Q := qMin (c1LinQ d2 d3) qCmax
def aClampQ (h d2 d3 : Q) : Q := qMin (aLinQ h d2 d3) qCmax
def sliceLinQ (idx : Fin 4) (h d2 d3 : Q) : Q := if idx == 0 then c1LinQ d2 d3 else aLinQ h d2 d3
def sliceClampQ (idx : Fin 4) (h d2 d3 : Q) : Q := qMin (sliceLinQ idx h d2 d3) qCmax

def boxRadQ (b : Box3Q) : Q :=
  qAdd b.h1 (qAdd (qMul (qOfInt 2) b.d21) (qMul (qOfInt 3) b.d31))

/-- The 8 corners of `Box3Q` in lexicographic `(h, d2, d3)` order. -/
def boxCorners3Q (b : Box3Q) : List (Q × Q × Q) :=
  [(b.h0, b.d20, b.d30), (b.h0, b.d20, b.d31), (b.h0, b.d21, b.d30), (b.h0, b.d21, b.d31),
   (b.h1, b.d20, b.d30), (b.h1, b.d20, b.d31), (b.h1, b.d21, b.d30), (b.h1, b.d21, b.d31)]

def muOfGapQ (h d2 d3 : Q) : Q × Q × Q × Q :=
  let s23 := qAdd d2 d3
  (qAdd h s23, s23, d3, qZero)

/-- Exact grid coverage check: endpoints match `lo`/`hi` and cuts are strictly increasing. -/
def checkGridInc : List Q → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => qLt x y && checkGridInc (y :: rest)

def checkGridCoverBool (cuts : List Q) (lo hi : Q) : Bool :=
  match cuts with
  | [] => false
  | [_] => false
  | first :: second :: rest =>
      qEq first lo &&
      qEq ((second :: rest).getLast (List.cons_ne_nil second rest)) hi &&
      checkGridInc (first :: second :: rest)

/-! ### Part 6: Exact Slice Triangles, Leaf Verifiers, and Tree Checker -/

structure Vec3Q where
  x0 : Q
  x1 : Q
  x2 : Q
  deriving Repr, BEq

structure Tri3Q where
  v0 : Vec3Q
  v1 : Vec3Q
  v2 : Vec3Q
  deriving Repr, BEq

def midVec3Q (a b : Vec3Q) : Vec3Q :=
  ⟨qMid a.x0 b.x0, qMid a.x1 b.x1, qMid a.x2 b.x2⟩

def rootTri3Q : Tri3Q :=
  ⟨⟨qOne, qZero, qZero⟩, ⟨qZero, qOne, qZero⟩, ⟨qZero, qZero, qOne⟩⟩

def Tri3Q.get (T : Tri3Q) (i : Fin 3) : Vec3Q :=
  match i.val with
  | 0 => T.v0
  | 1 => T.v1
  | _ => T.v2

def Tri3Q.set (T : Tri3Q) (i : Fin 3) (v : Vec3Q) : Tri3Q :=
  match i.val with
  | 0 => { T with v0 := v }
  | 1 => { T with v1 := v }
  | _ => { T with v2 := v }

def splitTri3Q (T : Tri3Q) (ui uj : Fin 3) : Tri3Q × Tri3Q :=
  let m := midVec3Q (T.get ui) (T.get uj)
  (T.set uj m, T.set ui m)

def placeSlice4 (idx : Fin 4) (cVal o0 o1 o2 : Int) : Int × Int × Int × Int :=
  match idx.val with
  | 0 => (cVal, o0, o1, o2)
  | 1 => (o0, cVal, o1, o2)
  | 2 => (o0, o1, cVal, o2)
  | _ => (o0, o1, o2, cVal)

/-- Pure-integer verification of ONE vertex `v : Vec3Q` of a slice triangle across all 8 box
corners using `evalDual4NumInt` and `hessianDiagNumInt` (ZERO `Float`, ZERO divisions). -/
def verifySliceLinearVert (idx : Fin 4) (dc0 dc1 dc2 dcDen : Int) (isSat : Bool)
    (v : Vec3Q) (box : Box3Q) (u : UnpackedDual4) (dF : Int) : Bool :=
  let qT := commonDenom [v.x0, v.x1, v.x2]
  let tb0 := scaleNum v.x0 qT
  let tb1 := scaleNum v.x1 qT
  let tb2 := scaleNum v.x2 qT
  let r0 := qDiv2 (qSub box.h1 box.h0)
  let r1 := qDiv2 (qSub box.d21 box.d20)
  let r2 := qDiv2 (qSub box.d31 box.d30)
  let qR := commonDenom [r0, r1, r2]
  let r0i := scaleNum r0 qR
  let r1i := scaleNum r1 qR
  let r2i := scaleNum r2 qR
  let corners := boxCorners3Q box
  let cList := corners.map fun (h, d2, d3) => if isSat then qCmax else sliceLinQ idx h d2 d3
  let qC := commonDenom cList
  let uQuads := corners.map fun (h, d2, d3) => muOfGapQ h d2 d3
  let qU := commonDenom (uQuads.flatMap fun (u0, u1, u2, u3) => [u0, u1, u2, u3])
  let qP := qT * qC
  let denQ := 22 * u.pW * qP * qP * dF * dF * qU
  let qE := qT * dcDen
  let denP := 22 * u.pW * qE * qE * dF * dF * qR * qR
  let (e0, e1, e2, e3) := placeSlice4 idx qT (-tb0) (-tb1) (-tb2)
  let penTerm (dn ri dm0 dm1 dm2 dm3 : Int) : Int :=
    if dn == 0 then 0
    else
      let hNum := hessianDiagNumInt u dF qE (dn * e0) (dn * e1) (dn * e2) (dn * e3) dm0 dm1 dm2 dm3
      if hNum > 0 then hNum * ri * ri else 0
  let penNum :=
    if dc0 == 0 && dc1 == 0 && dc2 == 0 then 0
    else penTerm dc0 r0i 1 0 0 0 + penTerm dc1 r1i 1 1 0 0 + penTerm dc2 r2i 1 1 1 0
  let checkCorner (hc d2c d3c : Q) : Bool :=
    let cv := if isSat then qCmax else sliceLinQ idx hc d2c d3c
    let ck := scaleNum cv qC
    let rem := qC - ck
    let (p0, p1, p2, p3) := placeSlice4 idx (ck * qT) (rem * tb0) (rem * tb1) (rem * tb2)
    let (u0, u1, u2, u3) := muOfGapQ hc d2c d3c
    let qVal := evalDual4NumInt u dF qP qU p0 p1 p2 p3
      (scaleNum u0 qU) (scaleNum u1 qU) (scaleNum u2 qU) (scaleNum u3 qU)
    if penNum == 0 then decide (3 * denQ ≤ 32 * qVal)
    else decide (3 * denQ * denP ≤ 32 * (qVal * denP - penNum * denQ))
  corners.all fun (hc, d2c, d3c) => checkCorner hc d2c d3c

def verifySliceLinear (idx : Fin 4) (dc0 dc1 dc2 dcDen : Int) (isSat : Bool)
    (T : Tri3Q) (box : Box3Q) (u : UnpackedDual4) (dF : Int) : Bool :=
  verifySliceLinearVert idx dc0 dc1 dc2 dcDen isSat T.v0 box u dF &&
  verifySliceLinearVert idx dc0 dc1 dc2 dcDen isSat T.v1 box u dF &&
  verifySliceLinearVert idx dc0 dc1 dc2 dcDen isSat T.v2 box u dF

def verifySliceDual (idx : Fin 4) (T : Tri3Q) (box : Box3Q)
    (d : Dual4Int) (dLam dF : Int) : Bool :=
  match unpackDual4Int d dLam dF with
  | none => false
  | some u =>
      let cLo := sliceLinQ idx box.h0 box.d20 box.d30
      let cHi := sliceLinQ idx box.h1 box.d21 box.d31
      let (dc0, dc1, dc2, dcDen) := if idx == 0 then (0, 22, 11, 50) else (26, 26, 13, 50)
      if qLe cHi qCmax then
        verifySliceLinear idx dc0 dc1 dc2 dcDen false T box u dF
      else if qLe qCmax cLo then
        verifySliceLinear idx 0 0 0 1 true T box u dF
      else
        qLe cHi qOne &&
        verifySliceLinear idx dc0 dc1 dc2 dcDen false T box u dF &&
        verifySliceLinear idx 0 0 0 1 true T box u dF

def checkSliceCenter (idx : Fin 4) (T : Tri3Q) (box : Box3Q) : Bool :=
  let cLo := sliceClampQ idx box.h0 box.d20 box.d30
  let cHi := sliceClampQ idx box.h1 box.d21 box.d31
  let okRem (cv : Q) (v : Vec3Q) : Bool :=
    let rem := qSub qOne cv
    qLe (qAbs (qSub (qMul rem v.x0) qQuarter)) qCenterP &&
    qLe (qAbs (qSub (qMul rem v.x1) qQuarter)) qCenterP &&
    qLe (qAbs (qSub (qMul rem v.x2) qQuarter)) qCenterP
  qLe (boxRadQ box) qCenterR &&
  qLe (qAbs (qSub cLo qQuarter)) qCenterP &&
  qLe (qAbs (qSub cHi qQuarter)) qCenterP &&
  okRem cLo T.v0 && okRem cLo T.v1 && okRem cLo T.v2 &&
  okRem cHi T.v0 && okRem cHi T.v1 && okRem cHi T.v2

def checkSliceCorner (idx : Fin 4) (T : Tri3Q) (box : Box3Q) : Bool :=
  let cLo := sliceClampQ idx box.h0 box.d20 box.d30
  let remMax := qSub qOne cLo
  let okPair (a b : Vec3Q → Q) : Bool :=
    qLe (qMul (a T.v0) remMax) qTwentieth && qLe (qMul (b T.v0) remMax) qTwentieth &&
    qLe (qMul (a T.v1) remMax) qTwentieth && qLe (qMul (b T.v1) remMax) qTwentieth &&
    qLe (qMul (a T.v2) remMax) qTwentieth && qLe (qMul (b T.v2) remMax) qTwentieth
  qLe box.h1 qFifth && qLe box.d21 qTwentieth && qLe box.d31 qTenth &&
  (okPair Vec3Q.x1 Vec3Q.x2 || okPair Vec3Q.x0 Vec3Q.x2 || okPair Vec3Q.x0 Vec3Q.x1)

inductive SliceTree where
  | center
  | corner
  | dual (d : Dual4Int)
  | splitT (ui uj : Fin 3) (l r : SliceTree)
  | splitH (l r : SliceTree)
  | splitD2 (l r : SliceTree)
  | splitD3 (l r : SliceTree)

def checkSliceTree (idx : Fin 4) (dLam dF : Int) : SliceTree → Tri3Q → Box3Q → Bool
  | .center, T, box => checkSliceCenter idx T box
  | .corner, T, box => checkSliceCorner idx T box
  | .dual d, T, box => verifySliceDual idx T box d dLam dF
  | .splitT ui uj l r, T, box =>
      decide (ui ≠ uj) &&
      let (T1, T2) := splitTri3Q T ui uj
      checkSliceTree idx dLam dF l T1 box && checkSliceTree idx dLam dF r T2 box
  | .splitH l r, T, box =>
      let (b1, b2) := splitBoxH box
      checkSliceTree idx dLam dF l T b1 && checkSliceTree idx dLam dF r T b2
  | .splitD2 l r, T, box =>
      let (b1, b2) := splitBoxD2 box
      checkSliceTree idx dLam dF l T b1 && checkSliceTree idx dLam dF r T b2
  | .splitD3 l r, T, box =>
      let (b1, b2) := splitBoxD3 box
      checkSliceTree idx dLam dF l T b1 && checkSliceTree idx dLam dF r T b2

/-! ### Part 7: Coupled 3-Regime Interior Vertex Maps, Verifiers, and Tree Checker -/

structure Vec4Q where
  x0 : Q
  x1 : Q
  x2 : Q
  x3 : Q
  deriving Repr, BEq

/-- Affine vertex map `p(c1, a) = b0 + b1 * c1 + b2 * a`. -/
structure VMapQ where
  b0 : Vec4Q
  b1 : Vec4Q
  b2 : Vec4Q
  deriving Repr, BEq

def mkVec4Q (a0 a1 a2 a3 : Int) : Vec4Q := ⟨qOfInt a0, qOfInt a1, qOfInt a2, qOfInt a3⟩

def midVec4Q (a b : Vec4Q) : Vec4Q :=
  ⟨qMid a.x0 b.x0, qMid a.x1 b.x1, qMid a.x2 b.x2, qMid a.x3 b.x3⟩

def midVMapQ (a b : VMapQ) : VMapQ :=
  ⟨midVec4Q a.b0 b.b0, midVec4Q a.b1 b.b1, midVec4Q a.b2 b.b2⟩

def evalVMapQ (v : VMapQ) (c1 a : Q) : Vec4Q :=
  ⟨qAdd v.b0.x0 (qAdd (qMul v.b1.x0 c1) (qMul v.b2.x0 a)),
   qAdd v.b0.x1 (qAdd (qMul v.b1.x1 c1) (qMul v.b2.x1 a)),
   qAdd v.b0.x2 (qAdd (qMul v.b1.x2 c1) (qMul v.b2.x2 a)),
   qAdd v.b0.x3 (qAdd (qMul v.b1.x3 c1) (qMul v.b2.x3 a))⟩

def vmV1 : VMapQ := ⟨mkVec4Q 1 0 0 0, mkVec4Q 0 0 0 0, mkVec4Q (-3) 1 1 1⟩
def vmV2 : VMapQ := ⟨mkVec4Q 0 1 0 0, mkVec4Q 1 (-1) 0 0, mkVec4Q 0 (-2) 1 1⟩
def vmV3 : VMapQ := ⟨mkVec4Q 0 0 1 0, mkVec4Q 1 0 (-1) 0, mkVec4Q 0 1 (-2) 1⟩
def vmV4 : VMapQ := ⟨mkVec4Q 0 0 0 1, mkVec4Q 1 0 0 (-1), mkVec4Q 0 1 1 (-2)⟩
def vmU2 : VMapQ := ⟨mkVec4Q 0 1 0 0, mkVec4Q 0 0 0 0, mkVec4Q 0 (-2) 1 1⟩
def vmU3 : VMapQ := ⟨mkVec4Q 0 0 1 0, mkVec4Q 0 0 0 0, mkVec4Q 0 1 (-2) 1⟩
def vmU4 : VMapQ := ⟨mkVec4Q 0 0 0 1, mkVec4Q 0 0 0 0, mkVec4Q 0 1 1 (-2)⟩
def vmQ2 : VMapQ := ⟨mkVec4Q 1 0 0 0, mkVec4Q 0 0 0 0, mkVec4Q (-2) 0 1 1⟩
def vmQ3 : VMapQ := ⟨mkVec4Q 1 0 0 0, mkVec4Q 0 0 0 0, mkVec4Q (-2) 1 0 1⟩
def vmQ4 : VMapQ := ⟨mkVec4Q 1 0 0 0, mkVec4Q 0 0 0 0, mkVec4Q (-2) 1 1 0⟩
def vmZ1 : VMapQ := ⟨mkVec4Q 0 0 1 0, mkVec4Q 1 0 (-1) 0, mkVec4Q 0 1 (-1) 0⟩
def vmZ2 : VMapQ := ⟨mkVec4Q 0 1 0 0, mkVec4Q 1 (-1) 0 0, mkVec4Q 0 (-1) 1 0⟩
def vmZ3 : VMapQ := ⟨mkVec4Q 0 0 0 1, mkVec4Q 1 0 0 (-1), mkVec4Q 0 0 1 (-1)⟩
def vmZ4 : VMapQ := ⟨mkVec4Q 0 0 1 0, mkVec4Q 1 0 (-1) 0, mkVec4Q 0 0 (-1) 1⟩
def vmZ5 : VMapQ := ⟨mkVec4Q 0 1 0 0, mkVec4Q 1 (-1) 0 0, mkVec4Q 0 (-1) 0 1⟩
def vmZ6 : VMapQ := ⟨mkVec4Q 0 0 0 1, mkVec4Q 1 0 0 (-1), mkVec4Q 0 1 0 (-1)⟩

structure Tet4Q where
  v0 : VMapQ
  v1 : VMapQ
  v2 : VMapQ
  v3 : VMapQ
  deriving Repr, BEq

structure Prism6Q where
  b0 : VMapQ
  b1 : VMapQ
  b2 : VMapQ
  t0 : VMapQ
  t1 : VMapQ
  t2 : VMapQ
  deriving Repr, BEq

inductive PieceShape where
  | tet (t : Tet4Q)
  | prism (p : Prism6Q)
  deriving Repr, BEq

def PieceShape.verts : PieceShape → List VMapQ
  | .tet t => [t.v0, t.v1, t.v2, t.v3]
  | .prism p => [p.b0, p.b1, p.b2, p.t0, p.t1, p.t2]

def pieceR1Q : PieceShape := .tet ⟨vmV1, vmV2, vmV3, vmV4⟩
def pieceR2Q : PieceShape := .prism ⟨vmU2, vmU3, vmU4, vmV2, vmV3, vmV4⟩
def pieceR3_0Q : PieceShape := .prism ⟨vmU2, vmU3, vmU4, vmQ2, vmQ3, vmQ4⟩
def pieceR3_1Q : PieceShape := .prism ⟨vmQ4, vmQ4, vmQ2, vmZ1, vmZ2, vmZ3⟩
def pieceR3_2Q : PieceShape := .prism ⟨vmQ4, vmQ2, vmQ2, vmZ1, vmZ3, vmZ4⟩
def pieceR3_3Q : PieceShape := .prism ⟨vmQ4, vmQ2, vmQ3, vmZ1, vmZ4, vmZ5⟩
def pieceR3_4Q : PieceShape := .prism ⟨vmQ4, vmQ3, vmQ3, vmZ1, vmZ5, vmZ6⟩

def Tet4Q.get (t : Tet4Q) (i : Fin 4) : VMapQ :=
  match i.val with
  | 0 => t.v0
  | 1 => t.v1
  | 2 => t.v2
  | _ => t.v3

def Tet4Q.set (t : Tet4Q) (i : Fin 4) (w : VMapQ) : Tet4Q :=
  match i.val with
  | 0 => { t with v0 := w }
  | 1 => { t with v1 := w }
  | 2 => { t with v2 := w }
  | _ => { t with v3 := w }

def splitTet4Q (t : Tet4Q) (ui uj : Fin 4) : Tet4Q × Tet4Q :=
  let m := midVMapQ (t.get ui) (t.get uj)
  (t.set uj m, t.set ui m)

def splitPrism6TQ (p : Prism6Q) : Prism6Q × Prism6Q :=
  let m0 := midVMapQ p.b0 p.t0
  let m1 := midVMapQ p.b1 p.t1
  let m2 := midVMapQ p.b2 p.t2
  (⟨p.b0, p.b1, p.b2, m0, m1, m2⟩, ⟨m0, m1, m2, p.t0, p.t1, p.t2⟩)

def Prism6Q.getB (p : Prism6Q) (i : Fin 3) : VMapQ :=
  match i.val with
  | 0 => p.b0
  | 1 => p.b1
  | _ => p.b2

def Prism6Q.getT (p : Prism6Q) (i : Fin 3) : VMapQ :=
  match i.val with
  | 0 => p.t0
  | 1 => p.t1
  | _ => p.t2

def Prism6Q.setPair (p : Prism6Q) (i : Fin 3) (mb mt : VMapQ) : Prism6Q :=
  match i.val with
  | 0 => { p with b0 := mb, t0 := mt }
  | 1 => { p with b1 := mb, t1 := mt }
  | _ => { p with b2 := mb, t2 := mt }

def splitPrism6EQ (p : Prism6Q) (ui uj : Fin 3) : Prism6Q × Prism6Q :=
  let mb := midVMapQ (p.getB ui) (p.getB uj)
  let mt := midVMapQ (p.getT ui) (p.getT uj)
  (p.setPair uj mb mt, p.setPair ui mb mt)

/-- Pure-integer verification of ONE affine vertex map `v : VMapQ` across all 8 box corners in
mode `(c1Lin, aLin)` using `evalDual4NumInt` and `hessianDiagNumInt` (ZERO `Float`). -/
def verifyCoupledVert (v : VMapQ) (c1Lin aLin : Bool) (box : Box3Q)
    (u : UnpackedDual4) (dF : Int) : Bool :=
  let qB := commonDenom
    [v.b0.x0, v.b0.x1, v.b0.x2, v.b0.x3,
     v.b1.x0, v.b1.x1, v.b1.x2, v.b1.x3,
     v.b2.x0, v.b2.x1, v.b2.x2, v.b2.x3]
  let b00 := scaleNum v.b0.x0 qB; let b01 := scaleNum v.b0.x1 qB
  let b02 := scaleNum v.b0.x2 qB; let b03 := scaleNum v.b0.x3 qB
  let b10 := scaleNum v.b1.x0 qB; let b11 := scaleNum v.b1.x1 qB
  let b12 := scaleNum v.b1.x2 qB; let b13 := scaleNum v.b1.x3 qB
  let b20 := scaleNum v.b2.x0 qB; let b21 := scaleNum v.b2.x1 qB
  let b22 := scaleNum v.b2.x2 qB; let b23 := scaleNum v.b2.x3 qB
  let r0 := qDiv2 (qSub box.h1 box.h0)
  let r1 := qDiv2 (qSub box.d21 box.d20)
  let r2 := qDiv2 (qSub box.d31 box.d30)
  let qR := commonDenom [r0, r1, r2]
  let r0i := scaleNum r0 qR; let r1i := scaleNum r1 qR; let r2i := scaleNum r2 qR
  let corners := boxCorners3Q box
  let c1List := corners.map fun (_, d2, d3) => if c1Lin then c1LinQ d2 d3 else qCmax
  let aList := corners.map fun (h, d2, d3) => if aLin then aLinQ h d2 d3 else qCmax
  let qC := commonDenom (c1List ++ aList)
  let uQuads := corners.map fun (h, d2, d3) => muOfGapQ h d2 d3
  let qU := commonDenom (uQuads.flatMap fun (u0, u1, u2, u3) => [u0, u1, u2, u3])
  let qP := qB * qC
  let denQ := 22 * u.pW * qP * qP * dF * dF * qU
  let qT := 50 * qB
  let denP := 22 * u.pW * qT * qT * dF * dF * qR * qR
  let (d10, d11, d12) := if c1Lin then (0, 22, 11) else (0, 0, 0)
  let (da0, da1, da2) := if aLin then (26, 26, 13) else (0, 0, 0)
  let penTerm (d1r dar ri dm0 dm1 dm2 dm3 : Int) : Int :=
    if d1r == 0 && dar == 0 then 0
    else
      let e0 := b10 * d1r + b20 * dar
      let e1 := b11 * d1r + b21 * dar
      let e2 := b12 * d1r + b22 * dar
      let e3 := b13 * d1r + b23 * dar
      let hNum := hessianDiagNumInt u dF qT e0 e1 e2 e3 dm0 dm1 dm2 dm3
      if hNum > 0 then hNum * ri * ri else 0
  let penNum :=
    penTerm d10 da0 r0i 1 0 0 0 +
    penTerm d11 da1 r1i 1 1 0 0 +
    penTerm d12 da2 r2i 1 1 1 0
  let checkCorner (hc d2c d3c : Q) : Bool :=
    let c1v := if c1Lin then c1LinQ d2c d3c else qCmax
    let av := if aLin then aLinQ hc d2c d3c else qCmax
    let c1k := scaleNum c1v qC
    let ak := scaleNum av qC
    let p0 := b00 * qC + b10 * c1k + b20 * ak
    let p1 := b01 * qC + b11 * c1k + b21 * ak
    let p2 := b02 * qC + b12 * c1k + b22 * ak
    let p3 := b03 * qC + b13 * c1k + b23 * ak
    let (u0, u1, u2, u3) := muOfGapQ hc d2c d3c
    let qVal := evalDual4NumInt u dF qP qU p0 p1 p2 p3
      (scaleNum u0 qU) (scaleNum u1 qU) (scaleNum u2 qU) (scaleNum u3 qU)
    if penNum == 0 then decide (3 * denQ ≤ 32 * qVal)
    else decide (3 * denQ * denP ≤ 32 * (qVal * denP - penNum * denQ))
  corners.all fun (hc, d2c, d3c) => checkCorner hc d2c d3c

def verifyCoupledMode (Bverts : List VMapQ) (c1Lin aLin : Bool) (box : Box3Q)
    (u : UnpackedDual4) (dF : Int) : Bool :=
  Bverts.all fun v => verifyCoupledVert v c1Lin aLin box u dF

def verifyInteriorDual (Bverts : List VMapQ) (box : Box3Q)
    (d : Dual4Int) (dLam dF : Int) : Bool :=
  match unpackDual4Int d dLam dF with
  | none => false
  | some u =>
      let c1LinLo := c1LinQ box.d20 box.d30
      let c1LinHi := c1LinQ box.d21 box.d31
      let aLinLo := aLinQ box.h0 box.d20 box.d30
      let aLinHi := aLinQ box.h1 box.d21 box.d31
      let (needC1Lin, needC1Sat) :=
        if qLe c1LinHi qCmax then (true, false)
        else if qLe qCmax c1LinLo then (false, true)
        else (true, true)
      let (needALin, needASat) :=
        if qLe aLinHi qCmax then (true, false)
        else if qLe qCmax aLinLo then (false, true)
        else (true, true)
      -- Since c1_lin ≤ a_lin everywhere on h, d2, d3 ≥ 0, (!c1Lin && aLin) is impossible!
      let okLL := !(needC1Lin && needALin) || verifyCoupledMode Bverts true true box u dF
      let okLS := !(needC1Lin && needASat) || verifyCoupledMode Bverts true false box u dF
      let okSS := !(needC1Sat && needASat) || verifyCoupledMode Bverts false false box u dF
      okLL && okLS && okSS

def checkInteriorEmpty (regime : Nat) (box : Box3Q) : Bool :=
  let c1l := c1ClampQ box.d20 box.d30
  let c1h := c1ClampQ box.d21 box.d31
  let al := aClampQ box.h0 box.d20 box.d30
  let ah := aClampQ box.h1 box.d21 box.d31
  if regime == 1 then qLt qThird al
  else if regime == 2 then qLt ah qThird || qLt qOne (qAdd c1l (qMul (qOfInt 2) al))
  else if regime == 3 then qLt (qAdd c1h (qMul (qOfInt 2) ah)) qOne
  else false

def checkInteriorCenter (Bverts : List VMapQ) (box : Box3Q) : Bool :=
  let c1l := c1ClampQ box.d20 box.d30
  let c1h := c1ClampQ box.d21 box.d31
  let al := aClampQ box.h0 box.d20 box.d30
  let ah := aClampQ box.h1 box.d21 box.d31
  let okV (c1v av : Q) (v : VMapQ) : Bool :=
    let p := evalVMapQ v c1v av
    qLe (qAbs (qSub p.x0 qQuarter)) qCenterP &&
    qLe (qAbs (qSub p.x1 qQuarter)) qCenterP &&
    qLe (qAbs (qSub p.x2 qQuarter)) qCenterP &&
    qLe (qAbs (qSub p.x3 qQuarter)) qCenterP
  qLe (boxRadQ box) qCenterR &&
  Bverts.all fun v => okV c1l al v && okV c1l ah v && okV c1h al v && okV c1h ah v

def checkInteriorBlockCenter (box : Box3Q) : Bool :=
  let ah := aClampQ box.h1 box.d21 box.d31
  qLe (boxRadQ box) qCenterR && qLe ah qSeven25

def needRegime1 (box : Box3Q) : Bool :=
  qLe (aClampQ box.h0 box.d20 box.d30) qThird

def needRegime2 (box : Box3Q) : Bool :=
  let c1l := c1ClampQ box.d20 box.d30
  let al := aClampQ box.h0 box.d20 box.d30
  let ah := aClampQ box.h1 box.d21 box.d31
  qLe qThird ah && qLe (qAdd c1l (qMul (qOfInt 2) al)) qOne

def needRegime3 (box : Box3Q) : Bool :=
  let c1h := c1ClampQ box.d21 box.d31
  let ah := aClampQ box.h1 box.d21 box.d31
  qLe qOne (qAdd c1h (qMul (qOfInt 2) ah))

inductive InteriorTree where
  | empty
  | center
  | dual (d : Dual4Int)
  | splitPT (l r : InteriorTree)
  | splitTet (ui uj : Fin 4) (l r : InteriorTree)
  | splitPE (ui uj : Fin 3) (l r : InteriorTree)
  | splitH (l r : InteriorTree)
  | splitD2 (l r : InteriorTree)
  | splitD3 (l r : InteriorTree)

def checkInteriorPiece (regime : Nat) (dLam dF : Int) :
    InteriorTree → PieceShape → Box3Q → Bool
  | .empty, _, box => checkInteriorEmpty regime box
  | .center, sh, box => checkInteriorCenter sh.verts box
  | .dual d, sh, box => verifyInteriorDual sh.verts box d dLam dF
  | .splitPT l r, .prism p, box =>
      let (p1, p2) := splitPrism6TQ p
      checkInteriorPiece regime dLam dF l (.prism p1) box &&
      checkInteriorPiece regime dLam dF r (.prism p2) box
  | .splitPT _ _, .tet _, _ => false
  | .splitTet ui uj l r, .tet t, box =>
      decide (ui ≠ uj) &&
      let (t1, t2) := splitTet4Q t ui uj
      checkInteriorPiece regime dLam dF l (.tet t1) box &&
      checkInteriorPiece regime dLam dF r (.tet t2) box
  | .splitTet _ _ _ _, .prism _, _ => false
  | .splitPE ui uj l r, .prism p, box =>
      decide (ui ≠ uj) &&
      let (p1, p2) := splitPrism6EQ p ui uj
      checkInteriorPiece regime dLam dF l (.prism p1) box &&
      checkInteriorPiece regime dLam dF r (.prism p2) box
  | .splitPE _ _ _ _, .tet _, _ => false
  | .splitH l r, sh, box =>
      let (b1, b2) := splitBoxH box
      checkInteriorPiece regime dLam dF l sh b1 &&
      checkInteriorPiece regime dLam dF r sh b2
  | .splitD2 l r, sh, box =>
      let (b1, b2) := splitBoxD2 box
      checkInteriorPiece regime dLam dF l sh b1 &&
      checkInteriorPiece regime dLam dF r sh b2
  | .splitD3 l r, sh, box =>
      let (b1, b2) := splitBoxD3 box
      checkInteriorPiece regime dLam dF l sh b1 &&
      checkInteriorPiece regime dLam dF r sh b2

inductive InteriorBlock where
  | center
  | regimes (r1 : Option InteriorTree) (r2 : Option InteriorTree)
      (r3 : Option (InteriorTree × InteriorTree × InteriorTree × InteriorTree × InteriorTree))

def checkInteriorBlock (dLam dF : Int) (blk : InteriorBlock) (box : Box3Q) : Bool :=
  match blk with
  | .center => checkInteriorBlockCenter box
  | .regimes r1 r2 r3 =>
      let ok1 :=
        if needRegime1 box then
          match r1 with
          | none => false
          | some tr => checkInteriorPiece 1 dLam dF tr pieceR1Q box
        else true
      let ok2 :=
        if needRegime2 box then
          match r2 with
          | none => false
          | some tr => checkInteriorPiece 2 dLam dF tr pieceR2Q box
        else true
      let ok3 :=
        if needRegime3 box then
          match r3 with
          | none => false
          | some (t0, t1, t2, t3, t4) =>
              checkInteriorPiece 3 dLam dF t0 pieceR3_0Q box &&
              checkInteriorPiece 3 dLam dF t1 pieceR3_1Q box &&
              checkInteriorPiece 3 dLam dF t2 pieceR3_2Q box &&
              checkInteriorPiece 3 dLam dF t3 pieceR3_3Q box &&
              checkInteriorPiece 3 dLam dF t4 pieceR3_4Q box
        else true
      ok1 && ok2 && ok3

end K4

end GaussianBAI
end
