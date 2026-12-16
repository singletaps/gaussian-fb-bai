module

/-!
# Pure-Integer 4-Arm Dual Evaluator (Zero-Mathlib Computable Core)

This module contains the exact arbitrary-precision `Int` dual unpacker and evaluators
shared verbatim between:
- the Lean 4 formal soundness proofs (`GaussianBAI.K4.DualCore`), and
- the compiled Lean 4 native certificate replayer (`GaussianBAI.K4.Replay` / `k4_replay`).

Keeping this module free of Mathlib imports allows `k4_replay` to compile and link
to a native binary in seconds while sharing the exact same definitions checked by the kernel.
-/

@[expose] public section
namespace GaussianBAI

namespace K4

/-- Pure integer 4-arm dual certificate `(li[0..3], foff[0..11])` over `D_LAM, D_F`. -/
structure Dual4Int where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
  f01 : Int
  f02 : Int
  f03 : Int
  f10 : Int
  f12 : Int
  f13 : Int
  f20 : Int
  f21 : Int
  f23 : Int
  f30 : Int
  f31 : Int
  f32 : Int
  deriving Repr, DecidableEq

/-- Exact integer 4-arm dual precomputation matching `unpack_dual_ints(4, ...)` verbatim. -/
structure UnpackedDual4 where
  F : Array (Array Int)
  dW : Int
  pW : Int
  cNum : Array Int
  qNum : Array Int

def unpackDual4Int (d : Dual4Int) (dLam dF : Int) : Option UnpackedDual4 :=
  if !(0 < dLam && 0 < dF &&
       0 ≤ d.l0 && 0 ≤ d.l1 && 0 ≤ d.l2 && 0 ≤ d.l3 &&
       d.l0 + d.l1 + d.l2 + d.l3 == dLam &&
       d.f01 ≤ 0 && d.f02 ≤ 0 && d.f03 ≤ 0 &&
       d.f10 ≤ 0 && d.f12 ≤ 0 && d.f13 ≤ 0 &&
       d.f20 ≤ 0 && d.f21 ≤ 0 && d.f23 ≤ 0 &&
       d.f30 ≤ 0 && d.f31 ≤ 0 && d.f32 ≤ 0) then none
  else
    let f00 := -(d.f01 + d.f02 + d.f03)
    let f11 := -(d.f10 + d.f12 + d.f13)
    let f22 := -(d.f20 + d.f21 + d.f23)
    let f33 := -(d.f30 + d.f31 + d.f32)
    let F : Array (Array Int) :=
      #[#[f00, d.f01, d.f02, d.f03],
        #[d.f10, f11, d.f12, d.f13],
        #[d.f20, d.f21, f22, d.f23],
        #[d.f30, d.f31, d.f32, f33]]
    let dW := 100 * dLam
    let w0 := 11 * dLam + 56 * d.l0
    let w1 := 11 * dLam + 56 * d.l1
    let w2 := 11 * dLam + 56 * d.l2
    let w3 := 11 * dLam + 56 * d.l3
    let pW := w0 * w1 * w2 * w3
    let r0 := w1 * w2 * w3
    let r1 := w0 * w2 * w3
    let r2 := w0 * w1 * w3
    let r3 := w0 * w1 * w2
    let rowC (row : Array Int) (fii : Int) : Int :=
      2 * dF * pW * fii - dW * (row[0]! * row[0]! * r0 + row[1]! * row[1]! * r1 +
        row[2]! * row[2]! * r2 + row[3]! * row[3]! * r3)
    let cNum := #[rowC F[0]! f00, rowC F[1]! f11, rowC F[2]! f22, rowC F[3]! f33]
    let qNum := #[100 * pW - 11 * dW * r0, 100 * pW - 11 * dW * r1,
                  100 * pW - 11 * dW * r2, 100 * pW - 11 * dW * r3]
    if qNum[0]! < 0 || qNum[1]! < 0 || qNum[2]! < 0 || qNum[3]! < 0 then none
    else some ⟨F, dW, pW, cNum, qNum⟩

/-- Pure-integer single-vertex evaluation of `dualLB4` matching `verify_slice_linear_exact` and
`verify_coupled_interior_mode_exact` over common denominator `22 * pW * qP^2 * dF^2 * qU`. -/
def evalDual4NumInt (u : UnpackedDual4) (dF qP qU : Int)
    (p0 p1 p2 p3 u0 u1 u2 u3 : Int) : Int :=
  let F := u.F
  let fb0 := p0 * (F[0]!)[0]! + p1 * (F[1]!)[0]! + p2 * (F[2]!)[0]! + p3 * (F[3]!)[0]!
  let fb1 := p0 * (F[0]!)[1]! + p1 * (F[1]!)[1]! + p2 * (F[2]!)[1]! + p3 * (F[3]!)[1]!
  let fb2 := p0 * (F[0]!)[2]! + p1 * (F[1]!)[2]! + p2 * (F[2]!)[2]! + p3 * (F[3]!)[2]!
  let fb3 := p0 * (F[0]!)[3]! + p1 * (F[1]!)[3]! + p2 * (F[2]!)[3]! + p3 * (F[3]!)[3]!
  let t1 := (p0 * u.cNum[0]! + p1 * u.cNum[1]! + p2 * u.cNum[2]! + p3 * u.cNum[3]!) * (11 * qP * qU)
  let t2 := (fb0 * u0 + fb1 * u1 + fb2 * u2 + fb3 * u3) * (22 * u.pW * qP * dF)
  let t3 := (u.qNum[0]! * fb0 * fb0 + u.qNum[1]! * fb1 * fb1 +
             u.qNum[2]! * fb2 * fb2 + u.qNum[3]! * fb3 * fb3) * qU
  t1 - t2 - t3

/-- Pure-integer directional second-derivative numerator `H_rr * (11 * pW * qE^2 * dF^2)`
for `e_int / qE = ∂p/∂u_r` and `dmu_r = ∂μ/∂u_r` (`(1,0,0,0)`, `(1,1,0,0)`, or `(1,1,1,0)`). -/
def hessianDiagNumInt (u : UnpackedDual4) (dF qE : Int)
    (e0 e1 e2 e3 dm0 dm1 dm2 dm3 : Int) : Int :=
  let F := u.F
  let fb0 := e0 * (F[0]!)[0]! + e1 * (F[1]!)[0]! + e2 * (F[2]!)[0]! + e3 * (F[3]!)[0]!
  let fb1 := e0 * (F[0]!)[1]! + e1 * (F[1]!)[1]! + e2 * (F[2]!)[1]! + e3 * (F[3]!)[1]!
  let fb2 := e0 * (F[0]!)[2]! + e1 * (F[1]!)[2]! + e2 * (F[2]!)[2]! + e3 * (F[3]!)[2]!
  let fb3 := e0 * (F[0]!)[3]! + e1 * (F[1]!)[3]! + e2 * (F[2]!)[3]! + e3 * (F[3]!)[3]!
  let qe := u.qNum[0]! * fb0 * fb0 + u.qNum[1]! * fb1 * fb1 +
            u.qNum[2]! * fb2 * fb2 + u.qNum[3]! * fb3 * fb3
  let dot := fb0 * dm0 + fb1 * dm1 + fb2 * dm2 + fb3 * dm3
  (-22) * u.pW * qE * dF * dot - qe

end K4

end GaussianBAI
end
