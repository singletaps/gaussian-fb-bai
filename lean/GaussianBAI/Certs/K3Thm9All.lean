module

public import GaussianBAI.Certs.K3Thm9B1S0
public import GaussianBAI.Certs.K3Thm9B1S1
public import GaussianBAI.Certs.K3Thm9AS0
public import GaussianBAI.Certs.K3Thm9AS1
public import GaussianBAI.Certs.K3Thm9AS2
public import GaussianBAI.Certs.K3Thm9AS3
public import GaussianBAI.Certs.K3Thm9AS4
public import GaussianBAI.Certs.K3Thm9AS5
public import GaussianBAI.Certs.K3Thm9AS6
public import GaussianBAI.Certs.K3Thm9AS7
public import GaussianBAI.Certs.K3Thm9AS8
public import GaussianBAI.Certs.K3Thm9AS9
public import GaussianBAI.Certs.K3Thm9AS10
public import GaussianBAI.Certs.K3Thm9AS11
public import GaussianBAI.Certs.K3Thm9AS12
public import GaussianBAI.Certs.K3Thm9AS13
public import GaussianBAI.Certs.K3Thm9AS14

/-! # Unified root theorems stitching all Theorem 9 shards (7,408 leaves total) -/

@[expose] public section
namespace GaussianBAI.Certs.K3Thm9

private theorem b1_sP {r : Fin 3} {l ri : B1Tree} {pa pb dp sa sb dq : Int}
    (hl : checkB1Tree r l (2 * pa) (pa + pb) (2 * dp) sa sb dq = true)
    (hr : checkB1Tree r ri (pa + pb) (2 * pb) (2 * dp) sa sb dq = true) :
    checkB1Tree r (.splitP l ri) pa pb dp sa sb dq = true := by
  simp only [checkB1Tree, hl, hr, Bool.and_self]

private theorem b1_sQ {r : Fin 3} {l ri : B1Tree} {pa pb dp sa sb dq : Int}
    (hl : checkB1Tree r l pa pb dp (2 * sa) (sa + sb) (2 * dq) = true)
    (hr : checkB1Tree r ri pa pb dp (sa + sb) (2 * sb) (2 * dq) = true) :
    checkB1Tree r (.splitQ l ri) pa pb dp sa sb dq = true := by
  simp only [checkB1Tree, hl, hr, Bool.and_self]

private theorem a_sQ {r : Fin 3} {l ri : ATree} {T : PTri} {sa sb dq : Int}
    (hl : checkATree r l T (2 * sa) (sa + sb) (2 * dq) = true)
    (hr : checkATree r ri T (sa + sb) (2 * sb) (2 * dq) = true) :
    checkATree r (.splitQ l ri) T sa sb dq = true := by
  simp only [checkATree, hl, hr, Bool.and_self]

private theorem a_sT {r : Fin 3} {bi bj : Fin 3} {l ri : ATree} {T : PTri} {sa sb dq : Int}
    (hne : bi ≠ bj)
    (hl : checkATree r l (bisectPTriLeft T bi bj) sa sb dq = true)
    (hr : checkATree r ri (bisectPTriRight T bi bj) sa sb dq = true) :
    checkATree r (.splitT bi bj l ri) T sa sb dq = true := by
  simp only [checkATree, decide_eq_true hne, hl, hr, Bool.and_self]

def triA0 : PTri := ⟨1218, 1218, 1250, 1250, 1250, 1080, 3000⟩
def triA1 : PTri := ⟨1218, 1218, 1250, 1080, 1218, 1080, 3000⟩

def rootB1_0 : B1Tree := b1_r0
theorem ok_rootB1_0 : checkB1Tree 0 rootB1_0 250 267 600 0 63 100 = true := ok_b1_r0

def rootB1_1 : B1Tree := (.splitQ b1_r1L (.splitQ (.splitP (.splitQ b1_r1RLLL (.splitP b1_r1RLLRL b1_r1RLLRR)) b1_r1RLR) b1_r1RR))
theorem ok_rootB1_1 : checkB1Tree 1 rootB1_1 250 267 600 0 56 100 = true :=
  b1_sQ ok_b1_r1L
    (b1_sQ (b1_sP (b1_sQ ok_b1_r1RLLL (b1_sP ok_b1_r1RLLRL ok_b1_r1RLLRR)) ok_b1_r1RLR) ok_b1_r1RR)

def rootB1_2 : B1Tree := b1_r2
theorem ok_rootB1_2 : checkB1Tree 2 rootB1_2 250 267 600 0 81 100 = true := ok_b1_r2

def rootA_0_0 : ATree := (.splitQ a_r0t0L (.splitQ (.splitT 1 2 (.splitQ a_r0t0RLLL (.splitT 1 2 (.splitQ (.splitT 0 1 (.splitT 2 0 a_r0t0RLLRLLLL a_r0t0RLLRLLLR) a_r0t0RLLRLLR) (.splitT 0 1 a_r0t0RLLRLRL (.splitT 1 2 a_r0t0RLLRLRRL a_r0t0RLLRLRRR))) (.splitT 2 0 a_r0t0RLLRRL a_r0t0RLLRRR))) a_r0t0RLR) a_r0t0RR))
theorem ok_rootA_0_0 : checkATree 0 rootA_0_0 triA0 0 62 100 = true :=
  a_sQ ok_a_r0t0L
    (a_sQ
      (a_sT (by decide)
        (a_sQ ok_a_r0t0RLLL
          (a_sT (by decide)
            (a_sQ
              (a_sT (by decide)
                (a_sT (by decide) ok_a_r0t0RLLRLLLL ok_a_r0t0RLLRLLLR)
                ok_a_r0t0RLLRLLR)
              (a_sT (by decide)
                ok_a_r0t0RLLRLRL
                (a_sT (by decide) ok_a_r0t0RLLRLRRL ok_a_r0t0RLLRLRRR)))
            (a_sT (by decide) ok_a_r0t0RLLRRL ok_a_r0t0RLLRRR)))
        ok_a_r0t0RLR)
      ok_a_r0t0RR)

def rootA_0_1 : ATree := a_r0t1
theorem ok_rootA_0_1 : checkATree 0 rootA_0_1 triA1 0 62 100 = true := ok_a_r0t1

def rootA_1_0 : ATree := (.splitQ a_r1t0L (.splitQ (.splitT 1 2 (.splitQ a_r1t0RLLL (.splitT 1 2 (.splitQ (.splitT 0 1 (.splitT 2 0 a_r1t0RLLRLLLL a_r1t0RLLRLLLR) a_r1t0RLLRLLR) (.splitT 0 1 a_r1t0RLLRLRL (.splitT 1 2 a_r1t0RLLRLRRL a_r1t0RLLRLRRR))) (.splitT 2 0 (.splitQ a_r1t0RLLRRLL a_r1t0RLLRRLR) (.splitQ a_r1t0RLLRRRL a_r1t0RLLRRRR)))) a_r1t0RLR) (.splitT 1 2 a_r1t0RRL a_r1t0RRR)))
theorem ok_rootA_1_0 : checkATree 1 rootA_1_0 triA0 0 62 100 = true :=
  a_sQ ok_a_r1t0L
    (a_sQ
      (a_sT (by decide)
        (a_sQ ok_a_r1t0RLLL
          (a_sT (by decide)
            (a_sQ
              (a_sT (by decide)
                (a_sT (by decide) ok_a_r1t0RLLRLLLL ok_a_r1t0RLLRLLLR)
                ok_a_r1t0RLLRLLR)
              (a_sT (by decide)
                ok_a_r1t0RLLRLRL
                (a_sT (by decide) ok_a_r1t0RLLRLRRL ok_a_r1t0RLLRLRRR)))
            (a_sT (by decide)
              (a_sQ ok_a_r1t0RLLRRLL ok_a_r1t0RLLRRLR)
              (a_sQ ok_a_r1t0RLLRRRL ok_a_r1t0RLLRRRR))))
        ok_a_r1t0RLR)
      (a_sT (by decide) ok_a_r1t0RRL ok_a_r1t0RRR))

def rootA_1_1 : ATree := a_r1t1
theorem ok_rootA_1_1 : checkATree 1 rootA_1_1 triA1 0 62 100 = true := ok_a_r1t1

def rootA_2_0 : ATree := a_r2t0
theorem ok_rootA_2_0 : checkATree 2 rootA_2_0 triA0 0 76 100 = true := ok_a_r2t0

def rootA_2_1 : ATree := a_r2t1
theorem ok_rootA_2_1 : checkATree 2 rootA_2_1 triA1 0 76 100 = true := ok_a_r2t1

end GaussianBAI.Certs.K3Thm9
