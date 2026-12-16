module

/-! Types and pure-integer 4D De Casteljau + Bernstein-to-monomial checkers for Part 4 (Giant Origin Center Ball). -/
@[expose] public section
namespace GaussianBAI.Certs.K4CenterBall

inductive DC4Tree where
  | leaf
  | split (ax : Nat) (l r : DC4Tree)
  deriving Repr, DecidableEq

structure Mono4 where
  c : Int
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  deriving Repr, DecidableEq

def dcStepV {α : Type} (add : α → α → α) : List α → List α
  | [] => []
  | [_] => []
  | a :: b :: rest => add a b :: dcStepV add (b :: rest)

def dcLeftVGo {α : Type} (add : α → α → α) (scale : Int → α → α) (d : Nat) : List α → List α
  | [] => []
  | a :: rest => scale (2 ^ d) a :: match d with | 0 => [] | d' + 1 => dcLeftVGo add scale d' (dcStepV add (a :: rest))

def dcRightVGo {α : Type} (add : α → α → α) (scale : Int → α → α) (zero : α) (d : Nat) : List α → List α
  | [] => []
  | xs =>
    let last := xs.getLastD zero
    match d with
    | 0 => [last]
    | d' + 1 => dcRightVGo add scale zero d' (dcStepV add xs) ++ [scale (2 ^ d) last]

def dcLeftV {α : Type} (add : α → α → α) (scale : Int → α → α) (b : List α) : List α :=
  dcLeftVGo add scale (b.length - 1) b

def dcRightV {α : Type} (add : α → α → α) (scale : Int → α → α) (zero : α) (b : List α) : List α :=
  dcRightVGo add scale zero (b.length - 1) b

def addL {α : Type} (add : α → α → α) : List α → List α → List α
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => add a b :: addL add as bs

def add0 : Int → Int → Int := (· + ·)
def scale0 : Int → Int → Int := (· * ·)
def add1 : List Int → List Int → List Int := addL add0
def scale1 (k : Int) : List Int → List Int := List.map (scale0 k)
def add2 : List (List Int) → List (List Int) → List (List Int) := addL add1
def scale2 (k : Int) : List (List Int) → List (List Int) := List.map (scale1 k)
def add3 : List (List (List Int)) → List (List (List Int)) → List (List (List Int)) := addL add2
def scale3 (k : Int) : List (List (List Int)) → List (List (List Int)) := List.map (scale2 k)

/-- Split a 4D nested list `T` along axis `ax ∈ {0,1,2,3}` via pure generic vector De Casteljau. -/
def dcSplit4D (ax : Nat) (T : List (List (List (List Int)))) :
    List (List (List (List Int))) × List (List (List (List Int))) :=
  match ax with
  | 0 => (dcLeftV add3 scale3 T, dcRightV add3 scale3 [] T)
  | 1 => (T.map (dcLeftV add2 scale2), T.map (dcRightV add2 scale2 []))
  | 2 => (T.map (·.map (dcLeftV add1 scale1)), T.map (·.map (dcRightV add1 scale1 [])))
  | 3 => (T.map (·.map (·.map (dcLeftV add0 scale0))), T.map (·.map (·.map (dcRightV add0 scale0 0))))
  | _ => (T, T)

def allNonneg4D (T : List (List (List (List Int)))) : Bool :=
  T.all fun c => c.all fun p => p.all fun r => r.all fun x => decide (0 ≤ x)

def checkDC4Tree (tr : DC4Tree) (T : List (List (List (List Int)))) : Bool :=
  match tr with
  | .leaf => allNonneg4D T
  | .split ax l r =>
    if ax > 3 then false
    else
      let (TL, TR) := dcSplit4D ax T
      checkDC4Tree l TL && checkDC4Tree r TR

def hasShape4Bool (n0 n1 n2 n3 : Nat) (T : List (List (List (List Int)))) : Bool :=
  T.length == n0 &&
  T.all fun c => c.length == n1 &&
    c.all fun p => p.length == n2 &&
      p.all fun r => r.length == n3

def bernToPowerV {α : Type} (add : α → α → α) (scale : Int → α → α) : List α → List α
  | [b0] => [b0]
  | [b0, b1] => [b0, add b1 (scale (-1) b0)]
  | [b0, b1, b2] => [b0, add (scale 2 b1) (scale (-2) b0), add (add b2 (scale (-2) b1)) b0]
  | [b0, b1, b2, b3] =>
      [b0,
       add (scale 3 b1) (scale (-3) b0),
       add (add (scale 3 b2) (scale (-6) b1)) (scale 3 b0),
       add (add (add b3 (scale (-3) b2)) (scale 3 b1)) (scale (-1) b0)]
  | [b0, b1, b2, b3, b4] =>
      [b0,
       add (scale 4 b1) (scale (-4) b0),
       add (add (scale 6 b2) (scale (-12) b1)) (scale 6 b0),
       add (add (add (scale 4 b3) (scale (-12) b2)) (scale 12 b1)) (scale (-4) b0),
       add (add (add (add b4 (scale (-4) b3)) (scale 6 b2)) (scale (-4) b1)) b0]
  | xs => xs

def bernToPower4D (T : List (List (List (List Int)))) : List (List (List (List Int))) :=
  let T0 := bernToPowerV add3 scale3 T
  let T1 := T0.map (bernToPowerV add2 scale2)
  let T2 := T1.map (·.map (bernToPowerV add1 scale1))
  T2.map (·.map (·.map (bernToPowerV add0 scale0)))

def toSparse1 (i0 i1 i2 : Nat) : Nat → List Int → List Mono4
  | _, [] => []
  | i3, x :: rest =>
    if x == 0 then toSparse1 i0 i1 i2 (i3 + 1) rest
    else Mono4.mk x i0 i1 i2 i3 :: toSparse1 i0 i1 i2 (i3 + 1) rest

def toSparse2 (i0 i1 : Nat) : Nat → List (List Int) → List Mono4
  | _, [] => []
  | i2, r :: rest => toSparse1 i0 i1 i2 0 r ++ toSparse2 i0 i1 (i2 + 1) rest

def toSparse3 (i0 : Nat) : Nat → List (List (List Int)) → List Mono4
  | _, [] => []
  | i1, p :: rest => toSparse2 i0 i1 0 p ++ toSparse3 i0 (i1 + 1) rest

def toSparse4Go : Nat → List (List (List (List Int))) → List Mono4
  | _, [] => []
  | i0, c :: rest => toSparse3 i0 0 c ++ toSparse4Go (i0 + 1) rest

def toSparse4 (P : List (List (List (List Int)))) : List Mono4 := toSparse4Go 0 P

end GaussianBAI.Certs.K4CenterBall
end
