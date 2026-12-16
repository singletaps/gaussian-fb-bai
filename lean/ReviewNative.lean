import ReviewSpec
import Lean.Data.Json

/-! Independent reader for the bundled certificate. It uses Lean's JSON
library, builds the typed trees in memory and delegates all mathematical
checks, including recursion, to the same function used in ReviewAssembly.
The native result is never added to the proof environment as an axiom. -/

set_option autoImplicit false

namespace BAIReview
open GaussianBAI.K4 Lean

abbrev Result := Except String

def readQ (x : Json) : Result Q := do
  let #[n,d] ← x.getArr? | throw "expected a rational pair"
  return ⟨← n.getInt?, ← d.getInt?⟩

def readIndex (n : Nat) (x : Json) : Result (Fin n) := do
  let i ← x.getNat?
  if h : i < n then return ⟨i, h⟩
  throw "bad subdivision index"

def readDual (p f : Json) : Result Dual4Int := do
  let #[a,b,c,d] ← p.getArr? | throw "expected 4 weights"
  let #[u,v,w,x,y,z,k,l,m,r,s,t] ← f.getArr? | throw "expected 12 flow entries"
  return ⟨← a.getInt?, ← b.getInt?, ← c.getInt?, ← d.getInt?,
          ← u.getInt?, ← v.getInt?, ← w.getInt?, ← x.getInt?, ← y.getInt?, ← z.getInt?,
          ← k.getInt?, ← l.getInt?, ← m.getInt?, ← r.getInt?, ← s.getInt?, ← t.getInt?⟩

partial def readSlice (node : Json) : Result SliceTree := do
  match ← node.getArr? with
  | #[.str "D",p,f] => return .dual (← readDual p f)
  | #[.str "C"] => return .center
  | #[.str "K"] => return .corner
  | #[.str "S",axis,left,right] =>
    let l ← readSlice left
    let r ← readSlice right
    match axis with
    | .str "h" => return .splitH l r
    | .str "d2" => return .splitD2 l r
    | .str "d3" => return .splitD3 l r
    | .arr #[.str "T",i,j] => return .splitT (← readIndex 3 i) (← readIndex 3 j) l r
    | _ => throw "unexpected triangle split"
  | _ => throw "bad slice node"

partial def readPiece (node : Json) : Result InteriorTree := do
  match ← node.getArr? with
  | #[.str "D",p,f] => return .dual (← readDual p f)
  | #[.str "C"] => return .center
  | #[.str "E"] => return .empty
  | #[.str "S",axis,left,right] =>
    let l ← readPiece left
    let r ← readPiece right
    match axis with
    | .str "h" => return .splitH l r
    | .str "d2" => return .splitD2 l r
    | .str "d3" => return .splitD3 l r
    | .arr #[.str "PT"] => return .splitPT l r
    | .arr #[.str "PE",i,j] => return .splitPE (← readIndex 3 i) (← readIndex 3 j) l r
    | .arr #[.str "TET",i,j] => return .splitTet (← readIndex 4 i) (← readIndex 4 j) l r
    | _ => throw "unexpected interior split"
  | _ => throw "bad interior node"

def readMaybe (j : Json) : Result (Option InteriorTree) :=
  match j with
  | .null => .ok none
  | _ => some <$> readPiece j

def readBlock (node : Json) : Result InteriorBlock := do
  match ← node.getArr? with
  | #[.str "C"] => return .center
  | #[.str "R",r1,r2,r3] =>
    let u ← readMaybe r1
    let v ← readMaybe r2
    match r3 with
    | .null => return .regimes u v none
    | .arr #[a,b,c,d,e] =>
      return .regimes u v (some (← readPiece a, ← readPiece b, ← readPiece c,
                                 ← readPiece d, ← readPiece e))
    | _ => throw "expected five regime-3 trees or null"
  | _ => throw "bad interior block"

def readAxis (obj : Json) (name : String) : Result (List Q) := do
  let entries ← (← obj.getObjVal? name).getArr?
  return (← entries.mapM readQ).toList

def readGrid {α : Type} (obj : Json) (reader : Json → Result α) : Result (Grid α) := do
  let h ← readAxis obj "h_cuts"
  let y ← readAxis obj "d2_cuts"
  let z ← readAxis obj "d3_cuts"
  let ny := y.length - 1
  let nz := z.length - 1
  let size := (h.length - 1) * ny * nz
  let blocks ← (← obj.getObjVal? "blocks").getArr?
  if blocks.size != size then throw "wrong number of cells"
  let mut cells : Array (Option α) := Array.replicate size none
  for entry in blocks do
    let #[ix,iy,iz,tr] ← entry.getArr? | throw "bad cell"
    let i ← ix.getNat?
    let j ← iy.getNat?
    let k ← iz.getNat?
    if i ≥ h.length - 1 || j ≥ ny || k ≥ nz then throw "grid index out of range"
    let n := (i * ny + j) * nz + k
    if cells[n]!.isSome then throw "duplicate grid cell"
    cells := cells.set! n (some (← reader tr))
  let entries ← cells.mapM fun
    | some x => .ok x
    | none => .error "missing grid cell"
  return ⟨h, y, z, entries⟩

def decode (obj : Json) : Result Bundle := do
  let p ← obj.getObjVal? "params"
  for (key,q) in [("alpha", qK1), ("k1", qK1), ("k2", qK2), ("cmax", qCmax)] do
    if (← readQ (← p.getObjVal? key)) != q then throw s!"unexpected parameter {key}"
  if (← (← p.getObjVal? "D_LAM").getInt?) != 10000 then throw "wrong D_LAM"
  if (← (← p.getObjVal? "D_F").getInt?) != 100000 then throw "wrong D_F"
  let s ← obj.getObjVal? "slices"
  if (← s.getObj?).size != 4 then throw "expected exactly four slices"
  let a ← readGrid (← s.getObjVal? "0") readSlice
  let b ← readGrid (← s.getObjVal? "1") readSlice
  let c ← readGrid (← s.getObjVal? "2") readSlice
  let d ← readGrid (← s.getObjVal? "3") readSlice
  let body ← obj.getObjVal? "interior"
  if (← (← body.getObjVal? "mode").getStr?) != "coupled_3regime" then throw "wrong regime"
  return ⟨(fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d), ← readGrid body readBlock⟩

end BAIReview

open BAIReview

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "provide the decompressed certificate file")
  let cert ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file) >>= decode)
  IO.println s!"Typed slice grid sizes: {([0,1,2,3] : List (Fin 4)).map fun i => (cert.slices i).entries.size}"
  IO.println s!"Typed interior grid size: {cert.interior.entries.size}"
  unless checkBundle cert do throw (IO.userError "typed certificate rejected")
  IO.println "PASS — native evaluation of BAIReview.checkBundle returned true"
