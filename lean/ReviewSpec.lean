import GaussianBAI.K4.ReplaySpec

/-!
A finite checker for the complete four-arm compact region.
Every cell is selected by its position in a Cartesian product. All four
slices have their own grids. The reader can supply arbitrary data, but
the checker derives every box and every initial shape itself.
-/
set_option autoImplicit false

namespace BAIReview
open GaussianBAI.K4

structure Grid (α : Type) where
  hs : List Q
  ys : List Q
  zs : List Q
  entries : Array α

structure Bundle where
  slices : Fin 4 → Grid SliceTree
  interior : Grid InteriorBlock

def axisOK (cuts : List Q) (top : Q) : Bool :=
  (cuts.all fun q => decide (0 < q.d ∧ 0 ≤ q.n)) &&
    checkGridCoverBool cuts qZero top

def eachInterval (cuts : List Q) (test : Nat → Q → Q → Bool) : Bool :=
  (List.range (cuts.length - 1)).all fun i =>
    test i (cuts[i]?.getD qZero) (cuts[i+1]?.getD qZero)

def Grid.check {α : Type} (g : Grid α) (test : α → Box3Q → Bool) : Bool :=
  axisOK g.hs qSixFifths && axisOK g.ys qOne && axisOK g.zs qFiveHalves &&
  decide (g.entries.size = (g.hs.length - 1) * (g.ys.length - 1) * (g.zs.length - 1)) &&
  eachInterval g.hs fun i h0 h1 =>
    eachInterval g.ys fun j y0 y1 =>
      eachInterval g.zs fun k z0 z1 =>
        let idx := (i * (g.ys.length - 1) + j) * (g.zs.length - 1) + k
        match g.entries[idx]? with
        | none => false
        | some entry => test entry ⟨h0, h1, y0, y1, z0, z1⟩

def sliceTest (i : Fin 4) (t : SliceTree) (b : Box3Q) : Bool :=
  checkSliceTree i 10000 100000 t rootTri3Q b

def checkBundle (c : Bundle) : Bool :=
  ([0,1,2,3] : List (Fin 4)).all (fun i => (c.slices i).check (sliceTest i)) &&
    c.interior.check (checkInteriorBlock 10000 100000)

end BAIReview
