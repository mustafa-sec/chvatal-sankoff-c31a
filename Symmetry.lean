import Init

namespace Symmetry

-- Coordinates are in active/passive order. Swapping physical tapes therefore
-- toggles the orientation bit, leaving both buffered words in role order.
structure Raw where
  orientation : Bool
  x : Fin 16384
  y : Fin 4
  g : Fin 16384
  deriving DecidableEq
structure Reduced where
  x : Fin 8192
  y : Fin 4
  g : Fin 16384
  deriving DecidableEq

def flipY (y : Fin 4) : Fin 4 := ⟨3-y.val, by omega⟩

def expand (o f : Bool) (r : Reduced) : Raw :=
  match f with
  | false => ⟨o, ⟨r.x.val, by omega⟩, r.y, r.g⟩
  | true => ⟨o, ⟨16383-r.x.val, by omega⟩, flipY r.y, r.g⟩

def reduce (r : Raw) : Bool × Bool × Reduced :=
  if h : r.x.val < 8192 then
    (r.orientation, false, ⟨⟨r.x.val,h⟩, r.y, r.g⟩)
  else (r.orientation, true, ⟨⟨16383-r.x.val,by omega⟩, flipY r.y, r.g⟩)

private theorem invY (y : Fin 4) : flipY (flipY y) = y := by
  apply Fin.ext
  change 3-(3-y.val) = y.val
  omega

theorem reduceExpand (o f : Bool) (r : Reduced) : reduce (expand o f r) = (o,f,r) := by
  obtain ⟨⟨x,hx⟩,y,g⟩ := r
  cases f with
  | false => simp [reduce,expand,hx]
  | true =>
    have h : ¬ 16383-x<8192 := by omega
    have eqx : 16383-(16383-x)=x := by omega
    simp [reduce,expand,h,eqx,invY]

theorem expandReduce (r : Raw) :
    expand (reduce r).1 (reduce r).2.1 (reduce r).2.2 = r := by
  obtain ⟨o,⟨x,hx⟩,y,g⟩ := r
  by_cases h : x<8192
  · simp [reduce,expand,h]
  · have eqx : 16383-(16383-x)=x := by omega
    simp [reduce,expand,h,eqx,invY]

end Symmetry
