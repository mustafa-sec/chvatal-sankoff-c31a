import Compare
namespace Bellman
open Lanes Layout Scalar Compare
set_option maxRecDepth 100000
set_option maxHeartbeats 0
attribute [local irreducible] Lanes.pack
noncomputable def xrow (u v : Nat) :=
  let a := Spread.stages (u+v) 0 13
  (a ||| (a <<< 20))+16384*oddOnes

theorem equalCheck (e cur x₀ x₁ y₀ y₁ : Nat) :
    Fast.check e cur x₀ x₁ y₀ y₁ =
    (let g := ones14 <<< 19
     let target := 2*cur+6497*ones14
     (((g+xrow x₀ x₁-target) ||| (g+(Gather.layers e (y₀+y₁) 0 14).1-target)) &&& g) == g) := by
  let a14 := y₀+y₁
  let b14 := a14
  let a13 := if e.testBit 13 then (a14 &&& (full14 ^^^ low13)) ||| ((b14 >>> 163840) &&& low13) else a14
  let b13 := (b14 &&& low13) ||| ((a14 &&& low13) <<< 163840)
  let a12 := if e.testBit 12 then (a13 &&& (full14 ^^^ low12)) ||| ((b13 >>> 81920) &&& low12) else a13
  let b12 := (b13 &&& low12) ||| ((a13 &&& low12) <<< 81920)
  let a11 := if e.testBit 11 then (a12 &&& (full14 ^^^ low11)) ||| ((b12 >>> 40960) &&& low11) else a12
  let b11 := (b12 &&& low11) ||| ((a12 &&& low11) <<< 40960)
  let a10 := if e.testBit 10 then (a11 &&& (full14 ^^^ low10)) ||| ((b11 >>> 20480) &&& low10) else a11
  let b10 := (b11 &&& low10) ||| ((a11 &&& low10) <<< 20480)
  let a9 := if e.testBit 9 then (a10 &&& (full14 ^^^ low9)) ||| ((b10 >>> 10240) &&& low9) else a10
  let b9 := (b10 &&& low9) ||| ((a10 &&& low9) <<< 10240)
  let a8 := if e.testBit 8 then (a9 &&& (full14 ^^^ low8)) ||| ((b9 >>> 5120) &&& low8) else a9
  let b8 := (b9 &&& low8) ||| ((a9 &&& low8) <<< 5120)
  let a7 := if e.testBit 7 then (a8 &&& (full14 ^^^ low7)) ||| ((b8 >>> 2560) &&& low7) else a8
  let b7 := (b8 &&& low7) ||| ((a8 &&& low7) <<< 2560)
  let a6 := if e.testBit 6 then (a7 &&& (full14 ^^^ low6)) ||| ((b7 >>> 1280) &&& low6) else a7
  let b6 := (b7 &&& low6) ||| ((a7 &&& low6) <<< 1280)
  let a5 := if e.testBit 5 then (a6 &&& (full14 ^^^ low5)) ||| ((b6 >>> 640) &&& low5) else a6
  let b5 := (b6 &&& low5) ||| ((a6 &&& low5) <<< 640)
  let a4 := if e.testBit 4 then (a5 &&& (full14 ^^^ low4)) ||| ((b5 >>> 320) &&& low4) else a5
  let b4 := (b5 &&& low4) ||| ((a5 &&& low4) <<< 320)
  let a3 := if e.testBit 3 then (a4 &&& (full14 ^^^ low3)) ||| ((b4 >>> 160) &&& low3) else a4
  let b3 := (b4 &&& low3) ||| ((a4 &&& low3) <<< 160)
  let a2 := if e.testBit 2 then (a3 &&& (full14 ^^^ low2)) ||| ((b3 >>> 80) &&& low2) else a3
  let b2 := (b3 &&& low2) ||| ((a3 &&& low2) <<< 80)
  let a1 := if e.testBit 1 then (a2 &&& (full14 ^^^ low1)) ||| ((b2 >>> 40) &&& low1) else a2
  let b1 := (b2 &&& low1) ||| ((a2 &&& low1) <<< 40)
  let a0 := if e.testBit 0 then (a1 &&& (full14 ^^^ low0)) ||| ((b1 >>> 20) &&& low0) else a1
  let d13 := (x₀+x₁) &&& low13
  let d12 := (d13 ||| (d13 <<< 81920)) &&& low12
  let d11 := (d12 ||| (d12 <<< 40960)) &&& low11
  let d10 := (d11 ||| (d11 <<< 20480)) &&& low10
  let d9 := (d10 ||| (d10 <<< 10240)) &&& low9
  let d8 := (d9 ||| (d9 <<< 5120)) &&& low8
  let d7 := (d8 ||| (d8 <<< 2560)) &&& low7
  let d6 := (d7 ||| (d7 <<< 1280)) &&& low6
  let d5 := (d6 ||| (d6 <<< 640)) &&& low5
  let d4 := (d5 ||| (d5 <<< 320)) &&& low4
  let d3 := (d4 ||| (d4 <<< 160)) &&& low3
  let d2 := (d3 ||| (d3 <<< 80)) &&& low2
  let d1 := (d2 ||| (d2 <<< 40)) &&& low1
  let d0 := (d1 ||| (d1 <<< 20)) &&& low0
  let xx := (d0 ||| (d0 <<< 20)) + 16384*(ones14 &&& (full14 ^^^ low0))
  let target := 2*cur + 6497*ones14
  let g := ones14 <<< 19
  have p14 : (a14,b14) = Gather.layers e (y₀+y₁) 14 0 := rfl
  have p13 : (a13,b13) = Gather.layers e (y₀+y₁) 13 1 := by
    rw [Gather.layers,← p14]
    rfl
  have p12 : (a12,b12) = Gather.layers e (y₀+y₁) 12 2 := by
    rw [Gather.layers,← p13]
    rfl
  have p11 : (a11,b11) = Gather.layers e (y₀+y₁) 11 3 := by
    rw [Gather.layers,← p12]
    rfl
  have p10 : (a10,b10) = Gather.layers e (y₀+y₁) 10 4 := by
    rw [Gather.layers,← p11]
    rfl
  have p9 : (a9,b9) = Gather.layers e (y₀+y₁) 9 5 := by
    rw [Gather.layers,← p10]
    rfl
  have p8 : (a8,b8) = Gather.layers e (y₀+y₁) 8 6 := by
    rw [Gather.layers,← p9]
    rfl
  have p7 : (a7,b7) = Gather.layers e (y₀+y₁) 7 7 := by
    rw [Gather.layers,← p8]
    rfl
  have p6 : (a6,b6) = Gather.layers e (y₀+y₁) 6 8 := by
    rw [Gather.layers,← p7]
    rfl
  have p5 : (a5,b5) = Gather.layers e (y₀+y₁) 5 9 := by
    rw [Gather.layers,← p6]
    rfl
  have p4 : (a4,b4) = Gather.layers e (y₀+y₁) 4 10 := by
    rw [Gather.layers,← p5]
    rfl
  have p3 : (a3,b3) = Gather.layers e (y₀+y₁) 3 11 := by
    rw [Gather.layers,← p4]
    rfl
  have p2 : (a2,b2) = Gather.layers e (y₀+y₁) 2 12 := by
    rw [Gather.layers,← p3]
    rfl
  have p1 : (a1,b1) = Gather.layers e (y₀+y₁) 1 13 := by
    rw [Gather.layers,← p2]
    rfl
  have yDone : a0 = (Gather.layers e (y₀+y₁) 0 14).1 := by
    rw [Gather.layers,← p1]
    rfl
  have s13 : d13 = Spread.stages (x₀+x₁) 13 0 := rfl
  have s12 : d12 = Spread.stages (x₀+x₁) 12 1 := by
    rw [Spread.stages,← s13]
    rfl
  have s11 : d11 = Spread.stages (x₀+x₁) 11 2 := by
    rw [Spread.stages,← s12]
    rfl
  have s10 : d10 = Spread.stages (x₀+x₁) 10 3 := by
    rw [Spread.stages,← s11]
    rfl
  have s9 : d9 = Spread.stages (x₀+x₁) 9 4 := by
    rw [Spread.stages,← s10]
    rfl
  have s8 : d8 = Spread.stages (x₀+x₁) 8 5 := by
    rw [Spread.stages,← s9]
    rfl
  have s7 : d7 = Spread.stages (x₀+x₁) 7 6 := by
    rw [Spread.stages,← s8]
    rfl
  have s6 : d6 = Spread.stages (x₀+x₁) 6 7 := by
    rw [Spread.stages,← s7]
    rfl
  have s5 : d5 = Spread.stages (x₀+x₁) 5 8 := by
    rw [Spread.stages,← s6]
    rfl
  have s4 : d4 = Spread.stages (x₀+x₁) 4 9 := by
    rw [Spread.stages,← s5]
    rfl
  have s3 : d3 = Spread.stages (x₀+x₁) 3 10 := by
    rw [Spread.stages,← s4]
    rfl
  have s2 : d2 = Spread.stages (x₀+x₁) 2 11 := by
    rw [Spread.stages,← s3]
    rfl
  have s1 : d1 = Spread.stages (x₀+x₁) 1 12 := by
    rw [Spread.stages,← s2]
    rfl
  have s0 : d0 = Spread.stages (x₀+x₁) 0 13 := by
    rw [Spread.stages,← s1]
    rfl
  have xDone : xx=xrow x₀ x₁ := by unfold xrow; rw [← s0]; rfl
  change (((g+xx-target) ||| (g+a0-target)) &&& g == g) = _
  rw [xDone,yDone]

theorem sumV {a b : Nat} (ha : Well a) (hb : Well b) (i : Nat) (hi : i<n) :
    digit (a+b) i=digit a i+digit b i := by
  apply sumAny _ _ _ i hi
  intro j hj
  have := laneBound ha hj
  have := laneBound hb hj
  change digit a j+digit b j<1048576
  omega

theorem xVal {a b : Nat} (ha : Well a) (hb : Well b) (i : Nat) (hi : i<n) :
    digit (xrow a b) i = digit a (i/2)+digit b (i/2)+16384*(i.testBit 0).toNat := by
  have hsmall (j : Nat) (hj : j<n) : j/2<n := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hj
  have spread (j : Nat) (hj : j<n) := (spreadAll (a+b) j hj).trans (sumV ha hb _ (hsmall j hj))
  rw [xrow,sumAny _ _ _ i hi,spread i hi,bonus _ hi]
  intro j hj
  rw [spread _ hj,bonus _ hj]
  have va := laneBound ha (hsmall j hj)
  have vb := laneBound hb (hsmall j hj)
  cases j.testBit 0 <;> change _ < 1048576 <;> simp [Bool.toNat] <;> omega

theorem yVal {a b : Nat} (ha : Well a) (hb : Well b) (e i : Nat) (hi : i<n) :
    digit (Gather.layers e (a+b) 0 14).1 i =
      digit a (Gather.address e 0 i false 14) + digit b (Gather.address e 0 i false 14) := by
  rw [yy _ _ _ hi,sumV ha hb _ (addressBound _ _ _ _ _ hi)]

theorem scalar {cur x₀ x₁ y₀ y₁ : Nat} (hc : Well cur) (hx₀ : Well x₀) (hx₁ : Well x₁)
    (hy₀ : Well y₀) (hy₁ : Well y₁) (e : Nat) (pass : Fast.check e cur x₀ x₁ y₀ y₁=true)
    (i : Nat) (hi : i<n) :
    2*digit cur i+6497 ≤ max
      (digit x₀ (i/2)+digit x₁ (i/2)+16384*(i.testBit 0).toNat)
      (digit y₀ (Gather.address e 0 i false 14)+digit y₁ (Gather.address e 0 i false 14)) := by
  let f := fun i=>2*digit cur i+6497
  have tgt : 2*cur+6497*ones14 = pack n f := by
    calc 2*cur+6497*ones14 =
          2*pack n (digit cur)+6497*pack n (fun _=>1) := by rw [exactPack _ _ (support hc),ones]
         _ = _ := by rw [mul,mul,add]
  have gg : ones14 <<< 19 = pack n (fun _=>guard) := by
    rw [Nat.shiftLeft_eq,← ones,Nat.mul_comm,mul]
  rw [equalCheck] at pass
  have pp := beq_iff_eq.mp pass
  change (((_+_-_) ||| (_+_-_)) &&& (ones14 <<< 19)) = _ at pp
  simp only [tgt,gg] at pp
  have bx (j : Nat) (hj : j<n) : digit (xrow x₀ x₁) j<Lanes.guard := by
    have hk := Nat.lt_of_le_of_lt (Nat.div_le_self j 2) hj
    have va := laneBound hx₀ hk
    have vb := laneBound hx₁ hk
    rw [xVal hx₀ hx₁ _ hj]
    cases j.testBit 0 <;> change _<524288 <;> simp [Bool.toNat] <;> omega
  have byy (j : Nat) (hj : j<n) : digit (Gather.layers e (y₀+y₁) 0 14).1 j<Lanes.guard := by
    have hk := addressBound e 0 j 14 false hj
    have va := laneBound hy₀ hk
    have vb := laneBound hy₁ hk
    rw [yVal hy₀ hy₁ _ _ hj]
    change _<524288
    omega
  have bt (j : Nat) (hj : j<n) : f j<Lanes.guard := by
    have vc := laneBound hc hj
    change 2*digit cur j+6497<524288
    omega
  have out := guardAny _ _ f bx byy bt pp i hi
  simpa only [f,xVal hx₀ hx₁ _ hi,yVal hy₀ hy₁ _ _ hi] using out
end Bellman
#print axioms Bellman.scalar
