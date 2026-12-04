import Masks
import Packed
namespace Fast
noncomputable def check (eq current x₀ x₁ y₀ y₁ : Nat) : Bool :=
  let a14 := y₀+y₁
  let b14 := a14
  let a13 := if eq.testBit 13 then (a14 &&& (full14 ^^^ low13)) ||| ((b14 >>> 163840) &&& low13) else a14
  let b13 := (b14 &&& low13) ||| ((a14 &&& low13) <<< 163840)
  let a12 := if eq.testBit 12 then (a13 &&& (full14 ^^^ low12)) ||| ((b13 >>> 81920) &&& low12) else a13
  let b12 := (b13 &&& low12) ||| ((a13 &&& low12) <<< 81920)
  let a11 := if eq.testBit 11 then (a12 &&& (full14 ^^^ low11)) ||| ((b12 >>> 40960) &&& low11) else a12
  let b11 := (b12 &&& low11) ||| ((a12 &&& low11) <<< 40960)
  let a10 := if eq.testBit 10 then (a11 &&& (full14 ^^^ low10)) ||| ((b11 >>> 20480) &&& low10) else a11
  let b10 := (b11 &&& low10) ||| ((a11 &&& low10) <<< 20480)
  let a9 := if eq.testBit 9 then (a10 &&& (full14 ^^^ low9)) ||| ((b10 >>> 10240) &&& low9) else a10
  let b9 := (b10 &&& low9) ||| ((a10 &&& low9) <<< 10240)
  let a8 := if eq.testBit 8 then (a9 &&& (full14 ^^^ low8)) ||| ((b9 >>> 5120) &&& low8) else a9
  let b8 := (b9 &&& low8) ||| ((a9 &&& low8) <<< 5120)
  let a7 := if eq.testBit 7 then (a8 &&& (full14 ^^^ low7)) ||| ((b8 >>> 2560) &&& low7) else a8
  let b7 := (b8 &&& low7) ||| ((a8 &&& low7) <<< 2560)
  let a6 := if eq.testBit 6 then (a7 &&& (full14 ^^^ low6)) ||| ((b7 >>> 1280) &&& low6) else a7
  let b6 := (b7 &&& low6) ||| ((a7 &&& low6) <<< 1280)
  let a5 := if eq.testBit 5 then (a6 &&& (full14 ^^^ low5)) ||| ((b6 >>> 640) &&& low5) else a6
  let b5 := (b6 &&& low5) ||| ((a6 &&& low5) <<< 640)
  let a4 := if eq.testBit 4 then (a5 &&& (full14 ^^^ low4)) ||| ((b5 >>> 320) &&& low4) else a5
  let b4 := (b5 &&& low4) ||| ((a5 &&& low4) <<< 320)
  let a3 := if eq.testBit 3 then (a4 &&& (full14 ^^^ low3)) ||| ((b4 >>> 160) &&& low3) else a4
  let b3 := (b4 &&& low3) ||| ((a4 &&& low3) <<< 160)
  let a2 := if eq.testBit 2 then (a3 &&& (full14 ^^^ low2)) ||| ((b3 >>> 80) &&& low2) else a3
  let b2 := (b3 &&& low2) ||| ((a3 &&& low2) <<< 80)
  let a1 := if eq.testBit 1 then (a2 &&& (full14 ^^^ low1)) ||| ((b2 >>> 40) &&& low1) else a2
  let b1 := (b2 &&& low1) ||| ((a2 &&& low1) <<< 40)
  let a0 := if eq.testBit 0 then (a1 &&& (full14 ^^^ low0)) ||| ((b1 >>> 20) &&& low0) else a1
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
  let target := 2*current + 6497*ones14
  let g := ones14 <<< 19
  (((g+xx-target) ||| (g+a0-target)) &&& g) == g
end Fast
theorem mask0Exact : low0 = Packed.evenMask 14 0 := rfl
theorem mask1Exact : low1 = Packed.evenMask 14 1 := rfl
theorem mask2Exact : low2 = Packed.evenMask 14 2 := rfl
theorem mask3Exact : low3 = Packed.evenMask 14 3 := rfl
theorem mask4Exact : low4 = Packed.evenMask 14 4 := rfl
theorem mask5Exact : low5 = Packed.evenMask 14 5 := rfl
theorem mask6Exact : low6 = Packed.evenMask 14 6 := rfl
theorem mask7Exact : low7 = Packed.evenMask 14 7 := rfl
theorem mask8Exact : low8 = Packed.evenMask 14 8 := rfl
theorem mask9Exact : low9 = Packed.evenMask 14 9 := rfl
theorem mask10Exact : low10 = Packed.evenMask 14 10 := rfl
theorem mask11Exact : low11 = Packed.evenMask 14 11 := rfl
theorem mask12Exact : low12 = Packed.evenMask 14 12 := rfl
theorem mask13Exact : low13 = Packed.evenMask 14 13 := rfl
theorem fullExact : full14 = Packed.full 14 := rfl
theorem onesExact : ones14 = Packed.ones 14 := rfl
