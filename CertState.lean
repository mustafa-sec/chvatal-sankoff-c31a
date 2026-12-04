import Bellman
import TableBounds
namespace Cert
open Scalar
noncomputable def V (x y s : Nat) := Lanes.digit (table (canon x y)) s
def E (x y : Nat) := if y%2=0 then 16383-x else x
def nextY (x y s : Nat) := Gather.address (E x y) 0 s false 14
noncomputable def X (x y s : Nat) :=
  V (x/2) y (s/2)+V (8192+x/2) y (s/2) + 16384*(s.testBit 0).toNat
noncomputable def Y (x y s : Nat) :=
  V x (y/2) (nextY x y s)+V x (2+y/2) (nextY x y s)

theorem eFlip {x y : Nat} (hx : x<16384) (hy : y<4) : E (16383-x) (3-y)=E x y := by
  unfold E
  split <;> split <;> omega

theorem canonFlip {x y : Nat} (hx : x<16384) (hy : y<4) :
    canon (16383-x) (3-y)=canon x y := by unfold canon; split <;> split <;> omega

theorem reduced (rows : ∀ r, r<32768 → passed r) (x y s : Nat)
    (hx : x<8192) (hy : y<4) (hs : s<16384) :
    2*V x y s+6497 ≤ max (X x y s) (Y x y s) := by
  let r:=4*x+y
  have h := rows r (by dsimp [r]; omega)
  have rowx : r/4=x := by dsimp [r]; omega
  have rowy : r%4=y := by dsimp [r]; omega
  have bit : r%2=y%2 := by dsimp [r]; omega
  unfold passed at h
  dsimp only at h
  simp only [rowx,rowy,bit] at h
  have hc : canon x y=r := by simp [canon,hx,r]
  simpa only [V,X,Y,nextY,E,hc] using Bellman.scalar
    (wellTable r) (wellTable _) (wellTable _) (wellTable _) (wellTable _) _ h s hs

theorem allStates (rows : ∀ r, r<32768 → passed r) (x y s : Nat)
    (hx : x<16384) (hy : y<4) (hs : s<16384) :
    2*V x y s+6497 ≤ max (X x y s) (Y x y s) := by
  by_cases small : x<8192
  · exact reduced rows _ _ _ small hy hs
  have h := reduced rows (16383-x) (3-y) s (by omega) (by omega) hs
  have h₁ : canon ((16383-x)/2) (3-y)=canon (8192+x/2) y := by
    rw [show (16383-x)/2=16383-(8192+x/2) by omega,canonFlip (by omega) hy]
  have h₂ : canon (8192+(16383-x)/2) (3-y)=canon (x/2) y := by
    rw [show 8192+(16383-x)/2=16383-x/2 by omega,canonFlip (by omega) hy]
  have h₃ : canon (16383-x) ((3-y)/2)=canon x (2+y/2) := by
    rw [show (3-y)/2=3-(2+y/2) by omega,canonFlip hx (by omega)]
  have h₄ : canon (16383-x) (2+(3-y)/2)=canon x (y/2) := by
    rw [show 2+(3-y)/2=3-y/2 by omega,canonFlip hx (by omega)]
  simp only [X,Y,nextY,V,canonFlip hx hy,h₁,h₂,h₃,h₄,eFlip hx hy] at h ⊢
  simpa only [Nat.add_comm (Lanes.digit (table (canon (8192+x/2) y)) _),
    Nat.add_comm (Lanes.digit (table (canon x (2+y/2))) _)] using h
end Cert
#print axioms Cert.allStates
