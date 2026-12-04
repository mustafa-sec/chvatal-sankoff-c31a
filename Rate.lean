import Init
namespace Rate
theorem combine (D C T L W S A F : Int) (hd : 0<D) (hc : 0≤C)
    (scores : D*((T*T)*W)≤16384*S) (balance : A≤D*(T*L))
    (clip : C*(2*S-A)≤D*(2*F)) :
    C*(T*T*W-8192*T*L)≤16384*F := by
  have u := Int.mul_le_mul_of_nonneg_left scores hc
  have v := Int.mul_le_mul_of_nonneg_left balance hc
  have h : D*(C*(T*T*W-8192*T*L))≤D*(16384*F) := by grind only
  exact Int.le_of_mul_le_mul_left h hd

theorem scaled (t L H F C : Int) (ht : 0<t) (hl : 0<L) (hc : 0≤C)
    (h : C*(2*t*(2*t)*(H*6497-2097152)-8192*(2*t)*L)≤16384*F) :
    (6497*H*t)*(2*t*t*L*C) ≤ (8192*L*t)*F+(2097152*t+8192*L)*(2*t*t*L*C) := by
  have factor : 0≤L*t := Int.mul_nonneg (by omega) (by omega)
  have w := Int.mul_le_mul_of_nonneg_left h factor
  have extra : 0≤C*(t*t)*(L*L) := Int.mul_nonneg (Int.mul_nonneg hc (Int.mul_nonneg (by omega) (by omega)))
      (Int.mul_nonneg (by omega) (by omega))
  grind only

end Rate
