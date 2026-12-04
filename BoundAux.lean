import Fast
noncomputable def rowCap := ones14*131071
def Well (v : Nat) := v ||| rowCap = rowCap
theorem Well.ite {a b : Nat} (v : Bool) (ha : Well a) (hb : Well b) :
    Well (if v then a else b) := by cases v <;> assumption
