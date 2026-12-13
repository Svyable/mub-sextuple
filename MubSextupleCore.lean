-- MUB sextuple char-5 degeneracy core, core-only Lean.
theorem char5_degeneracy : (9 : Int) - 4 = 5 := by decide
theorem onn_c6 : 199065600 = 2^15 * 3^5 * 5^2 := by decide
theorem mub_residual_arith (a b : Nat) (h : a + b = 6) : a <= 6 := by omega
#print axioms onn_c6
