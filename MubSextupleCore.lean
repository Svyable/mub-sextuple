-- MUB sextuple char-5 core, core-only Lean (no Mathlib).
-- Scope: the finite-field arithmetic of the three-mark discriminant,
-- the rank-one minor identity, expansion coefficients mod 5, and the
-- abstract bridge "nonzero placement sum => nonzero placement term".
-- The marked-contraction trace formula and the rank-one argument over a
-- general characteristic-5 field are written in README.md, not formalized
-- here; no bridge is faked.
theorem char5_degeneracy : (9 : Int) - 4 = 5 := by decide
theorem onn_c6 : 199065600 = 2^15 * 3^5 * 5^2 := by decide
theorem mub_residual_arith (a b : Nat) (h : a + b = 6) : a <= 6 := by omega

/-- Expansion coefficients: three-mark 165888 = 3 (mod 5);
    two-mark 5308416 = 1, 1327104 = 4 = -1 (mod 5). -/
theorem expansion_coeffs_mod5 :
    165888 % 5 = 3 ∧ 5308416 % 5 = 1 ∧ 1327104 % 5 = 4 := by decide

/-- Discriminant 9 - 4 = 5 = 0: for s * t = 1 in Fin 5 (t = s⁻¹),
    s + t + 3 = 0 iff s = 1.  Over a general char-5 field this is
    s * (s + s⁻¹ + 3) = s^2 + 3s + 1 = (s - 1)^2 (written, README). -/
theorem discr_fin5 : ∀ s t : Fin 5, s * t = 1 → (s + t + 3 = 0 ↔ s = 1) := by
  decide

/-- Hence the three-mark value 3 * (s + s⁻¹ + 3) is nonzero whenever
    the triple trace s ≠ 1 (Fin 5 arithmetic core). -/
theorem three_mark_nonzero :
    ∀ s t : Fin 5, s * t = 1 → s ≠ 1 → 3 * (s + t + 3) ≠ 0 := by decide

/-- Rank-one minor identity: a factorized matrix h_{b,c} = r_b * s_c
    has every 2x2 minor equal, h00 * h11 = h01 * h10 (Fin 5 core;
    the same identity over any commutative ring is written in README).
    An invertible transition matrix has a nonzero minor, so it cannot
    be factorized: all triple traces = 1 is impossible. -/
theorem rank_one_minor_fin5 : ∀ r0 r1 s0 s1 : Fin 5,
    (r0 * s0) * (r1 * s1) = (r0 * s1) * (r1 * s0) := by decide

/-- Boundary/falsifier control: the identity matrix minor is 1 ≠ 0. -/
theorem identity_minor_nonzero : (1 : Fin 5) * 1 - 0 * 0 ≠ 0 := by decide

/-- Abstract bridge: a nonzero signed placement sum has a nonzero term;
    a nonzero term has every column determinant nonzero (written). -/
theorem nonzero_term : ∀ l : List Int, l.sum ≠ 0 → ∃ x ∈ l, x ≠ 0 := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a l ih =>
    intro h
    by_cases ha : a = 0
    · have hl : l.sum ≠ 0 := by simp [ha] at h; exact h
      obtain ⟨x, hx, hx0⟩ := ih hl
      exact ⟨x, List.mem_cons_of_mem a hx, hx0⟩
    · exact ⟨a, List.mem_cons_self, ha⟩

#print axioms onn_c6
#print axioms expansion_coeffs_mod5
#print axioms discr_fin5
#print axioms three_mark_nonzero
#print axioms rank_one_minor_fin5
#print axioms nonzero_term
