/-!
# Rota rank six, characteristic three: six-mark core

Core-only Lean (no Mathlib).  This file certifies the finite arithmetic
and the explicit identical-basis evaluation used in the README.  It does
not prove that some label works for arbitrary bases; that is the exact
wall stated in the README.

Values are in `Fin 3`, with addition and multiplication modulo three.
-/

namespace Char3SixMark

set_option maxRecDepth 100000

/-- The eleven six-mark coefficients, by cycle type in the order
`1^6, 2 1^4, 3 1^3, 2^2 1^2, 4 1^2, 3 2 1, 5 1, 2^3, 4 2, 3^2, 6`.
The list itself is recomputed by the independent board DP in
`check_char3.py`; Lean certifies the modular consequence. -/
def sixMarkCoefficients : List Int :=
  [1536, 1536, 0, -1024, 256, -1152, 576, 6144, 768, 5376, -384]

/-- Modulo three only the double-transposition coefficient (`2`) and the
four-cycle coefficient (`1`) survive.  In particular the three cycle
types omitted from the earlier eight-representative table,
`3 2 1`, `5 1` and `4 2`, have coefficients divisible by three. -/
theorem sixMarkCoefficients_mod_three :
    sixMarkCoefficients.map (· % 3) = [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Every six-mark coefficient is even: the same diagonal-mark sum
cannot work in characteristic two. -/
theorem sixMarkCoefficients_even :
    sixMarkCoefficients.map (· % 2) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Pair product `p i j = M i j * M j i` in `Fin 3`. -/
def pairProd (M : Fin 6 → Fin 6 → Fin 3) (i j : Fin 6) : Fin 3 :=
  M i j * M j i

/-- Sum over ordered pairs of disjoint unordered edges.  The list sum
runs over all `i j k l`; the guards select `i < j`, `k < l`, disjoint
edges, and an ordering of the two edges to avoid double counting. -/
def doubleSum (M : Fin 6 → Fin 6 → Fin 3) : Fin 3 :=
  ((List.finRange 6).flatMap fun i =>
    (List.finRange 6).flatMap fun j =>
      (List.finRange 6).flatMap fun k =>
        (List.finRange 6).map fun l =>
          if i < j ∧ k < l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ i < k then
            pairProd M i j * pairProd M k l
          else
            0).sum

/-- Sum over ordered distinct quadruples of the four-cycle product.
Each directed four-cycle occurs four times (its rotations), and
`4 = 1` in characteristic three, so this equals the directed
four-cycle sum in characteristic three. -/
def cycleSum (M : Fin 6 → Fin 6 → Fin 3) : Fin 3 :=
  ((List.finRange 6).flatMap fun i =>
    (List.finRange 6).flatMap fun j =>
      (List.finRange 6).flatMap fun k =>
        (List.finRange 6).map fun l =>
          if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
            M i j * M j k * M k l * M l i
          else
            0).sum

/-- The six-mark value `E = 2 * (double-transposition sum) +
(four-cycle sum)` for a pairing matrix `M`. -/
def E (M : Fin 6 → Fin 6 → Fin 3) : Fin 3 :=
  2 * doubleSum M + cycleSum M

/-- Pairing matrix when all six bases are identical and the chosen
labels are `a`: `M i j = 1` iff `a i = a j`. -/
def identicalM (a : Fin 6 → Fin 6) : Fin 6 → Fin 6 → Fin 3 :=
  fun i j => if a i = a j then 1 else 0

/-- Label pattern with multiplicities `2,2,1,1`. -/
def label2211 : Fin 6 → Fin 6 :=
  fun i => if i = 0 ∨ i = 1 then 0 else if i = 2 ∨ i = 3 then 1
    else if i = 4 then 2 else 3

/-- Identical bases are not a falsifier: for the label pattern
`0,0,1,1,2,3` (multiplicities `2,2,1,1`), `E = 2 ≠ 0`. -/
theorem identical_pattern_ne_zero :
    E (identicalM label2211) = 2 := by
  decide

/-- For the identity label pattern the value vanishes, so the choice
of label genuinely matters. -/
theorem identical_identity_pattern :
    E (identicalM fun i => i) = 0 := by
  decide

/-- For the constant label pattern the value also vanishes. -/
theorem identical_constant_pattern :
    E (identicalM fun _ => 0) = 0 := by
  decide

/-- Matrix multiplication over `Fin 3`, by explicit list sums. -/
def matMul (A B : Fin 6 → Fin 6 → Fin 3) : Fin 6 → Fin 6 → Fin 3 :=
  fun i j => ((List.finRange 6).map fun k => A i k * B k j).sum

/-- Trace over `Fin 3`. -/
def trace (A : Fin 6 → Fin 6 → Fin 3) : Fin 3 :=
  ((List.finRange 6).map fun i => A i i).sum

/-- `q(T) = tr(T^4) + (tr(T^2))^2`.  The README proves (written) that
for `T` the sum of the six chosen rank-one projections, `E = q(T)`
in characteristic three. -/
def q (T : Fin 6 → Fin 6 → Fin 3) : Fin 3 :=
  let T2 := matMul T T
  trace (matMul T2 T2) + trace T2 * trace T2

/-- Diagonal operator with eigenvalues `2,2,1,1,0,0`: this is the sum
of projections for identical bases with label pattern `0,0,1,1,2,3`,
and `q = 2`, matching `identical_pattern_ne_zero`. -/
def diag2211 : Fin 6 → Fin 6 → Fin 3 :=
  fun i j => if i = j then (if i = 0 ∨ i = 1 then 2 else if i = 2 ∨ i = 3 then 1 else 0) else 0

theorem q_diag2211 : q diag2211 = 2 := by
  decide

/-- The identity operator has `q = 0` in characteristic three
(`tr I = 6 = 0`), matching the marginal vanishing in the README. -/
theorem q_identity :
    q (fun i j => if i = j then (1 : Fin 3) else 0) = 0 := by
  decide

end Char3SixMark

#print axioms Char3SixMark.sixMarkCoefficients_mod_three
#print axioms Char3SixMark.sixMarkCoefficients_even
#print axioms Char3SixMark.identical_pattern_ne_zero
#print axioms Char3SixMark.identical_identity_pattern
#print axioms Char3SixMark.identical_constant_pattern
#print axioms Char3SixMark.q_diag2211
#print axioms Char3SixMark.q_identity
