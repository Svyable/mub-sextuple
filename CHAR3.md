# Rota rank six, characteristic three: six-mark lane

**Verdict: EXACT WALL (not solved, no falsifier found).**
The six-mark value `E(a)` below is a sufficient test for Rota's basis
conjecture in dimension six over characteristic three: one label choice
with `E(a) != 0` would finish the vector case in characteristic three
(by the marked-placement contraction from the prior lane).  This note
pins the exact statement, completes the coefficient table, proves new
identities for `E(a)` (written), certifies the finite core in Lean, and
states the remaining wall in three equivalent forms.  It does **not**
prove that some label always works, and it does **not** exhibit bases
with `E(a) = 0` for every label.  No Palomar/upstream submission; no
priority claim.

## Exact statement pinned

Let `V` be six-dimensional over a field `K` of characteristic three,
with six ordered bases.  For basis `i` and label `a_i`, let `v_i` be the
chosen basis vector and `phi_i` its dual coordinate functional, and let
`P_i = v_i phi_i` be the rank-one projection.  Put

    M_ij(a) = phi_j(v_i),        T_a = P_0 + ... + P_5.

The six-mark placed sum, reduced modulo three, is

    E(a) = 2 * (sum over double transpositions sigma of prod_i M_{i,sigma(i)})
         +     (sum over directed 4-cycles sigma of prod_i M_{i,sigma(i)}).

**Target:** prove `E(a) != 0` for some `a in [6]^6`, for every choice
of six bases in characteristic three — or falsify it by explicit bases
with `E(a) = 0` for all `46656` labels.  Vanishing of `E` alone would
not disprove Rota; it would kill this sufficient test.

## Coefficient table completed (computational + Lean arithmetic)

Diagonal-mark coefficients by cycle type of the label permutation,
recomputed by a fresh board DP (rows are permutations fixing the marked
diagonal label; column symbols must be distinct; signs are the product
of row and column permutation signs):

| cycle type | coefficient | mod 3 |
|---|---:|---:|
| 1^6 | 1536 | 0 |
| 2 1^4 | 1536 | 0 |
| 3 1^3 | 0 | 0 |
| 2^2 1^2 | -1024 | 2 |
| 4 1^2 | 256 | 1 |
| 3 2 1 | -1152 | 0 |
| 5 1 | 576 | 0 |
| 2^3 | 6144 | 0 |
| 4 2 | 768 | 0 |
| 3^2 | 5376 | 0 |
| 6 | -384 | 0 |

The three types `3 2 1`, `5 1`, `4 2` were missing from the earlier
eight-representative table; their coefficients are divisible by three,
so the formula for `E(a)` above is complete.  Every coefficient is
even, so the same sum cannot work in characteristic two.
`Char3SixMark.lean` certifies the congruences by `decide`
(core-only Lean, `-DwarningAsError`, axioms subset of `{propext}`).

## New identities for E(a) (written)

**Principal minors.**  Expanding `det M_S` for a four-subset `S` gives
`1 - (pair sum) + (double-transposition sum) + (3-cycle sum)
- (4-cycle sum)` inside `S`.  Summing over the fifteen four-subsets in
characteristic three: constants give `15 = 0`; each pair product occurs
in six subsets; each directed 3-cycle in three subsets; each double
transposition and each directed 4-cycle in exactly one subset.  Hence

    sum_{|S|=4} det M_S(a) = D(a) - C(a),     E(a) = -sum_{|S|=4} det M_S(a),

where `D, C` are the double-transposition and four-cycle sums.

**Trace form.**  Write `T_a = V Phi` with `V` the matrix of chosen
vectors and `Phi` the matrix of chosen functionals, so `Phi V = M^T`.
By the matrix determinant lemma,
`det(I + t T_a) = det(I + t M^T) = det(I + t M)`, so the coefficient
`e_4(T_a)` equals the sum of principal 4-minors of `M`, i.e.
`E(a) = -e_4(T_a)`.  Newton identities with `p_k = tr(T_a^k)` and
`p_1 = tr T_a = 6 = 0` give, in characteristic three,
`e_2 = p_2` and `e_4 = -p_2^2 - p_4`.  Therefore

    E(a) = tr(T_a^4) + (tr(T_a^2))^2 =: q(T_a).

**Multilinear form and marginals.**  For operators `T_0,...,T_5` put

    G(T) = 2 sum_{double transp} tr(T_i T_j) tr(T_k T_l) tr(T_m) tr(T_n)
         +   sum_{4-cycles}     tr(T_i T_j T_k T_l) tr(T_m) tr(T_n).

Each `T_i` occurs once in every term, so `G` is multilinear, and
`G(P_0,...,P_5) = E(a)`.  Moreover `G` vanishes if any argument is
`I`: terms where that index is fixed contain `tr I = 6 = 0`; terms
where it is moved group in threes with a common factor (the choice of
which of the three remaining indices is paired with it), and the
four-cycle terms group as `3[tr(T_iT_jT_k) + tr(T_iT_kT_j)] = 0`.
Since the six projections of one basis sum to `I`, every one-label
marginal vanishes: `sum_{a_r} E(a) = 0` for fixed other labels.
More generally `sum_a E(a) prod_i f_i(a_i) = G(T_0,...,T_5)` where
`T_i` is diagonal in basis `i` with eigenvalues `f_i`.

**Reduction to four trace-zero operators.**  If `T_4, T_5` have trace
one and `T_0,...,T_3` have trace zero and are diagonal in bases
`0,...,3`, only the fixed pair `{4,5}` survives in `G`, giving

    G = F(T_0,T_1,T_2,T_3)
      := 2[tr(T_0T_1)tr(T_2T_3) + tr(T_0T_2)tr(T_1T_3)
           + tr(T_0T_3)tr(T_1T_2)]
         + sum_{directed 4-cycles} tr(T_iT_jT_kT_l).

**Last-projection form.**  Fix `S = P_0+...+P_4` and vary the sixth
projection `P = P_5^a`.  Expanding `q(S+P)` using `P^2 = P` and
`P S P = alpha P` with `alpha = tr(SP)` gives

    E = q(S+P) = const(S) + H(S)_{aa},
    H(S) = S^3 + S^2 + (tr(S^2)+2) S,

where `H(S)_{aa}` is the `a`-th diagonal entry of `H(S)` in basis five.
In particular, if `H(S)` has nonconstant diagonal in the sixth basis
for some choice of the first five projections, some label gives
`E(a) != 0`.

## Exact wall

Any one of the following would finish characteristic three; none is
proved here, and no falsifier was found:

1. Some label `a` has `q(T_a) != 0` for every six bases in char. three.
2. Some choice of five projections makes `H(S)` have nonconstant
   diagonal in the sixth basis.
3. Some trace-zero diagonal operators `T_i` in four of the bases have
   `F(T_0,T_1,T_2,T_3) != 0`.

Equivalently, a falsifier is six bases with `q(T_a) = 0` for all
`46656` labels.  Identical bases and flag-adapted bases are **not**
falsifiers: there `p_ij = delta_{a_i,a_j}` and four-cycle products are
`1` only on constant quadruples, so the pattern `0,0,1,1,2,3` gives
`E = 2` (Lean: `identical_pattern_ne_zero`; checker: exactly `16200`
nonzero labels for identical and for random flag-adapted bases over
`F_3`, versus about `30600`-`30800` for random bases; annealing over
`F_3` bases did not go below the identical/flag count `16200` in the
runs recorded for this lane — computational evidence only).

**Computational observation (not proved here).**  For a pairing of four
indices into two pairs with two singles, e.g.
`S = sum_{t,s} E(t,t,s,s,x,y)`, the value is independent of the single
labels `x,y` in random `F_3` tests (checker-verified), and more
generally the contraction of `G` with the two pair operators
`Delta_01 = sum_t P_0^t (x) P_1^t`, `Delta_23 = sum_s P_2^s (x) P_3^s`
appears to equal `S * tr(X) tr(Y)` for arbitrary operators `X,Y`.
Proving that contraction identity and showing some pairing has
`S != 0`, or else deriving flag-like structure from `S = 0` for all
pairings, is a named next flip.  For identical/flag bases every such
`S` is `0`, so this route needs the dichotomy, not `S` alone.

## Priority audit note (unaudited beyond this scan; no claim)

Dimension six in characteristic three is not covered by the classical
Alon-Tarsi/Drisko/Glynn route: `n = 6 = 5+1` gives Rota only in
characteristics not dividing `ELS(6)-OLS(6)`, whose Onn coefficient
`199065600 = 2^15 3^5 5^2` is divisible by three.  Ercan
(arXiv:2612.11136) proves dimension `p` in characteristic `p`
(`3/3`, `5/5`, not `6/3`) and regular matroids via Alon-Tarsi counts.
The in-repo dimension `p+1` in characteristic `p` result gives `4/3`
and `6/5`, not `6/3`.  No source found in this scan proves or refutes
dimension six in characteristic three, or the existence of a label
with `E(a) != 0`.  Arbitrary rank-six matroids (3-connected,
non-paving, non-regular; binary/ternary representable cases) remain
open and are not addressed here.

## Replay

    python3 check_char3.py && python3 -O check_char3.py
    lean -DwarningAsError=true Char3SixMark.lean   # Lean 4.36.0, core only

Checker labels: computational (random `F_3` bases, exact counts for
identical/flag cases, negative controls for identity/constant
patterns).  Lean labels: PURE finite core (coefficient congruences,
identical-pattern evaluations, `q` evaluations), zero sorry/admit/
native_decide, axioms subset of `{propext}`.  The identities
`E = -sum det M_S = q(T_a)`, marginal vanishing, the `F` reduction and
the `H(S)` form are written proofs above, not formalized.
