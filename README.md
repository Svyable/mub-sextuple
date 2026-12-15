# mub-sextuple

**Territory:** Rota's basis conjecture at rank six, characteristic five
(ProofAtlas #476).

## Exact target
Given six disjoint bases of a rank-6 matroid (first: vector case over
fields of characteristic 5), decompose into six transversal bases — or
exhibit a certified counterexample (matroid axioms included).

## Verdict (Dec 13, 2026)

**Characteristic-5 vector case: SOLVED (written), modulo the classical
invariant-theory trace formula below.** The pairwise-MUB residual is
closed by a rank-one obstruction: triple traces cannot all equal 1, and
any triple trace `s ≠ 1` makes the three-mark value nonzero because the
discriminant `9 - 4 = 5 = 0` collapses `s + s⁻¹ + 3` to `(s-1)²/s`.

**Overall target: NOT SOLVED.** Characteristic 2, characteristic 3, and
arbitrary rank-6 matroids remain open; nothing here touches them. This is
not a Palomar/upstream submission; no priority claim is made (the
rank-one step is candidate-novel pending a prior-art audit).

## Status labels
- **Written:** the proof below. Inputs: Onn's identity (classical), the
  marked-contraction factorization and its trace formula (classical
  first fundamental theorem for `GL` + diagonal Latin-square table;
  derivation in the prior lane, `Svyable/500` PR #5), and the new
  rank-one triple-trace obstruction.
- **Computational:** `check_triple.py` (exact, explicit guards, passes
  under `python3` and `python3 -O`): partition-lattice expansion of the
  trace formula to the two-/three-mark formulas, diagonal table
  arithmetic, tensor-product MUB triple over `GF(25)` (pair traces 1,
  triple traces never 1, three-mark value always nonzero), transition
  matrix minors vs the rank-one prediction, discriminant check.
  `check_rota.py`: Onn `c_6` recomputation and transversal solver on
  structured `F_5` instances.
- **PURE (Lean core):** `MubSextupleCore.lean`, core-only, zero sorry,
  `-DwarningAsError`, axioms ⊆ {propext}: `c_6` factorization, expansion
  coefficients mod 5, discriminant and three-mark nonvanishing in
  `Fin 5`, rank-one minor identity in `Fin 5`, abstract bridge
  (nonzero placement sum ⇒ nonzero term). The trace formula and the
  rank-one argument over a general char-5 field are **not** formalized.
- **CLAIM (not ours):** Ercan arXiv:2612.11136, including the rank-query
  boundary `K(6) = 4` (first four bases placeable from rank queries
  alone, fifth not guaranteeable). No conflict: the proof below uses
  full basis data through the trace formula, not rank queries.
  Rank-five aiXiv:2612.03914 likewise not relied on.

## Proof (characteristic 5, vector case)

Let `A_1,…,A_6` be bases of a 6-dimensional space over a field of
characteristic 5, `v_{i,a}` the vectors of `A_i`, and
`Q_i^a = v_{i,a} ⊗ v_{i,a}^*` the rank-one projection onto `v_{i,a}`
along the other basis vectors (`v_{i,a}^*` the dual functional).

**Marked contraction.** For marks in distinct rows and columns, the
signed placement sum `P` over placements respecting the marks factors
as `P = (∏ᵢ det Aᵢ) · F(X_1,…,X_5)`, where `X_i` is the mark operator
in row `i` (`Q_i^a` for a pure mark, `I` for no mark) and `F` is the
universal alternator contraction. A nonzero `P` forces a transversal
placement: some term is nonzero, and a nonzero term has every column
determinant nonzero. By the first fundamental theorem for `GL`
(classical), `F` is a combination of symmetrized trace monomials;
polarization from its diagonal (Latin-square) values gives integer
coefficients `1536, 4608, 6144, -4608, -1536, 6144, 16896` by partition
type `5, 4+1, 3+2, 2+2+1, 3+1+1, 2+1+1+1, 1^5`. Expanding with
arguments set to `I` (`tr I = 6 ≡ 1 mod 5`; expansion recomputed in
`check_triple.py`):

    F(Y,Z,I,I,I)   = tr Y · tr Z − tr(YZ)                     (mod 5)
    F(Y,Z,W,I,I)   = 3[tr Y·tr(ZW) + tr Z·tr(YW) + tr W·tr(YZ)
                        + tr(YZW) + tr(YWZ)]                 (mod 5)

Row/column relabeling moves two (resp. three) marks in distinct rows
and columns to the first two (resp. three) diagonal cells; signs
cancel in even order 6.

**Two marks.** With `Y = Q_i^a`, `Z = Q_j^b` (trace 1 each),
`F = 1 − tr(Q_i^a Q_j^b)`. If any pair of bases is not mutually
unbiased — `tr(Q_i^a Q_j^b) ≠ 1` for some `a, b` — a transversal
decomposition exists. Assume henceforth pairwise mutual unbiasedness:
`tr(Q_i^a Q_j^b) = 1` for all `i ≠ j, a, b` (the char-5 normalization
`1/6 = 1`).

**Three marks.** With `Y = Q_1^a`, `Z = Q_2^b`, `W = Q_3^c`, pairwise
unbiasedness gives `tr Y = tr(ZW) = … = 1`, so

    F(Q_1^a, Q_2^b, Q_3^c, I, I) = 3[s + s_rev + 3]   (mod 5),

where `s = tr(Q_1^a Q_2^b Q_3^c)` and
`s_rev = tr(Q_1^a Q_3^c Q_2^b)`. Writing `Q_1^a = x ξ`,
`Q_2^b = y η`, `Q_3^c = z ζ` (vector ⊗ dual functional),

    s     = ξ(y) η(z) ζ(x),     s_rev = ξ(z) ζ(y) η(x),

and the three pair traces `ξ(y)η(x) = η(z)ζ(y) = ζ(x)ξ(z) = 1` give
`s · s_rev = 1`; in particular `s ≠ 0` and `s_rev = s⁻¹`. In
characteristic 5,

    s · (s + s⁻¹ + 3) = s² + 3s + 1 = (s − 1)²

(discriminant `9 − 4 = 5 = 0`, double root `s = 1`). Hence the
three-mark value is nonzero **iff `s ≠ 1`**.

**Rank-one obstruction (the flip).** The triple traces cannot all
equal 1. Fix `a` and suppose `s = 1` for all `b, c`. Pairwise
unbiasedness gives `ξ(y_b) ≠ 0` and `ζ_c(x_a) ≠ 0` (each is a factor
of a pair trace equal to 1), and `s = ξ(y_b) η_b(z_c) ζ_c(x_a) = 1`
forces

    η_b(z_c) = ξ(y_b)⁻¹ · ζ_c(x_a)⁻¹ = r_b · t_c   for all b, c.

So the transition matrix `H = (η_b(z_c))` between bases 2 and 3 would
be rank one: every column a multiple of `r`. But `H` is a change of
basis matrix, hence invertible of rank 6 — contradiction. Therefore
some label triple has `s ≠ 1`, its three-mark value `3[s + s⁻¹ + 3]`
is nonzero mod 5, `P ≠ 0`, and a transversal decomposition exists. ∎

Whether pairwise-MUB sextuples exist in characteristic 5 is now
irrelevant to decomposition: three marks decide any triple inside one.
(Tensor-product MUB triples do exist — dim `6 = 2 × 3` over `GF(25)`,
`check_triple.py` — and there every triple trace is `≠ 1`.)

## Residual and next flip
- **Characteristic 2 and 3:** the marked coefficients are all divisible
  by 2 resp. 3 (`c_6 = 2^15·3^5·5^2`, diagonal table likewise), so
  this identity is silent; a different identity is needed.
- **Arbitrary matroids rank 6:** open (rank 5 already open in general).
- **Certification flip:** formalize the marked contraction + trace
  formula in Lean (Mathlib) to promote the written proof to PURE;
  prior-art audit of the rank-one step before any novelty language.

## Prior art / credit
Rota; Onn; Ercan arXiv:2612.11136 (CLAIM, screened, not relied on).
No priority claim.


## Characteristic three, rank six: six-mark lane (Dec 15, 2026)

**Verdict: EXACT WALL.**  See [CHAR3.md](CHAR3.md).  The six-mark value
`E(a)` is pinned exactly, the coefficient table is completed (only
double-transposition and four-cycle coefficients survive mod 3), and
`E(a) = -sum_{|S|=4} det M_S(a) = tr(T_a^4) + (tr(T_a^2))^2` is proved
in writing, with marginal vanishing, the four-operator reduction `F`,
and the last-projection form `H(S)`.  Identical/flag-adapted bases are
not falsifiers (`E=2` on pattern `0,0,1,1,2,3`, Lean-certified).
Remaining wall: prove some label has `E(a) != 0` for arbitrary bases
in characteristic three, or exhibit bases with `E(a)=0` for all labels.
Lean core `Char3SixMark.lean` (core-only, axioms subset of `{propext}`)
and checker `check_char3.py` are in CI.  No priority claim.
