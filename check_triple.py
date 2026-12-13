#!/usr/bin/env python3
"""Exact checker for the triple-trace rank-one obstruction (char 5, dim 6).

Guards are explicit raises, so this file is meaningful under `python3 -O`
(bare `assert` would be stripped).  All arithmetic is exact: integers and
GF(25) = F5[t]/(t^2-2).

What is checked
---------------
1. Expansion arithmetic: from the trace-formula coefficients of the marked
   contraction F (written/classical input, see README), setting three resp.
   four arguments to I (tr I = 6) gives, mod 5,
       F(Y,Z,W,I,I) = 3[trY tr(ZW) + trZ tr(YW) + trW tr(YZ)
                        + tr(YZW) + tr(YWZ)],
       F(Y,Z,I,I,I) = trY trZ - tr(YZ).
   The partition-lattice expansion is recomputed here from the coefficients.
2. Diagonal pattern table t_P (Latin-square signed counts, written input):
   assignments * t_P sums to c_6 = 199065600; values mod 5 as tabulated.
3. Tensor-product MUB triple in dim 6 = 2 x 3 over GF(25): pairwise
   tr(Q_i^a Q_j^b) = 1 for i != j (the char-5 MUB normalization 1/6 = 1),
   triple traces s = tr(Q_1^a Q_2^b Q_3^c) satisfy s * s_rev = 1,
   s != 1 for every label triple of this example, and the three-mark value
   3(s + s_rev + 3) is nonzero.  So three marks decide this triple.
4. Rank-one obstruction, concretely: for the same triple, the transition
   matrix H_{b,c} = eta_b(z_c) between bases 2 and 3 has a nonzero 2x2
   minor (it is invertible), while the matrix predicted by "all triple
   traces = 1", H_{b,c} = 1/(xi_a(y_b) zeta_c(x_a)) at fixed a, is rank one
   (all 2x2 minors zero) and is not H.  Positive control: the predicted
   matrix really is rank one.  Falsifier control: a perturbed coefficient
   in (1) is detected.
5. Discriminant: in GF(25), s + s^{-1} + 3 = 0 iff s = 1 (all 24 nonzero
   s checked); equivalently s^2 + 3s + 1 = (s-1)^2 in characteristic 5
   (9 - 4 = 5 = 0, double root).
"""
import itertools
import math
from collections import Counter, defaultdict
from fractions import Fraction


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------- expansion
COEFF = {(5,): 1536, (4, 1): 4608, (3, 2): 6144, (2, 2, 1): -4608,
         (3, 1, 1): -1536, (2, 1, 1, 1): 6144, (1, 1, 1, 1, 1): 16896}


def partitions(s):
    s = list(s)
    if not s:
        yield []
        return
    first = s[0]
    for rest in partitions(s[1:]):
        for i in range(len(rest)):
            yield rest[:i] + [[first] + rest[i]] + rest[i + 1:]
        yield [[first]] + rest


def expand(nvars, coeff):
    """F with first `nvars` arguments generic, the rest I (tr I = 6).

    Returns dict: monomial (sorted tuple of trace factors) -> integer coeff.
    A trace factor is a tuple of variable indices in cyclic order
    (canonical rotation); length 1 = tr, length 2 = tr of product, etc.
    """
    expr = defaultdict(int)
    for part in partitions(range(5)):
        typ = tuple(sorted((len(b) for b in part), reverse=True))
        c = coeff[typ]
        block_options = []
        for b in part:
            block_options.append([(b[0],) + p
                                  for p in itertools.permutations(b[1:])])
        for combo in itertools.product(*block_options):
            factors = []
            const = 1
            for order in combo:
                vars_ = [v for v in order if v < nvars]
                if not vars_:
                    const *= 6
                elif len(vars_) == 1:
                    factors.append((vars_[0],))
                elif len(vars_) == 2:
                    factors.append(tuple(sorted(vars_)))
                else:
                    i = vars_.index(min(vars_))
                    factors.append(tuple(vars_[i:] + vars_[:i]))
            expr[tuple(sorted(factors))] += c * const
    return dict(expr)


def check_expansion():
    e3 = expand(3, COEFF)
    expect3 = {((0,), (1, 2)): 3, ((0, 2), (1,)): 3, ((0, 1), (2,)): 3,
               ((0, 1, 2),): 3, ((0, 2, 1),): 3}
    got3 = {k: v % 5 for k, v in e3.items() if v % 5}
    check(got3 == expect3, f"three-mark expansion {got3} != {expect3}")
    check(e3[((0,), (1,), (2,))] % 5 == 0, "trY trZ trW must vanish mod 5")
    e2 = expand(2, COEFF)
    got2 = {k: v % 5 for k, v in e2.items() if v % 5}
    check(got2 == {((0,), (1,)): 1, ((0, 1),): 4},
          f"two-mark expansion {got2}")
    # falsifier control: perturbing one coefficient must break the identity
    bad = dict(COEFF)
    bad[(5,)] += 1
    got_bad = {k: v % 5 for k, v in expand(3, bad).items() if v % 5}
    check(got_bad != expect3, "perturbed coefficient not detected")
    print("expansion: F(Y,Z,W,I,I)=3[sum trY tr(ZW)+cyclic], "
          "F(Y,Z,I,I,I)=trY trZ-tr(YZ) (mod 5); falsifier detected")


def check_coefficients_from_table():
    """Re-derive COEFF from t_P by Mobius inversion on the partition lattice.

    For diagonal marks d_i = e_{a_i}, F = t_{pattern(a)} and a trace
    monomial over blocks Q evaluates to prod_B (|B|-1)! if every block is
    contained in an equality class of a, else 0.  Solving the 7x7 system
    must return COEFF exactly (rationals)."""
    table = {(5,): 276480, (4, 1): 55296, (3, 2): 36864, (3, 1, 1): 32256,
             (2, 2, 1): 24576, (2, 1, 1, 1): 23040, (1, 1, 1, 1, 1): 16896}
    reps = {(5,): [frozenset(range(5))],
            (4, 1): [frozenset(range(4)), frozenset([4])],
            (3, 2): [frozenset(range(3)), frozenset([3, 4])],
            (3, 1, 1): [frozenset(range(3)), frozenset([3]), frozenset([4])],
            (2, 2, 1): [frozenset([0, 1]), frozenset([2, 3]), frozenset([4])],
            (2, 1, 1, 1): [frozenset([0, 1]), frozenset([2]), frozenset([3]),
                           frozenset([4])],
            (1, 1, 1, 1, 1): [frozenset([i]) for i in range(5)]}
    allparts = [[frozenset(b) for b in p] for p in partitions(range(5))]

    def typ(part):
        return tuple(sorted((len(b) for b in part), reverse=True))

    types = list(table.keys())
    rows = []
    for ty in types:
        P = reps[ty]
        row = [Fraction(0)] * len(types)
        for Q in allparts:
            if all(any(b <= pb for pb in P) for b in Q):
                w = 1
                for b in Q:
                    w *= math.factorial(len(b) - 1)
                row[types.index(typ(Q))] += w
        rows.append(row + [Fraction(table[ty])])
    n = len(types)
    for c in range(n):
        piv = next(r for r in range(c, n) if rows[r][c] != 0)
        rows[c], rows[piv] = rows[piv], rows[c]
        d = rows[c][c]
        rows[c] = [x / d for x in rows[c]]
        for r in range(n):
            if r != c and rows[r][c] != 0:
                f = rows[r][c]
                rows[r] = [x - f * y for x, y in zip(rows[r], rows[c])]
    solved = {types[i]: rows[i][-1] for i in range(n)}
    check(solved == {k: Fraction(v) for k, v in COEFF.items()},
          f"Mobius coefficients {solved}")
    print("coefficients: Mobius inversion of t_P table returns COEFF exactly")


def check_table():
    # pattern -> (t_P, assignments); written input from Latin enumeration
    table = {(5,): (276480, 6), (4, 1): (55296, 150), (3, 2): (36864, 300),
             (3, 1, 1): (32256, 1200), (2, 2, 1): (24576, 1800),
             (2, 1, 1, 1): (23040, 3600), (1, 1, 1, 1, 1): (16896, 720)}
    total = sum(t * a for t, a in table.values())
    check(total == 199065600, f"table sum {total}")
    check(199065600 == 2**15 * 3**5 * 5**2, "c6 factorization")
    mods = {p: t % 5 for p, (t, a) in table.items()}
    check(mods == {(5,): 0, (4, 1): 1, (3, 2): 4, (3, 1, 1): 1,
                   (2, 2, 1): 1, (2, 1, 1, 1): 0, (1, 1, 1, 1, 1): 1},
          f"t_P mod 5 {mods}")
    print("table: sum assignments*t_P = c_6 = 2^15*3^5*5^2, t_P mod 5 ok")


# ------------------------------------------------------------------- GF(25)
def gadd(a, b):
    return ((a[0] + b[0]) % 5, (a[1] + b[1]) % 5)


def gmul(a, b):
    return ((a[0] * b[0] + 2 * a[1] * b[1]) % 5,
            (a[0] * b[1] + a[1] * b[0]) % 5)


def gneg(a):
    return ((-a[0]) % 5, (-a[1]) % 5)


def ginv(a):
    check(a != (0, 0), "inverse of zero")
    d = (a[0] * a[0] - 2 * a[1] * a[1]) % 5
    di = pow(d, -1, 5)
    return (a[0] * di % 5, (-a[1]) * di % 5)


def gpow(a, n):
    r = (1, 0)
    for _ in range(n):
        r = gmul(r, a)
    return r


ONE, ZERO, MONE = (1, 0), (0, 0), (4, 0)


def mat_inv(M):
    n = len(M)
    A = [row[:] + [ONE if i == j else ZERO for j in range(n)]
         for i, row in enumerate(M)]
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != ZERO), None)
        check(piv is not None, "singular matrix")
        A[c], A[piv] = A[piv], A[c]
        iv = ginv(A[c][c])
        A[c] = [gmul(x, iv) for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != ZERO:
                f = A[r][c]
                A[r] = [gadd(x, gneg(gmul(f, y))) for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]


def cols_to_mat(cols):
    return [[cols[c][r] for c in range(len(cols))]
            for r in range(len(cols[0]))]


def projections(cols):
    Ai = mat_inv(cols_to_mat(cols))
    n = len(cols)
    return [[[gmul(cols[a][r], Ai[a][c]) for c in range(n)]
             for r in range(n)] for a in range(n)]


def mm(A, B):
    n = len(A)
    out = []
    for r in range(n):
        row = []
        for c in range(n):
            s = ZERO
            for k in range(n):
                s = gadd(s, gmul(A[r][k], B[k][c]))
            row.append(s)
        out.append(row)
    return out


def trace(A):
    s = ZERO
    for i in range(len(A)):
        s = gadd(s, A[i][i])
    return s


def kron_cols(cols_a, cols_b):
    out = []
    for va in cols_a:
        for vb in cols_b:
            out.append(tuple(gmul(x, y) for x in va for y in vb))
    return out


def tensor_triple():
    els = [(a, b) for a in range(5) for b in range(5) if (a, b) != ZERO]
    g = [e for e in els if gpow(e, 24) == ONE and gpow(e, 12) != ONE
         and gpow(e, 8) != ONE][0]
    i4 = gpow(g, 6)    # order 4
    om = gpow(g, 8)    # order 3
    check(gpow(i4, 2) == MONE and gpow(om, 3) == ONE and om != ONE,
          "roots of unity")
    bases2 = [[(ONE, ZERO), (ZERO, ONE)],
              [(ONE, ONE), (ONE, MONE)],
              [(ONE, i4), (ONE, gneg(i4))]]
    bases3 = [[(ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE)],
              [tuple(gpow(om, (a * b) % 3) for a in range(3))
               for b in range(3)],
              [tuple(gpow(om, (a * a + a * b) % 3) for a in range(3))
               for b in range(3)]]
    # factor pair traces: 1/2 = 3 and 1/3 = 2 in char 5
    for bases, expect in ((bases2, (3, 0)), (bases3, (2, 0))):
        Ps = [projections(b) for b in bases]
        d = len(bases[0])
        for x in range(3):
            for y in range(3):
                if x == y:
                    continue
                vals = {trace(mm(Ps[x][a], Ps[y][b]))
                        for a in range(d) for b in range(d)}
                check(vals == {expect}, f"factor pair traces {vals}")
    return [kron_cols(bases2[k], bases3[k]) for k in range(3)]


def check_triple():
    bases = tensor_triple()
    Ps = [projections(b) for b in bases]
    for x in range(3):
        for y in range(3):
            if x == y:
                continue
            vals = {trace(mm(Ps[x][a], Ps[y][b]))
                    for a in range(6) for b in range(6)}
            check(vals == {ONE}, f"dim-6 pair traces bases {x},{y}: {vals}")
    print("tensor triple: pairwise MUB in dim 6 over GF(25), pair trace 1")
    dist = Counter()
    for a in range(6):
        for b in range(6):
            for c in range(6):
                s = trace(mm(mm(Ps[0][a], Ps[1][b]), Ps[2][c]))
                s_rev = trace(mm(mm(Ps[0][a], Ps[2][c]), Ps[1][b]))
                check(gmul(s, s_rev) == ONE, f"s*s_rev != 1 at {a}{b}{c}")
                check(s != ONE, f"triple trace 1 at {a}{b}{c} (unexpected)")
                val = gmul((3, 0), gadd(gadd(s, s_rev), (3, 0)))
                check(val != ZERO, f"three-mark value zero at {a}{b}{c}")
                dist[s] += 1
    print(f"triple traces: distribution {dict(dist)}; none equals 1; "
          "3(s+s_rev+3) != 0 for all 216 label triples")
    return bases


def check_rank_one(bases):
    # H_{b,c} = eta_b(z_c) = (B^{-1} C)_{b,c}, bases B=bases[1], C=bases[2]
    Binv = mat_inv(cols_to_mat(bases[1]))
    H = mm(Binv, cols_to_mat(bases[2]))
    minors = []
    for b1, b2 in itertools.combinations(range(6), 2):
        for c1, c2 in itertools.combinations(range(6), 2):
            det = gadd(gmul(H[b1][c1], H[b2][c2]),
                       gneg(gmul(H[b1][c2], H[b2][c1])))
            if det != ZERO:
                minors.append((b1, b2, c1, c2, det))
    check(minors, "H has all 2x2 minors zero (would be rank <= 1)")
    print(f"transition H: {len(minors)} nonzero 2x2 minors, "
          f"e.g. rows {minors[0][:2]} cols {minors[0][2:4]} det {minors[0][4]}")
    # Predicted H under "all triple traces = 1" at fixed a=0:
    # H_{b,c} = 1/(xi_0(y_b) zeta_c(x_0)); xi_0 = row 0 of A^{-1},
    # zeta_c(x_0) = (C^{-1} x_0)_c.
    Ainv = mat_inv(cols_to_mat(bases[0]))
    Cinv = mat_inv(cols_to_mat(bases[2]))
    x0 = bases[0][0]
    xi_y = []
    for b in range(6):
        s = ZERO
        for k in range(6):
            s = gadd(s, gmul(Ainv[0][k], bases[1][b][k]))
        xi_y.append(s)
    zeta_x = []
    for c in range(6):
        s = ZERO
        for k in range(6):
            s = gadd(s, gmul(Cinv[c][k], x0[k]))
        zeta_x.append(s)
    check(all(v != ZERO for v in xi_y + zeta_x),
          "pair-MUB factors must be nonzero")
    pred = [[ginv(gmul(xi_y[b], zeta_x[c])) for c in range(6)]
            for b in range(6)]
    # positive control: predicted matrix is rank one (all minors zero)
    for b1, b2 in itertools.combinations(range(6), 2):
        for c1, c2 in itertools.combinations(range(6), 2):
            det = gadd(gmul(pred[b1][c1], pred[b2][c2]),
                       gneg(gmul(pred[b1][c2], pred[b2][c1])))
            check(det == ZERO, "predicted matrix not rank one")
    check(pred != H, "predicted rank-one matrix equals H (contradiction lost)")
    print("rank-one prediction: all minors zero (control) and != H; "
          "all-triple-traces-1 is impossible for this triple")


def check_discriminant():
    for a in range(5):
        for b in range(5):
            s = (a, b)
            if s == ZERO:
                continue
            val = gadd(gadd(s, ginv(s)), (3, 0))
            check((val == ZERO) == (s == ONE),
                  f"discriminant at s={s}: val={val}")
    print("discriminant: s+s^-1+3=0 iff s=1 in GF(25) (9-4=5=0)")


def main():
    check_expansion()
    check_coefficients_from_table()
    check_table()
    bases = check_triple()
    check_rank_one(bases)
    check_discriminant()
    print("ALL PASS")


if __name__ == "__main__":
    main()
