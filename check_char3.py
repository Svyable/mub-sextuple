#!/usr/bin/env python3
"""Independent checker for the characteristic-three six-mark lane.

Labels are exact: this is computational evidence and finite verification,
not a proof that some label works for arbitrary bases.  The written
identities it checks are stated in README.md (char-3 section):
  E(a) = 2*(double-transposition sum) + (four-cycle sum)
       = -sum_{|S|=4} det M_S(a)
       = tr(T_a^4) + (tr(T_a^2))^2   in characteristic three,
where M_ij(a) = phi_j^{a_j}(v_i^{a_i}) and T_a is the sum of the six
chosen rank-one projections.  Guards are explicit raises so the checker
also fails under `python3 -O`.
"""
import itertools
import random
import sys


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


# ---------- linear algebra over F3 ----------
def inv_mod(M):
    n = 6
    A = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] % 3), None)
        if piv is None:
            return None
        A[c], A[piv] = A[piv], A[c]
        iv = pow(A[c][c], -1, 3)
        A[c] = [x * iv % 3 for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c]
                A[r] = [(x - f * y) % 3 for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]


def mm(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(6)) % 3 for j in range(6)]
            for i in range(6)]


def tr(X):
    return sum(X[i][i] for i in range(6)) % 3


def det_mod(M):
    n = len(M)
    A = [row[:] for row in M]
    det = 1
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] % 3), None)
        if piv is None:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        det = det * A[c][c] % 3
        iv = pow(A[c][c], -1, 3)
        for r in range(c + 1, n):
            if A[r][c]:
                f = A[r][c] * iv % 3
                A[r] = [(x - f * y) % 3 for x, y in zip(A[r], A[c])]
    return det % 3


def cycle_type(p):
    seen = [0] * 6
    types = []
    for i in range(6):
        if not seen[i]:
            j, length = i, 0
            while not seen[j]:
                seen[j] = 1
                j = p[j]
                length += 1
            types.append(length)
    return tuple(sorted(types, reverse=True))


PERMS = list(itertools.permutations(range(6)))
TERMS = []
for p in PERMS:
    t = cycle_type(p)
    coeff = 2 if t == (2, 2, 1, 1) else 1 if t == (4, 1, 1) else 0
    if coeff:
        TERMS.append((coeff, p))
require(len(TERMS) == 135, "45 double transpositions + 90 four-cycles")


def pairing_matrix(B, W, a):
    # M_ij = (B_i W_j)[a_i][a_j]
    X = [[mm(B[i], W[j]) for j in range(6)] for i in range(6)]
    return [[X[i][j][a[i]][a[j]] for j in range(6)] for i in range(6)]


def E_from_M(M):
    total = 0
    for coeff, p in TERMS:
        prod = 1
        for i in range(6):
            prod = prod * M[i][p[i]] % 3
        total = (total + coeff * prod) % 3
    return total


def E_principal_minors(M):
    total = 0
    for S in itertools.combinations(range(6), 4):
        total = (total + det_mod([[M[i][j] for j in S] for i in S])) % 3
    return (-total) % 3


def T_operator(B, W, a):
    return [[sum(B[i][a[i]][x] * W[i][y][a[i]] for i in range(6)) % 3
             for y in range(6)] for x in range(6)]


def q_of_T(T):
    T2 = mm(T, T)
    return (tr(mm(T2, T2)) + tr(T2) ** 2) % 3


def E_value(B, W, a):
    return q_of_T(T_operator(B, W, a))


def random_bases(rng):
    B = []
    while len(B) < 6:
        M = [[rng.randrange(3) for _ in range(6)] for _ in range(6)]
        if inv_mod(M) is not None:
            B.append(M)
    return B, [inv_mod(b) for b in B]


def main():
    rng = random.Random(20261215)

    # Coefficient table arithmetic (the list is recomputed by the board
    # DP recorded in the README; Lean certifies these congruences).
    coeffs = [1536, 1536, 0, -1024, 256, -1152, 576, 6144, 768, 5376, -384]
    require([c % 3 for c in coeffs] == [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0],
            "six-mark coefficients mod 3")
    require(all(c % 2 == 0 for c in coeffs), "six-mark coefficients even")

    # Identical bases: exact count and pattern controls.
    I = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
    B_id = [I] * 6
    W_id = [I] * 6
    require(E_value(B_id, W_id, (0, 0, 1, 1, 2, 3)) == 2,
            "identical 2,2,1,1 pattern must give E=2")
    require(E_value(B_id, W_id, (0, 1, 2, 3, 4, 5)) == 0,
            "identical identity pattern must give E=0 (negative control)")
    require(E_value(B_id, W_id, (0, 0, 0, 0, 0, 0)) == 0,
            "identical constant pattern must give E=0 (negative control)")
    count_id = sum(1 for a in itertools.product(range(6), repeat=6)
                   if E_value(B_id, W_id, a) != 0)
    require(count_id == 16200, f"identical nonzero count {count_id} != 16200")

    # Random bases over F3: three formulas for E agree; marginals vanish;
    # the paired sum S_P is independent of the two single labels.
    for trial in range(12):
        B, W = random_bases(rng)
        for _ in range(60):
            a = tuple(rng.randrange(6) for _ in range(6))
            M = pairing_matrix(B, W, a)
            e1 = E_from_M(M)
            e2 = E_principal_minors(M)
            e3 = E_value(B, W, a)
            require(e1 == e2 == e3,
                    f"E formulas disagree trial={trial} a={a}: {e1} {e2} {e3}")
        # Marginal over one label vanishes for fixed other labels.
        for _ in range(20):
            a = [rng.randrange(6) for _ in range(6)]
            r = rng.randrange(6)
            total = 0
            for x in range(6):
                a[r] = x
                total = (total + E_value(B, W, tuple(a))) % 3
            require(total == 0, f"one-label marginal nonzero trial={trial}")
        # Paired sum independence (computational observation).
        vals = set()
        for x in range(6):
            for y in range(6):
                total = sum(E_value(B, W, (t, t, s, s, x, y))
                            for t in range(6) for s in range(6)) % 3
                vals.add(total)
        require(len(vals) == 1,
                f"paired sum depends on single labels trial={trial}: {vals}")

    # Flag-adapted bases (upper triangular): same E count as identical.
    B_flag = []
    while len(B_flag) < 6:
        U = [[(1 + rng.randrange(2)) if i == j else
              (rng.randrange(3) if j > i else 0)
              for j in range(6)] for i in range(6)]
        if inv_mod(U) is not None:
            B_flag.append(U)
    W_flag = [inv_mod(b) for b in B_flag]
    count_flag = sum(1 for a in itertools.product(range(6), repeat=6)
                     if E_value(B_flag, W_flag, a) != 0)
    require(count_flag == 16200,
            f"flag-adapted nonzero count {count_flag} != 16200")

    print("check_char3: ok")
    print(f"  identical/flag nonzero labels: {count_id}/46656")
    print("  E = double+cycle = -sum principal 4-minors = q(T): verified")
    print("  one-label marginals vanish; paired sum independent of singles")
    return 0


if __name__ == "__main__":
    sys.exit(main())
