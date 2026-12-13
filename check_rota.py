#!/usr/bin/env python3
"""Exact checker for Rota rank-6 core. No floating point.
1) Reduced Latin-square sign sums (n=2,4,6) -> Onn coefficient c_n=n!(n-1)!*S.
2) Transversal-decomposition solver (exhaustive backtracking, sound pruning:
   a dependent partial column can never complete to a basis) tested on random
   bases over F2,F3,F5, graphic (K7 multigraph) bases, and controls.
3) Local-exchange lemma spot-verification on hill-climbed arrangements.
"""
import itertools, math, random, sys
from collections import defaultdict

def sign_perm(p):
    inv = sum(1 for i in range(len(p)) for j in range(i+1, len(p)) if p[i] > p[j])
    return -1 if inv % 2 else 1

def reduced_sign_sum(n):
    grid = [[-1]*n for _ in range(n)]
    for i in range(n):
        grid[0][i] = i; grid[i][0] = i
    cells = [(r, c) for r in range(1, n) for c in range(1, n)]
    row_used = [set(x for x in grid[r] if x >= 0) for r in range(n)]
    col_used = [set(grid[r][c] for r in range(n) if grid[r][c] >= 0) for c in range(n)]
    total = 0; ssum = 0
    def bt(idx):
        nonlocal total, ssum
        if idx == len(cells):
            total += 1; s = 1
            for r in range(n): s *= sign_perm(grid[r])
            for c in range(n): s *= sign_perm([grid[r][c] for r in range(n)])
            ssum += s; return
        r, c = cells[idx]
        for v in range(n):
            if v not in row_used[r] and v not in col_used[c]:
                grid[r][c] = v; row_used[r].add(v); col_used[c].add(v)
                bt(idx+1)
                row_used[r].remove(v); col_used[c].remove(v); grid[r][c] = -1
    bt(0)
    return total, ssum

def factorint(m):
    f = {}; d = 2
    while d*d <= m:
        while m % d == 0:
            f[d] = f.get(d, 0) + 1; m //= d
        d += 1 if d == 2 else 2
    if m > 1: f[m] = f.get(m, 0) + 1
    return f

# ---- transversal solver, cell-by-cell with sound pruning ----
def solve_cells(n, try_add_col, initial):
    """Assign row i element j (i>=1) to a distinct column; try_add_col(col, i, j)
    returns an undo token or None if the partial column would be dependent.
    Exhaustive; pruning sound (supersets of dependent sets are dependent).
    initial: list of columns already containing row 0."""
    cols = [list(c) for c in initial]
    cells = [(i, j) for i in range(1, n) for j in range(n)]
    used = [set() for _ in range(n)]
    def bt(idx):
        if idx == len(cells):
            return [tuple(c) for c in cols]
        i, j = cells[idx]
        for col in range(n):
            if col in used[i]: continue
            undo = try_add_col(col, i, j)
            if undo is None: continue
            used[i].add(col); cols[col].append((i, j))
            r = bt(idx+1)
            if r is not None: return r
            cols[col].pop(); used[i].remove(col); undo()
        return None
    return bt(0)

def basis_try_add(basis, vec, p):
    v = list(vec)
    for piv, b in basis:
        if v[piv] % p:
            f = v[piv] * pow(b[piv], -1, p) % p
            v = [(a - f*bb) % p for a, bb in zip(v, b)]
    piv = next((i for i in range(len(vec)) if v[i] % p), None)
    if piv is None: return None
    return basis + [(piv, v)]

def solve_fp(rows_vec, p):
    n = len(rows_vec)
    bases = [[] for _ in range(n)]
    initial = []
    for j in range(n):
        bases[j] = basis_try_add(bases[j], rows_vec[0][j], p)
        assert bases[j] is not None
        initial.append([(0, j)])
    def try_add_col(col, i, j):
        nb = basis_try_add(bases[col], rows_vec[i][j], p)
        if nb is None: return None
        old = bases[col]; bases[col] = nb
        def undo(col=col, old=old): bases[col] = old
        return undo
    return solve_cells(n, try_add_col, initial)

def rank_mod(vecs, p):
    mat = [list(v) for v in vecs]; rank = 0; rows = len(mat)
    if rows == 0: return 0
    cols = len(mat[0])
    for c in range(cols):
        piv = next((r for r in range(rank, rows) if mat[r][c] % p), None)
        if piv is None: continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        inv = pow(mat[rank][c], -1, p)
        mat[rank] = [(x*inv) % p for x in mat[rank]]
        for r in range(rows):
            if r != rank and mat[r][c] % p:
                f = mat[r][c]
                mat[r] = [(a - f*b) % p for a, b in zip(mat[r], mat[rank])]
        rank += 1
    return rank

def random_basis(rng, n, p):
    while True:
        vecs = [tuple(rng.randrange(p) for _ in range(n)) for _ in range(n)]
        if rank_mod(vecs, p) == n: return vecs

def main():
    print("== Latin sign sums ==", flush=True)
    expected = {2: (1, 1, 2), 4: (4, 4, 576), 6: (9408, 2304, 199065600)}
    for n in (2, 4, 6):
        total, s = reduced_sign_sum(n)
        c = math.factorial(n)*math.factorial(n-1)*s
        print(f"n={n} reduced={total} sign_sum={s} c_n={c} factor={factorint(c)}", flush=True)
        assert (total, s, c) == expected[n], (n, total, s, c)
    print("c_6 prime divisors:", sorted(factorint(199065600)))
    assert sorted(factorint(199065600)) == [2, 3, 5]

    rng = random.Random(20261212)
    print("== transversal solver: random bases over Fp, n=6 ==", flush=True)
    for p in (2, 3, 5):
        solved = 0; trials = 60
        for t in range(trials):
            rows_vec = [random_basis(rng, 6, p) for _ in range(6)]
            sol = solve_fp(rows_vec, p)
            assert sol is not None, f"COUNTEREXAMPLE? p={p} trial={t} rows={rows_vec}"
            for col in sol:
                assert len(col) == 6
                assert rank_mod([rows_vec[i][j] for i, j in col], p) == 6
                assert sorted(i for i, j in col) == list(range(6))
            assert sorted(e for col in sol for e in col) == [(i, j) for i in range(6) for j in range(6)]
            solved += 1
        print(f"F{p}: {solved}/{trials} decomposed", flush=True)

    print("== graphic: 6 disjoint spanning trees of a K7 multigraph ==", flush=True)
    for trial in range(30):
        base_tree = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6)]
        edges = []
        for i in range(6):
            perm = list(range(7)); rng.shuffle(perm)
            edges.append([(perm[u], perm[v]) for u, v in base_tree])
        # column state: union-find parent lists
        parents = [list(range(7)) for _ in range(6)]
        def find(par, x):
            while par[x] != x: par[x] = par[par[x]]; x = par[x]
            return x
        initial = []
        for j in range(6):
            u, v = edges[0][j]; parents[j][find(parents[j], u)] = find(parents[j], v)
            initial.append([(0, j)])
        def try_add_col(col, i, j, edges=edges, parents=parents):
            par = parents[col][:]
            u, v = edges[i][j]; ru, rv = find(par, u), find(par, v)
            if ru == rv: return None
            par[ru] = rv; old = parents[col]; parents[col] = par
            def undo(col=col, old=old): parents[col] = old
            return undo
        sol = solve_cells(6, try_add_col, initial)
        assert sol is not None, f"graphic counterexample trial {trial}"
    print("graphic: 30/30 decomposed", flush=True)

    print("== controls ==", flush=True)
    # positive: coordinate bases (Latin) over F2
    rows_vec = [[tuple(1 if k == j else 0 for k in range(6)) for j in range(6)] for _ in range(6)]
    assert solve_fp(rows_vec, 2) is not None
    # negative/falsifier controls at n=3 via oracle cell solver:
    # oracle: a column is independent iff it has at most 1 element -> unsat
    for cap in (1, 2):
        col_sizes = [1, 1, 1]
        def try_add_col(col, i, j, cap=cap, col_sizes=col_sizes):
            if col_sizes[col] + 1 > cap: return None
            col_sizes[col] += 1
            def undo(col=col): col_sizes[col] -= 1
            return undo
        assert solve_cells(3, try_add_col, [[(0, j)] for j in range(3)]) is None
    print("controls pass (Latin solvable; two unsat oracles rejected)", flush=True)

    print("== exchange-lemma spot check (hill-climbed local optima, F2) ==")
    # arrangement = per-row permutations; score = sum of column ranks.
    # At a swap-local optimum, verify: redundant x in col j, row-mate y in col k,
    # y not in cl(Cj)  ==>  y essential in Ck and x in cl(Ck - y).
    checks = 0
    for trial in range(40):
        rows_vec = [random_basis(rng, 6, 2) for _ in range(6)]
        arr = [list(range(6)) for _ in range(6)]  # arr[i][j]=index in row i at col j
        def col_vecs(j, arr=arr, rv=rows_vec): return [rv[i][arr[i][j]] for i in range(6)]
        def score(arr=arr): return sum(rank_mod(col_vecs(j), 2) for j in range(6))
        improved = True
        while improved:
            improved = False; cur = score()
            for i in range(6):
                for j in range(6):
                    for k in range(j+1, 6):
                        arr[i][j], arr[i][k] = arr[i][k], arr[i][j]
                        if score() > cur: improved = True; cur = score()
                        else: arr[i][j], arr[i][k] = arr[i][k], arr[i][j]
        cols = [col_vecs(j) for j in range(6)]
        ranks = [rank_mod(c, 2) for c in cols]
        for j in range(6):
            for i in range(6):
                x = cols[j][i]
                rest = [cols[j][t] for t in range(6) if t != i]
                if rank_mod(rest, 2) != ranks[j]: continue  # x not redundant
                for k in range(6):
                    if k == j: continue
                    y = cols[k][i]
                    if rank_mod(cols[j] + [y], 2) == ranks[j]: continue  # y in cl(Cj)
                    restk = [cols[k][t] for t in range(6) if t != i]
                    assert rank_mod(restk, 2) == ranks[k] - 1, "y must be essential"
                    assert rank_mod(restk + [x], 2) == ranks[k] - 1, "x in cl(Ck-y)"
                    checks += 1
    print(f"exchange implications verified: {checks} (vacuous if optimum already defect 0)")
    print("ALL PASS")

if __name__ == "__main__":
    main()
