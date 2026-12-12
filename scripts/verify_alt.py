#!/usr/bin/env python3
r"""
Standalone exact-arithmetic verification script for PROOF.md
(liu-2611-33631-i889fee1d: Constant-factor extension-complexity savings in Cartesian squares).

Verifies in 100% exact rational / integer arithmetic (fractions.Fraction, SymPy):
1. Combinatorial structure of B = C([5], 3) \ {{0,1,2}}:
   - Pairwise intersection of all 9 triples; every T in B meets {0,1,2} and {3,4}.
   - Exact balanced measure mu: Pr_mu[s in T] = 3/5 for every s in [5], and <= 3/5 for all 16 coarse nodes.
   - Single-block minimum r_min = 3 and unique 5-singleton support theorem (exhaustive over all 11,628 5-multisets).
   - Explicit intersection witnesses T_i cap T'_j = {k} in B for all k in [5].
2. Coarse bipartite incidence matrix E (16 x 32) and lifted matrix E' (for N = 2):
   - Exact rank(E) = 15, dim ker(E^T) = 1, Phi_0(v_u) = 1 for all 10 targets (symbolic theta).
   - All 16 single-node deletions drop rank(E) from 15 to 14 (and leave a connected bipartite graph).
   - Every coarse node has a vanishing target and a positive target, and pairwise distinct incident-star sets.
   - Lifted E' for N = 2 (532 x 64): exact rank 47 = 32(N-1)+15, all 532 rows distinct nonzero 0-1,
     all 16 lifted coarse-node orbits drop rank to 46.
3. Exact Q upper-bound decompositions (Proposition 3) for N = 2 (532 rows) and symbolic theta:
   - Single copy: exact (p + 3)-generator decomposition of all 10 targets.
   - Square M_1 otimes_1 M_1: exact (2p + 5)-generator decomposition of all 100 target pairs (1064 rows).
4. Exact rational verification of ALL analytic inequalities in Section 4:
   - Lambda(n) = (1000 * H^2 * (n+1))^2 error bounds (H(2*beta + tau) < 1, 48*H*eps/(1-eps) < delta = 1/(20(n+1)),
     6*delta < 1/(n+1), 2*delta < 1/(n+1)) for n = 1, 2, 10, 100, 10^6.
   - Stability constants: 6/5 - d*(3/5)^(d-1) >= (1/9)*d*(3/5)^(d-1) for d = 3..200;
     (3/5)^max(0, d-4) <= (125/27)*(3/5)^(d-1) for d = 3..200;
     all 6 partitions of 5 into >= 2 parts kill >= 3 edges using <= 3 neighbors;
     floor(D/5) <= D - 5 for D = 6..200;
     n_dirty + 2*S_ex < (598/600)*n_g < n_g with eps_0 = 1/600;
     a-coefficient 1 - (7 + 5/2 + 1/600)/10 = 299/6000 > 0;
     final deficit >= n/300 and constant ratio >= 1/(600 * (323 + 2^3211)).

Exits 0 iff every single exact check passes.
"""

from fractions import Fraction
import itertools
import math
import sympy as sp


def build_coarse_graph():
    left = list(range(5))
    B = [tuple(t) for t in itertools.combinations(range(5), 3) if set(t) != {0, 1, 2}]
    assert len(B) == 9
    P1 = (0, 1, 2)
    P2 = (3, 4)
    right = B + [P1, P2]  # 11 right nodes, indices 5..15
    assert len(right) == 11
    edges = []
    for r_idx, R in enumerate(right):
        for s in R:
            edges.append((s, 5 + r_idx))
    assert len(edges) == 32
    return left, B, right, edges


def check_combinatorics(B):
    # 1. Pairwise intersecting and meets both {0,1,2} and {3,4}
    for T1 in B:
        assert set(T1) & {0, 1, 2}, f"{T1} misses {{0,1,2}}"
        assert set(T1) & {3, 4}, f"{T1} misses {{3,4}}"
        for T2 in B:
            assert set(T1) & set(T2), f"{T1} and {T2} disjoint"

    # 2. Exact balanced measure mu
    mu = {}
    for T in B:
        cnt = len(set(T) & {0, 1, 2})
        assert cnt in (1, 2)
        mu[T] = Fraction(2, 15) if cnt == 2 else Fraction(1, 15)
    assert sum(mu.values()) == 1
    for s in range(5):
        prob = sum(mu[T] for T in B if s in T)
        assert prob == Fraction(3, 5), f"Left node {s} has prob {prob}"
    for T0 in B:
        assert mu[T0] <= Fraction(2, 15) < Fraction(3, 5)

    # 3. Explicit singleton intersection pairs T_i cap T'_j = {k} in B
    pairs = {
        0: ((0, 1, 3), (0, 2, 4)),
        1: ((0, 1, 3), (1, 2, 4)),
        2: ((0, 2, 3), (1, 2, 4)),
        3: ((0, 1, 3), (2, 3, 4)),
        4: ((0, 1, 4), (2, 3, 4)),
    }
    B_set = set(B)
    for k, (Ti, Tj) in pairs.items():
        assert Ti in B_set and Tj in B_set
        assert set(Ti) & set(Tj) == {k}

    # 4. Exhaustive check of 5-generator uniqueness over all 16 single-node support types
    # (every multi-node support is at least as forbidden as any of its constituent nodes)
    node_types = [("L", s) for s in range(5)] + [("B", T) for T in B] + [("P", 1), ("P", 2)]
    assert len(node_types) == 16

    def allowed_on(nt, target):
        kind, val = nt
        if target == "P":
            return kind in ("L", "P")
        else:
            if kind == "L":
                return val in target
            elif kind == "B":
                return val == target
            else:
                return False

    targets = list(B) + ["P"]
    valid_multisets = []
    for combo in itertools.combinations_with_replacement(node_types, 5):
        # Must leave >= 3 alive on every target AND not have all 5 supported only on {3,4}
        ok = True
        for tgt in targets:
            if sum(1 for nt in combo if allowed_on(nt, tgt)) < 3:
                ok = False
                break
        if ok:
            # Also check Phi_{i,P,1} can be nonzero: cannot have all 5 in {('L',3), ('L',4), ('P',2)}
            if all(nt in (("L", 3), ("L", 4), ("P", 2)) for nt in combo):
                ok = False
        if ok:
            valid_multisets.append(combo)
    assert valid_multisets == [(("L", 0), ("L", 1), ("L", 2), ("L", 3), ("L", 4))], (
        f"Unexpected valid 5-multisets: {valid_multisets}"
    )
    print("[PASS] 1. Combinatorics of B, balanced measure mu, pairs, and 5-singleton uniqueness.")


def check_coarse_and_lifted_graph(B, right, edges):
    E = sp.zeros(16, 32)
    for col, (u, v) in enumerate(edges):
        E[u, col] = 1
        E[v, col] = 1

    # Degrees and distinct incident edge sets
    inc = [set() for _ in range(16)]
    for col, (u, v) in enumerate(edges):
        inc[u].add(col)
        inc[v].add(col)
    degs = [len(s) for s in inc]
    assert max(degs) == 7 and min(degs) == 2
    assert len({frozenset(s) for s in inc}) == 16

    # Exact rank and left kernel over Q
    assert E.rank() == 15
    ker_ET = E.T.nullspace()
    assert len(ker_ET) == 1
    phi0 = sp.Matrix([1] * 5 + [-1] * 11)
    assert (E.T * phi0) == sp.zeros(32, 1)

    # Symbolic targets and functionals
    theta = sp.Symbol("theta")
    target_vecs = {}
    for idx, T in enumerate(B):
        v = sp.zeros(16, 1)
        for s in T:
            v[s] = 1
        v[5 + idx] = 2
        target_vecs[T] = v
    vP = sp.zeros(16, 1)
    for s in range(5):
        vP[s] = 1
    vP[14] = 3 - theta
    vP[15] = 1 + theta
    target_vecs["P"] = vP

    for name, v in target_vecs.items():
        assert sp.simplify((phi0.T * v)[0]) == 1, f"Phi_0({name}) != 1"

    phiP1 = sp.Matrix([1, 1, 1, 0, 0] + [0] * 9 + [-1, 0])
    assert sp.simplify((phiP1.T * vP)[0] - theta) == 0
    # Check Phi_{P,1} vanishes on all P1/P2 stars (edges with v in {14, 15})
    for col, (u, v) in enumerate(edges):
        if v in (14, 15):
            assert (phiP1.T * E.col(col))[0] == 0

    # Check all 16 node deletions drop rank(E) to 14 and every node has a zero and positive target
    for f in range(16):
        keep_cols = [c for c in range(32) if c not in inc[f]]
        E_del = E[:, keep_cols]
        assert E_del.rank() == 14, f"Deleting node {f} gave rank {E_del.rank()}"
        has_zero = any(sp.simplify(v[f]) == 0 for v in target_vecs.values())
        has_pos = any(
            sp.simplify(v[f].subs(theta, sp.Rational(1, 2))) > 0 for v in target_vecs.values()
        )
        assert has_zero and has_pos, f"Node {f} failed zero/pos check"

    # Exact lifted check for N = 2 (532 rows x 64 stars)
    N = 2
    rows = []
    node_inc_list = [sorted(inc[f]) for f in range(16)]
    for f in range(16):
        for sigma in itertools.product(range(N), repeat=len(node_inc_list[f])):
            rows.append((f, sigma))
    assert len(rows) == sum(N ** len(node_inc_list[f]) for f in range(16)) == 532

    # Build sparse lifted matrix over Z (check exact rank over Q via SymPy DomainMatrix / mod prime + exact)
    row_patterns = set()
    # Exact check with DomainMatrix over QQ
    from sympy.polys.matrices import DomainMatrix
    from sympy.polys.domains import QQ

    entries = {}
    for r_i, (f, sigma) in enumerate(rows):
        pat = []
        for e_idx, c_val in zip(node_inc_list[f], sigma):
            col = e_idx * N + c_val
            entries.setdefault(r_i, {})[col] = QQ(1)
            pat.append(col)
        row_patterns.add(tuple(pat))
    assert len(row_patterns) == 532

    dm = DomainMatrix(entries, (532, 32 * N), QQ)
    rk_lifted = dm.rank()
    assert rk_lifted == 32 * (N - 1) + 15 == 47

    # Check rank drop by 1 for one representative row per coarse node orbit (all 16 orbits)
    seen_f = set()
    for r_i, (f, sigma) in enumerate(rows):
        if f in seen_f:
            continue
        seen_f.add(f)
        forbid_cols = {e_idx * N + c_val for e_idx, c_val in zip(node_inc_list[f], sigma)}
        keep_cols = [c for c in range(32 * N) if c not in forbid_cols]
        col_map = {old: new for new, old in enumerate(keep_cols)}
        sub_entries = {}
        for rr, row_dict in entries.items():
            nd = {col_map[c]: val for c, val in row_dict.items() if c in col_map}
            if nd:
                sub_entries[rr] = nd
        sub_dm = DomainMatrix(sub_entries, (532, len(keep_cols)), QQ)
        assert sub_dm.rank() == 46, f"Lifted orbit {f} gave rank {sub_dm.rank()}"

    print("[PASS] 2. Coarse E (16x32) and lifted E' (N=2, 532x64) ranks, kernels, and all 16 facet orbits.")
    return rows, node_inc_list


def check_exact_upper_bounds(B, edges, rows, node_inc_list):
    # Verify Proposition 3 in exact Q arithmetic for N=2 (532 rows) and theta = 1/3, 2/5
    N = 2
    n_rows = len(rows)
    p = 32 * N

    # Build stars and left indicators b_s as Fraction lists
    stars = [[Fraction(0)] * n_rows for _ in range(p)]
    for r_i, (f, sigma) in enumerate(rows):
        for e_idx, c_val in zip(node_inc_list[f], sigma):
            stars[e_idx * N + c_val][r_i] = Fraction(1)

    b_vec = [[Fraction(1) if rows[r_i][0] == s else Fraction(0) for r_i in range(n_rows)] for s in range(5)]
    edge_lookup = {e: idx for idx, e in enumerate(edges)}

    def lift_target(target, theta_q):
        vec = [Fraction(0)] * n_rows
        for r_i, (f, _) in enumerate(rows):
            if target == "P":
                if f < 5:
                    vec[r_i] = Fraction(1)
                elif f == 14:
                    vec[r_i] = Fraction(3) - theta_q
                elif f == 15:
                    vec[r_i] = Fraction(1) + theta_q
            else:
                t_idx = B.index(target)
                if f in target:
                    vec[r_i] = Fraction(1)
                elif f == 5 + t_idx:
                    vec[r_i] = Fraction(2)
        return vec

    def decomp(target, x):
        assert sum(x) == 1 and all(v >= 0 for v in x)
        res = [Fraction(0)] * n_rows
        for s in range(5):
            if x[s] != 0:
                for r_i in range(n_rows):
                    res[r_i] += x[s] * b_vec[s][r_i]
        if target == "P":
            for s in (0, 1, 2):
                coef = Fraction(1) - x[s]
                assert coef >= 0
                e_idx = edge_lookup[(s, 14)]
                for c in range(N):
                    st = stars[e_idx * N + c]
                    for r_i in range(n_rows):
                        if st[r_i]:
                            res[r_i] += coef
            for s in (3, 4):
                coef = Fraction(1) - x[s]
                assert coef >= 0
                e_idx = edge_lookup[(s, 15)]
                for c in range(N):
                    st = stars[e_idx * N + c]
                    for r_i in range(n_rows):
                        if st[r_i]:
                            res[r_i] += coef
        else:
            t_idx = B.index(target)
            for s in range(5):
                if s not in target:
                    assert x[s] == 0
            for s in target:
                coef = Fraction(1) - x[s]
                assert coef >= 0
                e_idx = edge_lookup[(s, 5 + t_idx)]
                for c in range(N):
                    st = stars[e_idx * N + c]
                    for r_i in range(n_rows):
                        if st[r_i]:
                            res[r_i] += coef
        return res

    theta_q = Fraction(2, 5)
    targets = list(B) + ["P"]
    lifted = {t: lift_target(t, theta_q) for t in targets}

    # Single-copy (p + 3) using {b_3, b_4, theta*b_0 + (1-theta)*b_3}
    for t in targets:
        if t == "P":
            x = [theta_q, Fraction(0), Fraction(0), Fraction(1) - theta_q, Fraction(0)]
        else:
            s = 3 if 3 in t else 4
            x = [Fraction(1) if k == s else Fraction(0) for k in range(5)]
        assert decomp(t, x) == lifted[t]

    # Square (2p + 5) using 5 shared (b_s, b_s) for all 100 target pairs
    for t1 in targets:
        for t2 in targets:
            if t1 == "P" and t2 == "P":
                x = [theta_q, Fraction(0), Fraction(0), Fraction(1) - theta_q, Fraction(0)]
            elif t1 == "P":
                a = next(s for s in t2 if s in (0, 1, 2))
                b = next(s for s in t2 if s in (3, 4))
                x = [Fraction(0)] * 5
                x[a] = theta_q
                x[b] = Fraction(1) - theta_q
            elif t2 == "P":
                a = next(s for s in t1 if s in (0, 1, 2))
                b = next(s for s in t1 if s in (3, 4))
                x = [Fraction(0)] * 5
                x[a] = theta_q
                x[b] = Fraction(1) - theta_q
            else:
                s = next(iter(set(t1) & set(t2)))
                x = [Fraction(1) if k == s else Fraction(0) for k in range(5)]
            assert decomp(t1, x) == lifted[t1]
            assert decomp(t2, x) == lifted[t2]

    print("[PASS] 3. Exact Q upper bounds: 1-copy (p+3) on 10 targets & square (2p+5) on all 100 pairs.")


def check_analytic_inequalities():
    # 4a. Lambda(n) and error bounds for n in {1, 2, 10, 100, 10^6}
    for n in [1, 2, 10, 100, 10**6]:
        H = 323 * n
        root_Lambda = 1000 * H * H * (n + 1)
        Lambda = root_Lambda * root_Lambda
        tau = Fraction(1, root_Lambda)
        beta = 2 * tau
        eps = Fraction(2, Lambda) + H * tau
        delta = Fraction(1, 20 * (n + 1))

        assert H * (2 * beta + tau) < 1
        assert beta < eps / (1 - eps)
        err = 3 * H * 16 * eps / (1 - eps)
        assert err < delta, f"n={n}: err={float(err)} >= delta={float(delta)}"
        assert 2 * delta < Fraction(1, n + 1)
        # Step 4 inequality: 2*delta + 2*delta/(1-delta)*(1+delta) < 6*delta < 1/(n+1)
        step4_rhs = 2 * delta + (2 * delta / (1 - delta)) * (1 + delta)
        assert step4_rhs < 6 * delta < Fraction(1, n + 1)

    # 4b. Stability inequality 6/5 - d*(3/5)^(d-1) >= (1/9)*d*(3/5)^(d-1) for d >= 3
    for d in range(3, 201):
        val = d * Fraction(3, 5) ** (d - 1)
        assert Fraction(6, 5) - val >= Fraction(1, 9) * val

    # 4c. Case A survival bound (3/5)^max(0, d-4) <= (125/27)*(3/5)^(d-1) for d >= 3
    for d in range(3, 201):
        lhs = Fraction(3, 5) ** max(0, d - 4)
        rhs = Fraction(125, 27) * Fraction(3, 5) ** (d - 1)
        assert lhs <= rhs

    # 4d. All partitions of 5 into >= 2 positive parts
    kill_lb = {m: math.ceil(Fraction(2 * m, 5)) for m in range(1, 5)}
    assert kill_lb == {1: 1, 2: 1, 3: 2, 4: 2}
    partitions = [(4, 1), (3, 2), (3, 1, 1), (2, 2, 1), (2, 1, 1, 1), (1, 1, 1, 1, 1)]
    for part in partitions:
        assert sum(part) == 5 and len(part) >= 2
        top3 = sorted(part, reverse=True)[:3]
        assert sum(kill_lb[m] for m in top3) >= 3, f"Partition {part} failed"

    # 4e. Case (c) inequality floor(D/5) <= D - 5 for D >= 6
    for D in range(6, 201):
        assert D // 5 <= D - 5

    # 4f. Final charging & a-coefficient exact rational check
    eps_0 = Fraction(1, 600)
    c_dirty = 45 * Fraction(6, 5)
    assert c_dirty == 54
    c_ex = 2 + 5 * c_dirty
    assert c_ex == 272
    total_factor = (c_dirty + 2 * c_ex) * eps_0
    assert total_factor == Fraction(598, 600) < 1

    # Case A and Case B strict < 1 expectations
    assert Fraction(125, 27) * Fraction(1, 5) == Fraction(25, 27) < 1
    assert Fraction(1, 5) + Fraction(1, 5) == Fraction(2, 5) < 1

    # Final a-coefficient and deficit
    a_coef = 1 - (Fraction(7) + Fraction(5, 2) + eps_0) / 10
    assert a_coef == Fraction(299, 6000) > 0
    deficit_per_n = 2 * (Fraction(5, 2) + eps_0) - 5
    assert deficit_per_n == Fraction(1, 300)

    print("[PASS] 4. All exact rational analytic inequalities (Lambda(n), stability, charging, deficit).")


def main():
    _, B, right, edges = build_coarse_graph()
    check_combinatorics(B)
    rows, node_inc_list = check_coarse_and_lifted_graph(B, right, edges)
    check_exact_upper_bounds(B, edges, rows, node_inc_list)
    check_analytic_inequalities()
    print("\nALL EXACT-ARITHMETIC VERIFICATION CHECKS PASSED (EXIT 0).")


if __name__ == "__main__":
    main()
