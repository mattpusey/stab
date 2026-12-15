"""Composite systems: diagram preservation forces the product frame chi_1 (x) ... (x) chi_n, i.e.
v(x_1,...,x_n) = v_1(x_1)+...+v_n(x_n) with each v_i a single-system solution.  Which choices of
per-system convention give a valid model of the n-system toy theory?"""
import itertools, sys
import numpy as np
from toy import *

def composite_exact(d, n, choice, v_by_name):
    """Is v = sum_i v_{choice[i]} additive on all commuting pairs of Z_d^{2n}?  (exact)"""
    P1 = pts(d, 1)
    idx = {x: i for i, x in enumerate(P1)}
    N = len(P1)
    # arrays over all points of Z_d^{2n}, encoded as base-N digits of single-system indices
    grids = np.indices([N]*n).reshape(n, -1)               # n x N^n
    coords = np.array(P1)                                   # N x 2
    q = coords[grids, 0]; p = coords[grids, 1]              # n x N^n
    vv = sum(np.array([v_by_name[choice[i]][x] for x in P1])[grids[i]] for i in range(n)) % d
    addtab = np.array([[idx[add(x, y, d)] for y in P1] for x in P1])
    tot = N**n
    for s in range(0, tot, 256):                            # chunks of x
        xs = np.arange(s, min(s+256, tot))
        sy = (q[:, xs][:, :, None]*p[:, None, :] - p[:, xs][:, :, None]*q[:, None, :]).sum(0) % d
        z = np.zeros((len(xs), tot), dtype=np.int64)
        for i in range(n): z = z*N + addtab[grids[i][xs][:, None], grids[i][None, :]]
        # index of x+y in the same encoding (most significant digit first = grids[0])
        defect = (vv[z] - vv[xs][:, None] - vv[None, :]) % d
        if np.any(defect[sy == 0]): return False
    return True

def run(d, ns):
    P1, sols = single(d, verbose=False)
    names = {}
    for c, v, k, chi, r in sols: names['triv' if all(a == 0 for a in c) else 'inv'] = (v, chi)
    v_by_name = {a: b[0] for a, b in names.items()}
    for n in ns:
        res = {ch: composite_exact(d, n, ch, v_by_name) for ch in itertools.product(sorted(names), repeat=n)}
        ok = [''.join(c[0] for c in ch) for ch, good in res.items() if good]
        print(f"d={d}, n={n}: per-system conventions (t=canonical, i=inverted) that are additive on "
              f"commuting pairs: {ok}  (of {len(res)})")
    return names

def direct_two(d, names):
    """Direct numerical check for n=2: product frames on all pure states/effects and on
    symplectic generators (local S, T on each system, the SUM gate, the swap)."""
    P = pts(d, 2); n = len(P); idx = {x: i for i, x in enumerate(P)}
    lag = [M for M in isotropic_subgroups(P, d) if len(M) == d**2]
    print(f"   d={d}, n=2: {len(lag)} Lagrangian subgroups, {len(lag)*d*d} pure states")
    inds = []
    for M in lag:
        for C in cosets(M, P, d):
            v = np.zeros(n); v[[idx[x] for x in C]] = 1; inds.append(v)
    inds = np.array(inds)
    def perm(f):
        Pm = np.zeros((n, n))
        for x in P: Pm[idx[f(x)], idx[x]] = 1
        return Pm
    gens = {
      'S1': lambda x: ((-x[1]) % d, x[0], x[2], x[3]), 'T1': lambda x: ((x[0]+x[1]) % d, x[1], x[2], x[3]),
      'S2': lambda x: (x[0], x[1], (-x[3]) % d, x[2]), 'T2': lambda x: (x[0], x[1], (x[2]+x[3]) % d, x[3]),
      'SUM': lambda x: (x[0], (x[1]-x[3]) % d, (x[2]+x[0]) % d, x[3]), 'SWAP': lambda x: (x[2], x[3], x[0], x[1]),
    }
    for f in gens.values():                                  # sanity: generators are symplectic
        assert all(symp(f(x), f(y), d) == symp(x, y, d) for x in P[:40] for y in P[:40])
    for a, b in itertools.product(sorted(names), repeat=2):
        chi = np.kron(names[a][1], names[b][1]); inv = np.linalg.inv(chi)
        smin = (inds @ chi.T / d**2).min(); emin = (inds @ inv).min()
        tmin = min((chi @ perm(f) @ inv).min() for f in gens.values())
        print(f"   {a} (x) {b}: min over states {smin:+.2e}, effects {emin:+.2e}, symplectic gens {tmin:+.2e}")

if __name__ == "__main__":
    names2 = run(2, [2, 3, 4]); direct_two(2, names2)
    names4 = run(4, [2]); direct_two(4, names4)
