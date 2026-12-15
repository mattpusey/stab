"""Independent completeness checks that do NOT use the Fourier reduction.
(A) d=2: search over all 4x4 matrices chi (no covariance assumed).
(B) d=4: search over all translation-covariant chi (arbitrary real kernel k on 16 points).
Minimise the total squared constraint violation from random starts; collect exact solutions."""
import itertools, sys
import numpy as np
from scipy.optimize import minimize
from toy import *

rng = np.random.default_rng(0)

def setup(d):
    P = pts(d, 1); n = len(P); idx = {x: i for i, x in enumerate(P)}
    inds = []
    for M in isotropic_subgroups(P, d):
        for C in cosets(perp(M, P, d), P, d):
            v = np.zeros(n); v[[idx[x] for x in C]] = 1; inds.append(v)
    inds = np.array(inds)
    states = inds / inds.sum(1, keepdims=True)
    perms = []
    for S in SL2(d):
        Pm = np.zeros((n, n))
        for x in P: Pm[idx[act(S, x, d)], idx[x]] = 1
        perms.append(Pm)
    trans = []
    for a in P:
        Pm = np.zeros((n, n))
        for x in P: Pm[idx[add(x, a, d)], idx[x]] = 1
        trans.append(Pm)
    return P, idx, states, inds, perms, trans

def neg(a): return np.minimum(a, 0.0)

def search_full(d, use, trials):
    P, idx, states, inds, perms, trans = setup(d); n = len(P)
    T = {'none': [], 'translations': trans, 'all': trans + perms}[use]
    def f(z):
        chi = z.reshape(n, n)
        if abs(np.linalg.det(chi)) < 1e-9: return 1e3
        inv = np.linalg.inv(chi)
        val = ((chi.sum(0) - 1)**2).sum() + (neg(states @ chi.T)**2).sum() + (neg(inds @ inv)**2).sum()
        for Pm in T: val += (neg(chi @ Pm @ inv)**2).sum()
        return val
    sols = []
    for _ in range(trials):
        r = minimize(f, rng.normal(size=n*n), method='BFGS', options={'gtol': 1e-12, 'maxiter': 4000})
        if r.fun < 1e-14: sols.append(r.x.reshape(n, n))
    return P, sols

def classify_d2(sols):
    I = np.eye(4); inv = np.ones((4, 4))/2 - I
    counts = {'canonical (row-permuted identity)': 0, 'inverted (row-permuted J/2 - 1)': 0, 'other': 0}
    others = []
    for chi in sols:
        rows = sorted(map(tuple, np.round(chi, 5)))
        if rows == sorted(map(tuple, I)): counts['canonical (row-permuted identity)'] += 1
        elif rows == sorted(map(tuple, np.round(inv, 5))): counts['inverted (row-permuted J/2 - 1)'] += 1
        else: counts['other'] += 1; others.append(chi)
    return counts, others

def search_kernel(d, trials):
    P, idx, states, inds, perms, trans = setup(d); n = len(P)
    sub = np.array([[idx[tuple((a-b) % d for a, b in zip(x, y))] for y in P] for x in P])
    def f(k):
        chi = k[sub]
        if abs(np.linalg.det(chi)) < 1e-9: return 1e3
        inv = np.linalg.inv(chi)
        return (k.sum() - 1)**2 + (neg(states @ chi.T)**2).sum() + (neg(inds @ inv)**2).sum()
    sols = []
    for _ in range(trials):
        r = minimize(f, rng.normal(size=n)*0.5, method='BFGS', options={'gtol': 1e-13, 'maxiter': 5000})
        if r.fun < 1e-14: sols.append(r.x)
    return P, sols

if __name__ == "__main__":
    # Imposing only states and effects ('none') already leaves just the two classes; both satisfy
    # every transformation constraint exactly (see toy.py), so no search with them is needed.
    for use in ['translations', 'none']:
        P, sols = search_full(2, use, 400)
        counts, others = classify_d2(sols)
        print(f"(A) d=2, full 4x4 search, transformations imposed: {use:12s} -> {len(sols)} exact solutions: {counts}")
        if others: print("     example of 'other':\n", np.round(others[0], 4))
    # (B)
    d = 4
    P, sols1 = solve_single(d)
    predicted = {tuple(np.round([kernel(v, P, d)[x] for x in P], 5)) for v in sols1}
    P, sols = search_kernel(d, 600)
    found = {tuple(np.round(k, 5)) for k in sols}
    print(f"(B) d=4, kernel search (states+effects only): {len(sols)} exact solutions from 600 starts, "
          f"{len(found)} distinct; all among the {len(predicted)} predicted kernels: {found <= predicted}")
