"""Brute-force search for noncontextual models (nonnegative, diagram-preserving frame
representations = simplex embeddings) of Spekkens' epistemically restricted toy theory on
phase space Z_d^{2n}.

Toy theory (canonical model = phase space itself):
  states   : uniform distributions on cosets of M^perp, M an isotropic subgroup
             (pure states: M Lagrangian, M = M^perp)
  effects  : indicator functions of the same cosets
  reversible transformations: symplectic affine maps x -> S x + a
  updates  : measure M, outcome coset C of M^perp:  s -> U_M (1_C . s), U_M = average over
             translations by M

A candidate model is an invertible chi with: chi s >= 0, e chi^{-1} >= 0, chi T chi^{-1} >= 0.

Reduction used for the exact enumeration (checked numerically below, independently):
  translations are reversible, hence permutations of the new sample space, which is then a
  regular Z_d^{2n}-set; so chi is convolution with a kernel k.  States+effects nonnegative
  <=> Fourier transform khat(m) = omega^{v(m)} with v : phase space -> Z_d additive on every
  pair of commuting points ([x,y]=0).  Relabellings of the sample space <=> v linear.
  A symplectic S is represented nonnegatively <=> v o S^{-1} - v is linear.
"""
import itertools, sys
import numpy as np

def pts(d, n): return list(itertools.product(range(d), repeat=2*n))
def symp(x, y, d):
    return sum(x[2*i]*y[2*i+1] - x[2*i+1]*y[2*i] for i in range(len(x)//2)) % d
def add(x, y, d): return tuple((a+b) % d for a, b in zip(x, y))
def smul(t, x, d): return tuple((t*a) % d for a in x)
def order(x, d):
    k = 1; y = x
    while any(y): y = add(y, x, d); k += 1
    return k

# ---------- exact enumeration of v : Z_d^2 -> Z_d additive on commuting pairs ----------
def solve_single(d):
    P = pts(d, 1)
    gens = []; seen = set()
    for x in P:                      # one generator per cyclic subgroup of order d
        if order(x, d) == d and x not in seen:
            gens.append(x)
            for u in range(d):
                if np.gcd(u, d) == 1: seen.add(smul(u, x, d))
    comm = [(x, y) for x in P for y in P if symp(x, y, d) == 0]
    sols = []
    def rec(i, v):
        if i == len(gens):
            if len(v) == len(P): sols.append(dict(v))
            return
        g = gens[i]
        for c in range(d):
            w = dict(v); ok = True
            for t in range(d):
                x = smul(t, g, d); val = (t*c) % d
                if w.get(x, val) != val: ok = False; break
                w[x] = val
            if not ok: continue
            for (x, y) in comm:
                z = add(x, y, d)
                if x in w and y in w and z in w and (w[x]+w[y]-w[z]) % d: ok = False; break
            if ok: rec(i+1, w)
    rec(0, {})
    return P, sols

def linear_fns(d, P): return [{x: (a*x[0]+b*x[1]) % d for x in P} for a in range(d) for b in range(d)]
def canon(v, lins, P, d): return min(tuple((v[x]-l[x]) % d for x in P) for l in lins)
def is_linear(w, P, d): return all((w[add(x, y, d)]-w[x]-w[y]) % d == 0 for x in P for y in P)
def SL2(d):
    return [(a, b, c, e) for a in range(d) for b in range(d) for c in range(d) for e in range(d)
            if (a*e-b*c) % d == 1]
def act(S, x, d): a, b, c, e = S; return ((a*x[0]+b*x[1]) % d, (c*x[0]+e*x[1]) % d)
def covariant(v, P, d, mats):
    return all(is_linear({x: (v[act(S, x, d)]-v[x]) % d for x in P}, P, d) for S in mats)

# ---------- direct numerical verification of a candidate ----------
def kernel(v, P, d):
    w = np.exp(2j*np.pi/d)
    k = {x: sum(w**(v[m]-symp(m, x, d)) for m in P)/len(P) for x in P}
    assert max(abs(c.imag) for c in k.values()) < 1e-9
    return {x: c.real for x, c in k.items()}
def chi_matrix(k, P, d):
    idx = {x: i for i, x in enumerate(P)}
    M = np.zeros((len(P), len(P)))
    for x in P:
        for y in P: M[idx[x], idx[y]] = k[tuple((a-b) % d for a, b in zip(x, y))]
    return M
def isotropic_subgroups(P, d):
    zero = tuple([0]*len(P[0])); found = {frozenset([zero])}; frontier = [frozenset([zero])]
    while frontier:
        new = []
        for M in frontier:
            for x in P:
                if x in M or any(symp(x, m, d) for m in M): continue
                G = set(M)
                while True:
                    G2 = {add(g, smul(t, x, d), d) for g in G for t in range(d)}
                    if G2 == G: break
                    G = G2
                G = frozenset(G)
                if G not in found: found.add(G); new.append(G)
        frontier = new
    return found
def perp(M, P, d): return frozenset(x for x in P if all(symp(x, m, d) == 0 for m in M))
def cosets(K, P, d):
    out = []; seen = set()
    for x in P:
        if x in seen: continue
        C = frozenset(add(x, m, d) for m in K); out.append(C); seen |= C
    return out
def verify(chi, P, d, mats=None, tol=1e-9, updates=True):
    """Return dict of minimal entries over states / effects / transformations / updates."""
    n = len(P); idx = {x: i for i, x in enumerate(P)}
    inv = np.linalg.inv(chi); res = {}
    iso = isotropic_subgroups(P, d)
    smin = emin = umin = 0.0
    for M in iso:
        K = perp(M, P, d)
        for C in cosets(K, P, d):
            ind = np.zeros(n); ind[[idx[x] for x in C]] = 1
            smin = min(smin, (chi @ (ind/len(C))).min()); emin = min(emin, (ind @ inv).min())
            if updates:
                U = np.zeros((n, n))
                for m in M:
                    for x in P: U[idx[add(x, m, d)], idx[x]] += 1/len(M)
                umin = min(umin, (chi @ U @ np.diag(ind) @ inv).min())
    res['states'] = smin; res['effects'] = emin; res['updates'] = umin
    tmin = 0.0
    if mats is not None:
        for S in mats:
            Pm = np.zeros((n, n))
            for x in P: Pm[idx[act(S, x, d)], idx[x]] = 1
            tmin = min(tmin, (chi @ Pm @ inv).min())
        for a in P:
            Pm = np.zeros((n, n))
            for x in P: Pm[idx[add(x, a, d)], idx[x]] = 1
            tmin = min(tmin, (chi @ Pm @ inv).min())
    res['transformations'] = tmin
    return res

def single(d, verbose=True):
    P, sols = solve_single(d); lins = linear_fns(d, P); mats = SL2(d)
    classes = {}
    for v in sols: classes.setdefault(canon(v, lins, P, d), v)
    cov = {c: v for c, v in classes.items() if covariant(v, P, d, [(0, d-1, 1, 0), (1, 1, 0, 1)])}
    print(f"d={d}: |v additive on commuting pairs| = {len(sols)}, "
          f"classes mod relabelling = {len(classes)}, of which symplectic-covariant = {len(cov)}")
    out = []
    for c, v in cov.items():
        k = kernel(v, P, d); chi = chi_matrix(k, P, d)
        r = verify(chi, P, d, mats)
        triv = all(val == 0 for val in c)
        supp = {x: round(val, 4) for x, val in k.items() if abs(val) > 1e-9}
        if verbose:
            print(f"   class {'TRIVIAL (canonical model)' if triv else 'NONTRIVIAL'}: "
                  f"v values {sorted(set(c))}, kernel support {supp}")
            print(f"      min entries: " + ", ".join(f"{a}={b:+.1e}" for a, b in r.items()))
        out.append((c, v, k, chi, r))
    # non-covariant classes: confirm they fail on some symplectic map but pass states/effects
    bad = [v for c, v in classes.items() if c not in cov]
    if bad:
        r = verify(chi_matrix(kernel(bad[0], P, d), P, d), P, d, mats, updates=False)
        print(f"   e.g. one of the {len(bad)} non-covariant classes: min entries "
              + ", ".join(f"{a}={b:+.1e}" for a, b in r.items()))
    return P, out

if __name__ == "__main__":
    ds = [int(a) for a in sys.argv[1:]] or [2, 3, 4, 5]
    for d in ds: single(d)
