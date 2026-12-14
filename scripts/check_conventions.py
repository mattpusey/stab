"""Numerical sanity check (small d) of the conventions and identities stated in Stab/Weyl.lean and
Stab/Gross.lean: Weyl operator algebra, the Hadamard gate, and the properties of Gross's phase
point operators, including nonnegativity on Weyl spectral projectors and Lueders updates.
Every printed entry should be True. Run with: python3 scripts/check_conventions.py"""
import numpy as np, itertools, sys
def setup(d):
    w = np.exp(2j*np.pi/d)
    X = np.zeros((d,d),complex); Z = np.zeros((d,d),complex); H = np.zeros((d,d),complex)
    for x in range(d):
        X[(x+1)%d, x] = 1; Z[x,x] = w**x
        for k in range(d): H[k,x] = w**(x*k)/np.sqrt(d)
    mp = np.linalg.matrix_power
    W = {(p,q): mp(Z,p)@mp(X,q) for p in range(d) for q in range(d)}
    return w,X,Z,H,W
dag = lambda M: M.conj().T
ok = lambda A,B: np.allclose(A,B,atol=1e-9)
for d in [1,2,3,4,5,6,9]:
    w,X,Z,H,W = setup(d)
    V = list(W)
    r = []
    # entries: W_{p,q}|x> = w^{p(x+q)}|x+q>
    r.append(all(ok(W[p,q][(x+q)%d,x], w**(p*(x+q))) for p,q in V for x in range(d)))
    # product & adjoint
    r.append(all(ok(W[a]@W[b], w**(-b[0]*a[1])*W[(a[0]+b[0])%d,(a[1]+b[1])%d]) for a in V for b in V))
    r.append(all(ok(dag(W[p,q]), w**(-p*q)*W[(-p)%d,(-q)%d]) for p,q in V))
    # conj: W_a W_b W_a^† = w^{[a,b]} W_b, [a,b]=p q' - q p'
    r.append(all(ok(W[a]@W[b]@dag(W[a]), w**(a[0]*b[1]-a[1]*b[0])*W[b]) for a in V for b in V))
    # orthonormality
    r.append(all(ok(np.trace(W[a]@dag(W[b]))/d, 1 if a==b else 0) for a in V for b in V))
    # Hadamard
    r.append(ok(H@dag(H), np.eye(d)) and ok(H@X@dag(H), Z) and ok(H@Z@dag(H), dag(X)))
    r.append(all(ok(H@dag(W[p,q])@dag(H), w**(-p*q)*dag(W[q,(-p)%d])) for p,q in V))
    r.append(all(ok(H@W[p,q]@dag(H), w**(p*q)*W[q,(-p)%d]) for p,q in V))
    # W^d = 1 (odd), W^{2d} = 1
    mp = np.linalg.matrix_power
    r.append(all(ok(mp(W[a],2*d), np.eye(d)) for a in V) and (d%2==0 or all(ok(mp(W[a],d), np.eye(d)) for a in V)))
    print(d, "weyl", r)
    if d % 2 == 1:
        inv2 = (d+1)//2
        WG = {(p,q): w**(-inv2*p*q)*W[p,q] for p,q in V}
        A = {a: sum(w**(-(a[0]*b[1]-a[1]*b[0]))*dag(WG[b]) for b in V)/d for a in V}
        g = []
        g.append(all(ok(A[a], dag(A[a])) and ok(np.trace(A[a]),1) for a in V))
        g.append(all(ok(np.trace(A[a]@A[b]), d if a==b else 0) for a in V for b in V))
        g.append(all(ok(W[b]@A[a]@dag(W[b]), A[(a[0]+b[0])%d,(a[1]+b[1])%d]) for a in V for b in V))
        g.append(all(ok(H@A[p,q]@dag(H), A[q,(-p)%d]) for p,q in V))
        g.append(all(ok(np.trace(A[p,q]@dag(X)), w**p) and ok(np.trace(A[p,q]@Z), w**q) for p,q in V))
        g.append(all(ok(np.trace(A[0,0]@W[p,q]), w**(inv2*p*q)) for p,q in V))
        g.append(ok(sum(A.values())/d, np.eye(d)))
        # nonnegativity on Weyl eigenprojectors & Luders maps
        neg = 0
        for a in V:
            ev, vec = np.linalg.eig(W[a])
            for c in set(np.round(ev,6)):
                idx = [i for i in range(d) if abs(ev[i]-c)<1e-5]
                Q,_ = np.linalg.qr(vec[:,idx]); P = Q@dag(Q)
                assert ok(W[a]@P, c*P)
                for l in V:
                    if np.trace(A[l]@P).real < -1e-9: neg += 1
                    for l2 in V:
                        if (np.trace(A[l2]@P@A[l]@P)/d).real < -1e-9: neg += 1
        g.append(neg == 0)
        print(d, "gross", g)
