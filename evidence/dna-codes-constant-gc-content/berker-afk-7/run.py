"""A rank obstruction for 29 reverse-complement pairs at (16,12,8).
The restricted maximum (centered rank at most 45) is 28.
The unrestricted interval is unchanged: [28,29].
See README.md. Sections have local namespaces to keep notations independent.
"""
import json
import sys
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb
from types import SimpleNamespace


def check(test):
    if not test:
        raise ArithmeticError("failed exact certificate")


def bounds():
    # Upper bound: all 15- and 16-row shortened histograms.
    for m, expected in [(15,(3,4,4,4)), (16,(4,4,4,4))]:
        costs = {h:sum(comb(x,2) for x in h)
                 for h in combinations_with_replacement(range(m+1),4) if sum(h)==m}
        best=min(costs.values())
        check(15*best==3*comb(m,2))
        check([h for h in costs if costs[h]==best]==[expected])
    check(15*8 not in (16*7,16*8))
    check(32*4 > 60*2)

    # Lower bound: redisplay and verify the seeds of mrcoven94-160 (PR #1015).
    alphabet = "ATCG"
    seed = ("GGACCGATTCCTCTAA", "GCTCTAGGATGGTCAA", "CAACTTTCGCTGGACA")
    rows = {"AAAAAAAATTTTTTTT"}
    for word in seed:
        for generator in (word, word[::-1]):
            rows |= {"".join(alphabet[alphabet.index(x) ^ alphabet.index(y)]
                             for x, y in zip(r, generator)) for r in rows}
    def rc(w):
        return w[::-1].translate(str.maketrans("ACGT","TGCA"))
    def dist(a,b):
        return sum(x!=y for x,y in zip(a,b))
    reps = sorted(w for w in rows if w<rc(w) and sum(x in "GC" for x in w)==8)
    closure = set(reps) | {rc(w) for w in reps}
    check(len(reps)==28 and len(closure)==56)
    check(all(len(w)==16 and set(w)<=set(alphabet) and sum(x in "GC" for x in w)==8
              for w in closure))
    check(Counter(dist(x,y) for x,y in combinations(closure,2)) == {12:1456,16:84})
    blocks = {frozenset(y for y in closure if x==y or dist(x,y)==16) for x in closure}
    check(len(blocks)==14 and all(len(g)==4 for g in blocks))
    check(all(dist(x,y)==16 for g in blocks for x,y in combinations(g,2)))
    print("PR #1015: 28 RC pairs, centered rank 14 times 3 = 42")
    return {"table":"GCRC","n":16,"d":12,"w":8,"words":reps}


# Section thirteen
def make_thirteen():
    """No thirteen distance-16 cliques in a free GCRC(16,12,8) closure of 58.

    All 512 labeled invariant graphs on the final six rows; exact arithmetic.
    Use Python 3.12, standard library only. See thirteen.md.
    """
    from collections import Counter
    from fractions import Fraction
    from itertools import combinations, product
    from math import lcm


    def inverse_if_pd(A):
        n = len(A)
        R = [list(map(Fraction, row)) + [Fraction(i == j) for j in range(n)]
             for i, row in enumerate(A)]
        for i in range(n):
            if R[i][i] <= 0:
                return
            R[i] = [x/R[i][i] for x in R[i]]
            for j in range(n):
                if j != i:
                    R[j] = [x-R[j][i]*y for x, y in zip(R[j], R[i])]
        return [q[n:] for q in R]


    def star(e):
        return tuple(sorted(x ^ 1 for x in e))


    def partitions(G, V):
        # Partition into singletons or matched pairs.
        if not V:
            yield ()
            return
        x, *rest = V
        for Q in partitions(G, rest):
            yield ((x,),) + Q
        for k, y in enumerate(rest):
            if (x, y) in G:
                for Q in partitions(G, rest[:k] + rest[k+1:]):
                    yield ((x, y),) + Q


    def mirror_tables(col):
        # Positions 0,1 belong to one class and 2,3 to the other.
        M = [[4 - (j == (i ^ 1)) for i in range(4)] for j in range(4)]
        deficient = [i for i, s in enumerate(col) if len(s) != 2]
        if len(deficient) == 1:
            i, = deficient
            M[i][i] = 2
            yield M
        else:
            i, j = deficient
            total = 3 + M[i][j]
            for v in (0, 2, 4, 6):
                M[i][i] = M[j][j] = v
                M[i][j] = M[j][i] = total-v
                yield M


    def rank_at_most_one_psd(M):
        if any(row[i] < 0 for i, row in enumerate(M)):
            return False
        p = max(range(4), key=lambda i: M[i][i])
        if not M[p][p]:
            return not any(x for row in M for x in row)
        return all(M[i][j]*M[p][p] == M[i][p]*M[p][j]
                   for i in range(4) for j in range(4))


    def viable(G, D, V):
        scale = lcm(*(v.denominator for row in D for v in row))
        D = [[int(scale*x) for x in row] for row in D]
        d = {e: [4*(x in e)-1 for x in V] for e in [(), *((x,) for x in V), *G]}
        P = {(e, f): sum(u*r*v for u, row in zip(d[e], D) for r, v in zip(row, d[f]))
             for e in d for f in d}
        for groups in partitions(G, V):
            if len(groups) > 4:
                continue
            groups += ((),)*(4-len(groups))
            for k in (1, 2, 3):
                # All three choices of the pairing of classes.
                col = (groups[0], groups[k]) + tuple(groups[j] for j in (1, 2, 3) if j != k)
                b = (1, 1, -1, -1)
                U = [[scale*(12*(i == j)-3-b[i]*b[j])-P[e, f]
                      for j, f in enumerate(col)] for i, e in enumerate(col)]
                L = [[len(set(e) & set(star(f))) for f in col] for e in col]
                for M in mirror_tables(col):
                    if any(M[i][j] < L[i][j] for i in range(4) for j in range(4)):
                        continue
                    R = [[scale*(13-4*(M[i][j]-L[i][j])-b[i]*b[j])-P[e, star(f)]
                          for j, f in enumerate(col)] for i, e in enumerate(col)]
                    if all(rank_at_most_one_psd([[x+s*y for x, y in zip(u, v)]
                                                 for u, v in zip(U, R)]) for s in (-1, 1)):
                        yield col
                        break


    def check():
        V = tuple(range(6))
        edges = list(combinations(V, 2))
        reps = [e for e in edges if e <= star(e)]
        counts = Counter()
        for z in product((0, 1), repeat=len(reps)):
            counts["graphs"] += 1
            G = {a for e, y in zip(reps, z) if y for a in (e, star(e))}
            if not 8 <= len(G) <= 12:
                continue
            counts["edge count"] += 1
            D = inverse_if_pd([[3 if i == j else -int(tuple(sorted((i, j))) not in G)
                                for j in V] for i in V])
            if D is None:
                continue
            counts["positive definite"] += 1
            seen = {e for col in viable(G, D, V) for e in col if len(e) == 2}
            if seen:
                counts["at least one table"] += 1
            if G <= seen | {star(e) for e in seen}:
                counts["survivors"] += 1
        print(dict(counts), "survivors:", counts["survivors"])
        if counts["graphs"] != 512 or counts["survivors"]:
            raise ArithmeticError("failed six-row exclusion")
    return SimpleNamespace(check=check)


thirteen=make_thirteen()


# Section residual8
def make_residual8():
    """Classify eight-row, RC-invariant singular weighted graphs; 12 K4s and a residual pair."""
    from itertools import combinations,permutations,product
    from collections import Counter

    def canon(X):
        return tuple(sorted(X))
    def graphs():
        # First choose edge sums between RC orbits, then split each into parallel and crossing.
        edges=list(combinations(range(4),2))
        weights={i:[(a,i-a) for a in range(5) if 0<=i-a<=4] for i in range(9)}
        for D in product((0,2,4),repeat=4):
            if D!=canon(D):continue
            syms=[p for p in permutations(range(4)) if tuple(D[x] for x in p)==D]
            for a,b in product(range(9),repeat=2):
                c=12-D[0]-a-b
                # d = ((12-D1-a)+(12-D2-b)-(12-D3-c))/2
                d=(12-D[1]-D[2]+D[3]-a-b+c)//2
                e=12-D[1]-a-d
                f=12-D[2]-b-d
                off=(a,b,c,d,e,f)
                if min(off)<0 or max(off)>8:continue
                A={ij:x for ij,x in zip(edges,off)}
                if any(tuple(A[canon((p[i],p[j]))] for i,j in edges)<off for p in syms):continue
                stab=[p for p in syms if tuple(A[canon((p[i],p[j]))] for i,j in edges)==off]
                if any(sum(A[t]==0 for t in edges if i in t)+sum(A[t]<=4 for t in edges if i in t)+(D[i]==0)<2 for i in range(4)):continue
                for Y in product(*(weights[i] for i in off)):
                    if Y[0][0]>Y[0][1] or Y[1][0]>Y[1][1] or Y[2][0]>Y[2][1]:continue
                    if any(sum(Y[k].count(0) for k,t in enumerate(edges) if i in t)+(D[i]==0)<2 for i in range(4)):continue
                    W=[[0]*8 for j in range(8)]
                    for i in range(4):W[2*i][2*i+1]=W[2*i+1][2*i]=D[i]
                    for ((i,j),(u,v)) in zip(edges,Y):
                        for z,t in product((0,1),repeat=2):
                            W[2*i+z][2*j+t]=W[2*j+t][2*i+z]=u if z==t else v
                    L={0}
                    for _ in range(7):
                        L.update(j for i in tuple(L) for j,w in enumerate(W[i]) if w)
                    if len(L)!=8:continue
                    code=tuple(s[0] for s in Y)
                    if any(tuple(W[2*p[i]+r[i]][2*p[j]+r[j]] for i,j in edges)<code for p in stab for r in product((0,1),repeat=4) if r[0]==0):continue
                    assert all(sum(row)==12 for row in W)
                    yield W

    def det(M):
        if len(M)==1:return M[0][0]
        if len(M)==2:return M[0][0]*M[1][1]-M[1][0]*M[0][1]
        return sum((-1)**j*c*det([z[:j]+z[j+1:] for z in M[1:]]) for j,c in enumerate(M[0]))

    def inverse(M):
        n=len(M)
        den=det(M)
        assert den>0
        return den,[[(-1)**(i+j)*det([row[:i]+row[i+1:] for row in M[:j]+M[j+1:]]) for j in range(n)] for i in range(n)]

    def data(W):
        # twice the sum/difference part of the letter projection P
        plus=[[12*(i==j)+1-W[2*i][2*j]-W[2*i][2*j+1] for j in range(4)] for i in range(4)]
        minus=[[12*(i==j)-W[2*i][2*j]+W[2*i][2*j+1] for j in range(4)] for i in range(4)]
        return (inverse(plus),inverse(minus))

    def row(e,s):
        return [4*((i in e)+s*((i+1) in e))-1-s for i in range(0,8,2)]
    def diag(W):
        (a,P),(b,Q)=data(W)
        out={}
        for e in combinations(range(8),2):
            i,j=e
            if W[i][j]==4:continue
            x,y=row(e,1),row(e,-1)
            pl=4*sum(z*sum(t*h for t,h in zip(x,r)) for z,r in zip(x,P))
            mi=4*sum(z*sum(t*h for t,h in zip(y,r)) for z,r in zip(y,Q))
            overlap=8*(i^1==j)
            options={}
            for t in ([0,2,4,6] if W[i][j]==0 else [2,4,6]):
                A=(8 if t==0 else 10)
                B=overlap+(-4 if t==0 else (10-4*t))
                X,Y=(A+B)*a-pl,(A-B)*b-mi
                if X>=0 and Y>=0:
                    options[t]=(X,Y)
            if not options:return
            out[e]=options
        return out

    def lowrank(M,r):
        # PSD and rank<=r via Schur complement.
        while True:
            if any(row[i]<0 for i,row in enumerate(M)):return False
            k=next((i for i,row in enumerate(M) if row[i]),None)
            if k is None:return not any(x for line in M for x in line)
            if not r:return False
            M=[[M[k][k]*x-M[k][i]*M[k][j] for j,x in enumerate(line)] for i,line in enumerate(M)]
            r-=1

    def match(V):
        if not V:
            yield ()
            return
        for j in range(1,len(V)):
            for Q in match(V[1:j]+V[j+1:]):
                yield ((V[0],V[j]),)+Q

    def tables(W,d):
        (a,P),(b,Q)=data(W)
        rows={(e,s):row(e,s) for e in d for s in [1,-1]}
        def bil(x,A,y):
            return 4*sum(z*sum(t*h for t,h in zip(y,r)) for z,r in zip(x,A))
        pl={(e,f):bil(rows[e,1],P,rows[f,1]) for e in d for f in d}
        mi={(e,f):bil(rows[e,-1],Q,rows[f,-1]) for e in d for f in d}
        for Z in match(tuple(range(8))):
            if not all(e in d for e in Z):continue
            for F in combinations(Z,2):
                if any(0 not in d[e] for e in F):continue
                E=F+tuple(t for t in Z if t not in F)
                for t in (2,4,6):
                    if any(t not in d[e] for e in E[2:]):continue
                    for B in ((1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1)):
                        Ap,Am=[],[]
                        for i,e in enumerate(E):
                            rp,rm=[],[]
                            for j,f in enumerate(E):
                                full=(i<2)+(j<2)
                                # The leftover RC pair occupies labels 0 and 1.
                                pair=(3 if i==j and i<2 else (1 if full==0 else -1))
                                pm=(3 if i+j==1 else (1 if full==0 else -1))
                                q=(16*(i==j)-4-B[i]*B[j]-pair)
                                n=4 if i==j else 4-(B[i]==B[j])
                                if not full:
                                    n=t if i==j else 7-(B[i]==B[j])-t
                                overlap=sum((z^1) in e for z in f)+(i+j==1)
                                r=12-B[i]*B[j]-4*(n-overlap)-pm
                                rp.append((q+r)*a-pl[e,f])
                                rm.append((q-r)*b-mi[e,f])
                            Ap.append(rp)
                            Am.append(rm)
                        if lowrank(Ap,1) and lowrank(Am,1):
                            yield 6,E,t,B,Ap,Am
                        if t==2 and lowrank(Am,0) and lowrank(Ap,2):
                            yield 5,E,t,B,Ap,Am

    def cover(W,p,ok):
        # Eight mirror pairs, including agreement with first leftover and total self matches.
        X=[e for e in combinations(range(8),2) if W[e[0]][e[1]]!=4]
        req=tuple(4-W[i][j] for i,j in X)+(4,)*8+(8,8, (224-32*(6-p)-2*sum(W[i][i+1] for i in range(0,8,2)))//4-48)
        cover={}
        for g in ok:
            _,E,t,B,Ap,Am=g
            c=Counter(E)
            c.update(tuple(sorted(x^1 for x in e)) for e in E)
            for i in [0,1]:
                z=Counter(E[i])
                z.update(x^1 for x in E[1-i])
                r=tuple(c[e] for e in X)+tuple(z[j] for j in range(8))+(1,1,t-2)
                cover.setdefault(r,[]).append((g,i))
        opts=list(cover)
        targets=[[j for j,r in enumerate(opts) if r[k]] for k in range(len(req))]
        def rec(R,L):
            if not any(R):yield L;return
            if R[-3]==0:return
            S=min(([j for j in targets[k] if all(x<=y for x,y in zip(opts[j],R))] for k,h in enumerate(R) if h),key=len)
            for j in S:
                yield from rec(tuple(y-x for x,y in zip(opts[j],R)),L+[j])
        if req[-1]<0:return
        yield from rec(req,[])

    def compat(W,p,ok):
        (a,P),(b,Q)=data(W)
        def bil(x,A,y):
            return 4*sum(z*sum(t*h for t,h in zip(y,r)) for z,r in zip(x,A))
        def check(g,h):
            _,E,t,B,Ap,Am=g
            _,F,u,C,Bp,Bm=h
            # relative GC and leftover label orientation
            poss=set(product([-1,1],repeat=2))
            for i,e in enumerate(E):
                for j,f in enumerate(F):
                    if i>=2 and j>=2:continue
                    q0=len(set(e)&set(f))
                    r0=len(set(e)&{x^1 for x in f})
                    pl=bil(row(e,1),P,row(f,1))
                    mi=bil(row(e,-1),Q,row(f,-1))
                    for w,z in list(poss):
                        u=w*B[i]*C[j]
                        full=(i<2 and j<2)
                        al=full and z*(-1)**(i+j)==1
                        ar=full and not al
                        # two possible joint counts if same class, forced 4 otherwise.
                        q=12-u+4*(q0+al)-(3 if al else -1)
                        r=12-u+4*(r0+ar)-(3 if ar else -1)
                        values=(3,4) if u==1 else (4,)
                        def valid(n,m):
                            pp=(a*(q+r-4*(n+m))-pl)**2
                            mm=(b*(q-r-4*(n-m))-mi)**2
                            return (pp==Ap[i][i]*Bp[j][j] if p==6 else pp<=Ap[i][i]*Bp[j][j]) and mm==Am[i][i]*Bm[j][j]
                        if not any(valid(n,m) for n,m in product(values,repeat=2)):
                            poss.remove((w,z))
                    if not poss:return False
            return True
        bad=set()
        mat={}
        for i,g in enumerate(ok):
            for j,h in enumerate(ok[:i+1]):
                mat[i,j]=mat[j,i]=check(g,h)
        for _ in range(len(ok)):
            for i,g in enumerate(ok):
                if i in bad:continue
                viable=[h for j,h in enumerate(ok) if j not in bad and mat[i,j]]
                need=Counter((a,b) for a,b in combinations(range(8),2) for _ in range(4-W[a][b]))
                for e in g[1]:
                    need[e]-=1
                    need[tuple(sorted(x^1 for x in e))]-=1
                if any(v>0 and not any(e in h[1] or tuple(sorted(x^1 for x in e)) in h[1] for h in viable) for e,v in need.items()):
                    bad.add(i)
        return [g for i,g in enumerate(ok) if i not in bad]

    def stats():
        C=Counter()
        survivors=[]
        for W in graphs():
            C["all"]+=1
            d=diag(W)
            if not d:continue
            C["diag"]+=1
            if any(sum(0 in q for e,q in d.items() if x in e)<2 for x in range(8)):continue
            C["passed"]+=1
            good=list(tables(W,d))
            if not good:continue
            C["tables"]+=1
            for p in [5,6]:
                ok=[g for g in good if g[0]==p]
                if not ok:continue
                if not any(g[2]==2 for g in ok):continue
                if any(not any(e in g[1] or tuple(sorted(x^1 for x in e)) in g[1] for g in ok) for e in d):continue
                C["all occur"]+=1
                win=next(cover(W,p,ok),None)
                if win:
                    C["cover"]+=1
                    live=compat(W,p,ok)
                    print("After compat",len(ok),len(live),p)
                    if live and next(cover(W,p,live),None):
                        C["live"]+=1
                        print("Passing graph with p =",p,"and tables",len(live))
                        survivors.append((W,p,live))
        print(C)
        return survivors
    return SimpleNamespace(inverse=inverse, lowrank=lowrank, stats=stats, data=data)


residual8=make_residual8()


# Section ten
def make_ten():
    """Ten-word singular component and 12 complete four-blocks."""
    from itertools import product,combinations,permutations
    from collections import Counter
    inverse, lowrank = residual8.inverse, residual8.lowrank

    V=tuple(range(8))
    E=tuple(combinations(V,2))
    def star(t):
        return tuple(sorted(i^1 for i in t))
    def edges(t):
        return set(combinations(t,2))

    def graphs():
        orbits=[{e,star(e)} for e in E if e<=star(e)]
        syms=[tuple(i*2+((x%2)^y[i]) for x in V for i in (p[x//2],))
              for p in permutations(range(4)) for y in product(range(2),repeat=4)]
        for k in (2,3,4):
            for o in combinations(orbits,k):
                B=set.union(*o)
                if len(B)!=4:continue
                key=sorted(B)
                def image(s):
                    return sorted(tuple(sorted((s[x],s[y]))) for x,y in B)
                if any(image(s)<key for s in syms):continue
                stab=[s for s in syms if image(s)==key]
                a=[2+2*sum(i in e for e in B) for i in range(0,8,2)]
                for u in product(*(range(max(0,x-4),min(x,4)+1) for x in a)):
                    c=tuple(t for x,y in zip(a,u) for t in (y,x-y))
                    if any(tuple(c[i] for i in s)<c for s in stab):continue
                    yield B,c

    def patterns(B,c):
        for i,j in permutations(V,2):
            if not c[i] or not c[j^1]:continue
            R=[x for x in V if x not in (i,j)]
            for x,y in combinations(R[1:],2):
                a=(R[0],x,y)
                b=tuple(v for v in R if v not in a)
                if (edges(a)|edges(b))&B:continue
                if min(sum(c[t^s] for t in z) for z in [a,b] for s in [0,1])<4:continue
                yield (a,b,(i,8),(j,9))

    def matrix(B,c):
        W=[[0]*10 for i in range(10)]
        for i,j in B:W[i][j]=W[j][i]=4
        for i,x in enumerate(c):
            W[i][8]=W[8][i]=W[i^1][9]=W[9][i^1]=4-x
        W[8][9]=W[9][8]=4
        M=[[12*(i==j)-W[i][j] for j in range(10)] for i in range(10)]
        p=[1]*8+[2,2]
        assert all(sum(x*y for x,y in zip(q,p))==0 for q in M)
        plus=[[M[i][j]+M[i][j+1]+p[i]*p[j] for j in range(0,10,2)] for i in range(0,10,2)]
        minus=[[M[i][j]-M[i][j+1] for j in range(0,10,2)] for i in range(0,10,2)]
        return (inverse(plus),inverse(minus))

    def viable(B,c,cols):
        (a,P),(b,Q)=matrix(B,c)
        rp={};rm={}
        for col in cols:
            for e in col:
                rp[e]=[4*((i in e)+((i+1) in e))-2 for i in range(0,10,2)]
                rm[e]=[4*((i in e)-((i+1) in e)) for i in range(0,10,2)]
        def product2(x,A,y):
            return 4*sum(u*sum(v*z for v,z in zip(row,y)) for u,row in zip(x,A))
        pl={e:product2(rp[e],P,rp[e]) for e in rp}
        mi={e:product2(rm[e],Q,rm[e]) for e in rm}
        for C in cols:
            def diagonal(i,t):
                e=C[i]
                r=11-4*(4 if i<2 else t)+4*len(set(e)&set(star(e)))
                return (11+r)*a>=pl[e] and (11-r)*b>=mi[e]
            if not all(diagonal(i,4) for i in (0,1)):continue
            for t in [2,4,6]:
                if not all(diagonal(i,t) for i in (2,3)):continue
                for s in ((1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1)):
                    if any(s[i]==s[j] and sum(c[x^j] for x in C[i])==4 for i in (0,1) for j in (2,3)):continue
                    A=[];D=[]
                    for i,e in enumerate(C):
                        X=[];Y=[]
                        for j,f in enumerate(C):
                            u=16*(i==j)-4-s[i]*s[j]
                            n=4-(i!=j and s[i]==s[j])
                            if i>=2 and j>=2:
                                n=t if i==j else 7-(s[i]==s[j])-t
                            v=12-4*n+4*len(set(e)&set(star(f)))-s[i]*s[j]
                            X.append(a*(u+v)-product2(rp[e],P,rp[f]))
                            Y.append(b*(u-v)-product2(rm[e],Q,rm[f]))
                        A.append(X);D.append(Y)
                    p6=lowrank(A,1) and lowrank(D,1)
                    p5=t==2 and not any(star(e)==e for e in B) and lowrank(A,2) and lowrank(D,0)
                    if p6 or p5:yield C,t,s

    def covered(cols,B,c):
        return (set(E)-B <= {e for C in cols for g in C[:2] for t in [g,star(g)] for e in edges(t)}
                and {i for i in V if c[i]} <= {i for C in cols for i in (C[2][0],C[3][0]^1)})

    def main():
        T=Counter()
        for B,c in graphs():
            T["graphs"]+=1
            C=list(patterns(B,c))
            if not covered(C,B,c):continue
            T["all covered"]+=1
            G=list(viable(B,c,C))
            if not G:continue
            T["table"]+=1
            if not covered([g[0] for g in G],B,c):continue
            T["survive"]+=1
            if any(s[0]!=s[1] for _,_,s in G):raise ArithmeticError("unhandled class split")
            def impossible(Z):
                P=[i for i in V if i not in Z and not any(tuple(sorted((i,j))) in B for j in Z)]
                return any(i in P and j in P and c[i]+c[i^1]+c[j]+c[j^1]<16 for i,j in B)
            if not all(any(impossible(Z) for Z in C[:2]) for C,t,s in G):raise ArithmeticError("signature obstruction failed")
            print("final obstruction",B,c,len(G),flush=True)
            T["excluded"]+=1
        if T["excluded"]!=T["survive"]:raise ArithmeticError("survivor")
        print(T)
    return SimpleNamespace(main=main)


ten=make_ten()


# Section cube
def make_cube():
    """Exact extension check for the last order-8 residual graph."""
    from itertools import product,combinations,combinations_with_replacement
    from collections import Counter,defaultdict

    Z=[
    ((2,6),(3,7),(0,1),(4,5)),
    ((0,4),(1,5),(2,3),(6,7)),
    ((0,2),(1,3),(4,7),(5,6)),
    ((4,7),(5,6),(0,2),(1,3)),
    ((0,3),(1,2),(4,6),(5,7)),
    ((4,6),(5,7),(0,3),(1,2)),
    ]

    def recipes():
        # Four vertical mirror pairs, two on each row-index pair, form the GC bucket.
        base=[0,0,1,1]
        for other in combinations_with_replacement(range(2,6),4):
            blocks=base+list(other)
            for z in product((0,1),repeat=8):
                if z[0] or any(z[i]>z[i+1] for i in range(7) if blocks[i]==blocks[i+1]):continue
                hits=Counter(x for i,s in zip(blocks,z) for x in Z[i][s])
                if any(hits[x]!=2 for x in range(8)):continue
                a=[[next(k for k,e in enumerate(Z[i]) if j in e)^(2 if i>=2 else 0) for i in blocks] for j in range(8)]
                a+=[[s^j^(2 if i>=2 else 0) for s,i in zip(z,blocks)] for j in range(2)]
                b=[tuple(x+a[j^1]) for j,x in enumerate(a)]
                if not all(sum(t<2 for t in r)==8 for r in b):continue
                adj=lambda i,j:i<8 and j<8 and (i^j)>4 or i==8 and j==9
                if any(sum(t==s for t,s in zip(b[i],b[j]))!=4*(not adj(i,j)) for i,j in combinations(range(10),2)):continue
                yield blocks,z,b

    def masks(a):
        return sum(1<<(4*i+x) for i,x in enumerate(a))

    def exterior(R):
        L=[masks(r[:8]) for r in R]
        X=defaultdict(list)
        for a in product(range(4),repeat=8):
            w=masks(a)
            k=tuple((w&u).bit_count() for u in L)
            if max(k)>4:continue
            X[k+(sum(y<2 for y in a),)].append(w)
        for p,H in X.items():
            q=tuple(4-p[i^1] for i in range(10))+(8-p[-1],)
            for u in H:
                for v in X.get(q,()):
                    if (u&v).bit_count()==2:
                        yield u+(v<<32)
    return SimpleNamespace(Z=Z, recipes=recipes, exterior=exterior)


cube=make_cube()


# Section target
def make_target():
    """Exact projected column table tests for paired 12-K4 and cube case."""
    from itertools import product
    data=residual8.data
    W=[[int((i^j)>=5)*4 for i in range(8)] for j in range(8)]
    (a,P),(b,Q)=data(W)
    def bil(x,A,y):
        return sum(z*sum(t*h for t,h in zip(y,r)) for z,r in zip(x,A))
    def inverse_vec(R,k):
        t,c=divmod(k,4)
        x=[4*(R[i][t]==c)-1 for i in range(10)]
        return ([x[i]+x[i+1] for i in range(0,8,2)],[x[i]-x[i+1] for i in range(0,8,2)],x[-2:])

    def get(R):
        # 3 times 64 times contribution to projection onto residual and b.
        d=[inverse_vec(R,k) for k in range(64)]
        def total(k,l):
            x,y,z=d[k]
            u,v,w=d[l]
            s=(6*bil(x,P,u)*b+6*bil(y,Q,v)*a)//(a*b)
            return s+3*(1 if (k&2)==(l&2) else -1)+3*bil(z,[[3,1],[1,3]],w)//8
        return [[total(k,l) for l in range(64)] for k in range(64)]

    def orientations(R):
        V=get(R)
        U=[tuple(1 if (k&3)==0 else -1 if (k&3)==1 else 0 for k in range(64))]
        pv=U[0]
        sv=[(2*(1 if (k&3)==2 else -1) if (k&3)>=2 else 0) if k%32<16 else (-1 if k&2 else 1) for k in range(64)]
        def possible(v,anti):
            for t in product((-1,1),repeat=7):
                s=(1,)+t
                z=[u*s[(k//4)%8]*(-1 if anti and k>=32 else 1) for k,u in enumerate(v)]
                if all(sum(z[4*j+r] for j,r in enumerate(x))==0 for x in R):
                    yield z
        for u,v in product(possible(pv,True),possible(sv,False)):
            A=[[V[i][j]+6*u[i]*u[j]+2*v[i]*v[j] for j in range(64)] for i in range(64)]
            ok=True
            for i in range(64):
                for j in range(i,64):
                    if i//4==j//4:
                        if A[i][j]!=(36 if i==j else -12):ok=False;break
                        continue
                    if A[i][j]%12:ok=False;break
                    m=3-A[i][j]//12
                    if m<0:ok=False;break
                    t=m+sum((r[i//4]==i%4 and r[j//4]==j%4) for r in R)
                    if (i%32<16)==(i%4<2) or (j%32<16)==(j%4<2):
                        if t not in [3,4] or ((i&2)!=(j&2) and t!=4):ok=False;break
                if not ok:break
            if ok:yield u,v,A
    return SimpleNamespace(W=W, orientations=orientations)


target=make_target()


# Section small
def make_small():
    from itertools import combinations
    def rev(x):
        return (x>>32)|((x&0xffffffff)<<32)
    def getY(Y,u,v,A):
        neg=[(1<<i)+(1<<j) for i,j in combinations(range(64),2) if i//4!=j//4 and A[i][j]==36]
        single=[(1<<i)+(1<<j) for i,j in combinations(range(64),2) if i//4!=j//4 and A[i][j]==24]
        def msk(vec,k):
            return sum(1<<i for i,x in enumerate(vec) if x==k)
        a,b=msk(u,1),msk(u,-1)
        c,d,e,f=[msk(v,k) for k in (1,-1,2,-2)]
        S=[x for x in Y if (x&a).bit_count()==(x&b).bit_count() and
           (x&c).bit_count()+2*(x&e).bit_count()==(x&d).bit_count()+2*(x&f).bit_count()
           and all(x&t!=t for t in neg) and all(x&t!=t or rev(x)&t!=t for t in single)]
        target=min(single,key=lambda t:sum(x&t==t for x in S))
        return S,target
    return SimpleNamespace(getY=getY)


small=make_small()


# Section latin
def make_latin():
    """Search 12 four-cliques as four concatenated permutations per word."""
    from itertools import permutations,product,combinations
    from collections import Counter,defaultdict

    P=list(permutations(range(4)))
    I=P[0]
    tau=[(1,0,2,3),(1,0,3,2)]
    sw=(2,3,0,1)
    def compose(x,y):return tuple(x[j] for j in y)
    def comm(x):return [p for p in P if compose(p,x)==compose(x,p)]
    def mirror(x,t):return compose(tau[t],compose(x,sw))
    def overlap(a,b):return sum(u==v for u,v in zip(a,b))
    def magic(A,t):
        return tuple(overlap(a,mirror(b,t)) for i,a in enumerate(A) for b in A[i:])
    def acts(t):
        return [{x:compose(l,compose(x,r)) for x in P} for l in comm(tau[t]) for r in comm(sw)]
    def squares():
        for x in P:
            Y=[p for p in P if not overlap(x,p)]
            for y in Y:
                for z in Y:
                    if not overlap(y,z):
                        yield (x,y,z,tuple(6-a-b-c for a,b,c in zip(x,y,z)))

    def orbits(t):
        L=acts(t)
        D={}
        for A in squares():
            if A not in D:
                for op in L:
                    D[tuple(op[x] for x in A)]=A
        return D

    def norm(X,D):
        def canon(perm):
            a,b,c,d=(D[i//2][tuple(A[x] for x in perm)] for i,A in enumerate(X))
            return (*sorted((a,b)),*sorted((c,d)))
        return min(canon(p) for p in P)

    def first():
        D=[orbits(t) for t in range(2)]
        A,B=[sorted(set(x.values())) for x in D]
        L=defaultdict(list)
        for i,c in enumerate(B):
            C=magic(c,1)
            for d in B[i:]:
                v=tuple(4-x-y for x,y in zip(C,magic(d,1)))
                if min(v)>=0:L[v].append((c,d))
        seen=set()
        for i,a in enumerate(A):
            u=magic(a,0)
            for b in A[i:]:
                v=tuple(x+y for x,y in zip(u,magic(b,0)))
                for c,d in L[v]:
                    key=norm((a,b,c,d),D)
                    if key not in seen:
                        seen.add(key)
                        yield key

    def pack(row):return sum(1<<(4*i+j) for i,j in enumerate(row))
    def unpack(x):return tuple(((x>>(4*i))&15).bit_length()-1 for i in range(16))
    def encode(A):return pack(sum(A,()))
    def mate(A):return encode(tuple(mirror(x,i//2) for i,x in enumerate(A)))
    def pool():
        T=[{x:overlap(x,mirror(x,t)) for x in P} for t in (0,1)]
        for a,b,c,d in product(P,repeat=4):
            if T[0][a]+T[0][b]+T[1][c]+T[1][d]==4:
                row=(a,b,c,d)
                yield encode(row),mate(row)

    def bits(x):
        while x:
            y=x&-x
            yield y.bit_length()-1
            x-=y

    def solve(Y,num=5):
        n=len(Y)
        X=[row[0] for row in Y]
        R=[row[1] for row in Y]
        L={x:i for i,x in enumerate(X)}
        root=sum(1<<i for i,x in enumerate(X) if x<R[i])
        def bmask(idx):
            return sum(1<<i for i in idx)
        # Need agree 0 to clique-mates and 4 to mirror clique. 
        H=[bmask(j for j in range(i+1,n) if not x&X[j] and (x&R[j]).bit_count()==4)
           for i,x in enumerate(X)]
        G=[None]*n
        def good(i):
            if G[i] is None:
                G[i]=bmask(j for j in range(n) if (X[i]&X[j]).bit_count()==4 and (X[i]&R[j]).bit_count()==4)
            return G[i]
        def blocks():
            for i in bits(root):
                for j in bits(H[i]):
                    for k in bits(H[i]&H[j]):
                        z=((1<<64)-1)^X[i]^X[j]^X[k]
                        l=L.get(z,-1)
                        if l>k and min(R[j],R[k],R[l])>X[i]:
                            yield (i,j,k,l)
        C=list(blocks())
        if len(C)<num:return None,len(C)
        def dfs(Z,r):
            if not r:return []
            if len(Z)<r:return
            for s,g in enumerate(Z):
                if r==1:return [g]
                i,j,k,l=g
                nb=good(i)&good(j)&good(k)&good(l)
                if nb.bit_count()<8*(r-1):continue
                T=[h for h in Z[s+1:] if all(nb>>q&1 for q in h)]
                w=dfs(T,r-1)
                if w is not None:return [g]+w
        Z=dfs(C,num)
        if Z is None:return None,len(C)
        return [[(X[i],R[i]) for i in g] for g in Z],len(C)

    def main(verbose=False):
        Y=sorted(pool())
        print("pool",len(Y),flush=True)
        S=list(first())
        for i,Z in enumerate(S):
            A=[(encode(g),mate(g)) for g in zip(*Z)]
            Y0=Y
            for x,r in A:
                Y0=[(y,s) for y,s in Y0 if (x&y).bit_count()==4 and (x&s).bit_count()==4]
            solution,m=solve(Y0)
            if verbose:print(m,flush=True)
            if solution:
                print("WIN", [A]+solution,flush=True)
                return [A]+solution
        print("Exhausted first-block orbits:",len(S),flush=True)
    return SimpleNamespace(main=main, tau=tau)


latin=make_latin()


# Composite check
def shape_check():
    count = Counter()
    for W, p, live in residual8.stats():
        check(p == 6)
        if W == target.W:
            # Type A: all full symbols in each table belong to one class.
            # The t=2 tables use vertical edges, the t=4 tables within-half.
            (da,_),(dm,_) = residual8.data(W)
            for _, E, t, B, plus, minus in live:
                check(E in cube.Z and t == (2 if cube.Z.index(E) < 2 else 4))
                check(B == (1, 1, -1, -1))
                if t == 2:
                    check(all(i ^ j == 4 for i, j in E[:2]))
                v = (0,0,2,-2) if t == 2 else (1,1,-1,-1)
                u = (1,-1,0,0) if t == 2 else (0,0,1,-1)
                for i in range(4):
                    for j in range(4):
                        check(3*plus[i][j] == 4*da*v[i]*v[j])
                        check(minus[i][j] == 4*dm*u[i]*u[j])
            count["A"] += 1
        else:
            # Type B: every full letter has zero centered signature.
            for _, E, *_ in live:
                for e in E[:2]:
                    check(all(sum(W[i][j] for j in e) == 4 for i in range(8) if i not in e))
            count["B"] += 1
    print("Residual types", dict(count), flush=True)
    check(count["A"] == 1)


def cube_check():
    count = Counter()
    for recipe, z, R in cube.recipes():
        count["recipes"] += 1
        orientations = list(target.orientations(R))
        if not orientations:
            continue
        Y = sorted(cube.exterior(R))
        for u, v, A in orientations:
            count["orientations"] += 1
            if any(24 in line for line in A):
                # A target pair of symbols with multiplicity one, absent from
                # every permissible exterior row, is a contradiction.
                S, pair = small.getY(Y, u, v, A)
                check(not any(x & pair == pair for x in S))
                count["uncovered pair"] += 1
                continue
            # For the other arrays, within each group of four positions
            # exterior rows are permutations after recoding mirrored labels.
            for i, j in combinations(range(64), 2):
                a, x = divmod(i, 4)
                b, y = divmod(j, 4)
                same_group = (a % 8)//2 == (b % 8)//2
                same_letter = x == y if a//8 == b//8 else latin.tau[(a%8)//4][x] == y
                check((A[i][j] == 36) == (same_group and same_letter))
            count["Latin"] += 1
    print("Cube enumeration",dict(count),flush=True)
    if count["Latin"]:
        check(latin.main(False) is None)


if __name__ == "__main__":
    if not __debug__:
        raise ArithmeticError("run without -O")
    witness=bounds()
    thirteen.check()
    ten.main()
    shape_check()
    cube_check()
    print("No free 58-word RC closure with 13 singular components.")
    print(json.dumps(witness))
    print(json.dumps({"interval":["28","29"]}))
