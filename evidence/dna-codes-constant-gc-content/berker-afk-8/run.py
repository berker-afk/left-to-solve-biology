"""GCRC(16,12,8): exhaustive search excluding 29 reverse-complement pairs (see README.md).

Default run (what the sandbox re-runs, about two minutes, standard library only):
  - the exact arithmetic quoted in the lemmas of README.md;
  - the lower bound 28 (the 28 words of PR #1015, mrcoven94-160);
  - a sample of classes of the search, re-run with the pure-Python implementation below and compared with the
    table of the complete run; one of them is also used to exhibit a 28-pair code found by the search itself.
  It prints {"interval": ["28", "29"]}: that is what this run certifies by itself.

The complete search (11,509 classes) was run with the JavaScript program embedded at the end of this file
(python3 run.py --emit-js DIR writes it out; node level1.js; node chain5.js <from> <to>, or chain8.js for the
heaviest classes; node agg4.js runs5).  Its
per-class results are embedded as a table.  python3 run.py --full [from to] repeats the search in pure Python
and compares each class with the table (slow: meant for class ranges on many cores).  python3 run.py --level1
regenerates the class list.  python3 run.py --table prints the table.

Part A: the search.   Part B: arithmetic of the lemmas.   Part C: lower bound.   Part D: data and main.
"""
# =====================================================================================================================
# Part A.  The search
# =====================================================================================================================
# Pure-Python implementation of the per-class search (independent of the JavaScript program except for the
# definitions).  Words are integers, 2 bits per position, letters A=0 T=1 C=2 G=3, recoded so that RC is reversal.
from itertools import permutations

M5 = 0x55555555
def agree(x, y):
    z = x ^ y
    return 16 - ((z | (z >> 1)) & M5).bit_count()
_R8 = [((b & 3) << 6) | (((b >> 2) & 3) << 4) | (((b >> 4) & 3) << 2) | ((b >> 6) & 3) for b in range(256)]
def rev(x):
    return (_R8[x & 255] << 24) | (_R8[(x >> 8) & 255] << 16) | (_R8[(x >> 16) & 255] << 8) | _R8[x >> 24]
def gcw(x):
    return ((x >> 1) & M5).bit_count()
def let(x, p):
    return (x >> (2 * p)) & 3
def word_str(x):            # recoded coordinates
    return "".join("ATCG"[let(x, p)] for p in range(16))
def original(x):            # undo the recoding: complement positions 8..15
    return "".join("ATCG"[let(x, p) ^ (1 if p >= 8 else 0)] for p in range(16))

# ---- local types and class index ----
PERMS = list(permutations(range(4)))
PIDX = {p: i for i, p in enumerate(PERMS)}
SUBS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
SMASK = [(1 << a) | (1 << b) for a, b in SUBS]
MIDX = {m: i for i, m in enumerate(SMASK)}
def pinv(p):
    q = [0] * 4
    for i, v in enumerate(p):
        q[v] = i
    return tuple(q)
def pcomp(p, q):
    return tuple(p[q[i]] for i in range(4))
def pimg(p, m):
    r = 0
    for i in range(4):
        if m >> i & 1:
            r |= 1 << p[i]
    return r
def tid(pi, si):
    return pi * 6 + si
SWAP = [tid(PIDX[pinv(PERMS[t // 6])], MIDX[pimg(PERMS[t // 6], SMASK[t % 6])]) for t in range(144)]
CLS = [min(t, SWAP[t]) for t in range(144)]
def relabel_type(t, tau, cs):
    P = PERMS[t // 6]
    Q = pcomp(pcomp(tau, P), pinv(tau))
    m = pimg(tau, SMASK[t % 6])
    if cs:
        m ^= 15
    return tid(PIDX[Q], MIDX[m])
IMG = [[CLS[relabel_type(t, tau, cs)] for t in range(144)] for tau in PERMS for cs in (0, 1)]

def type_of_pair(Q, m):
    P = [0] * 4
    mask = 0
    for i in range(4):
        L = let(Q[i], m)
        if L >= 2:
            mask |= 1 << i
        for j in range(4):
            if let(Q[j], 15 - m) == L:
                P[i] = j
    return tid(PIDX[tuple(P)], MIDX[mask])

def canonical_key(types):
    best = None
    for tab in IMG:
        k = ",".join(map(str, sorted(tab[t] for t in types)))
        if best is None or k < best:      # string order, as in the classification
            best = k
    return best

def build_q1(types):
    w = [0, 0, 0, 0]
    for m, t in enumerate(types):
        P = PERMS[t // 6]
        S = SUBS[t % 6]
        non = [i for i in range(4) if i not in S]
        alpha = [0] * 4
        alpha[S[0]] = 2; alpha[S[1]] = 3; alpha[non[0]] = 0; alpha[non[1]] = 1
        for i in range(4):
            w[i] |= alpha[i] << (2 * m)
            w[P[i]] |= alpha[i] << (2 * (15 - m))
    return w

# ---- level 1: all classes of exchanged clique pairs ----
def level1():
    reps = sorted(set(CLS))
    sym = []
    gcc = []
    for t in reps:
        P = PERMS[t // 6]
        Mx = [0] * 16
        for i in range(4):
            Mx[i * 4 + P[i]] += 1
            Mx[P[i] * 4 + i] += 1
        sym.append(Mx)
        m = SMASK[t % 6]; m2 = pimg(P, m)
        gcc.append([(m >> j & 1) + (m2 >> j & 1) for j in range(4)])
    sols = []
    Mx = [0] * 16; G = [0] * 4; cur = []
    def rec(start, depth):
        if depth == 8:
            if all(v == 4 for v in Mx) and all(v == 8 for v in G):
                sols.append(tuple(cur))
            return
        rem = 8 - depth
        lo4 = 4 - 2 * (rem - 1); lo8 = 8 - 2 * (rem - 1)
        for r in range(start, len(reps)):
            s = sym[r]; g = gcc[r]
            ok = True
            for k in range(16):
                v = Mx[k] + s[k]
                if v > 4 or v < lo4:
                    ok = False; break
            if ok:
                for j in range(4):
                    v = G[j] + g[j]
                    if v > 8 or v < lo8:
                        ok = False; break
            if not ok:
                continue
            for k in range(16): Mx[k] += s[k]
            for j in range(4): G[j] += g[j]
            cur.append(reps[r])
            rec(r, depth + 1)
            cur.pop()
            for k in range(16): Mx[k] -= s[k]
            for j in range(4): G[j] -= g[j]
    rec(0, 0)
    canon = {}
    for s in sols:
        k = canonical_key(s)
        canon[k] = canon.get(k, 0) + 1
    return len(reps), len(sols), [list(map(int, k.split(","))) for k in canon]

# ---- candidates orthogonal to Q1 and Q1* ----
def cand1(Q):
    Qs = [rev(x) for x in Q]
    def half(ps):
        out = {}
        ci = [0] * 4; cj = [0] * 4
        jmap = []
        for p in ps:
            row = []
            for i in range(4):
                L = let(Q[i], p)
                j = [q for q in range(4) if let(Qs[q], p) == L][0]
                row.append((L, j))
            jmap.append(row)
        n = len(ps)
        def rec(k, word, gc):
            if k == n:
                out.setdefault((tuple(ci), tuple(cj), gc), []).append(word)
                return
            p = ps[k]
            for i in range(4):
                if ci[i] == 4: continue
                L, j = jmap[k][i]
                if cj[j] == 4: continue
                g = gc + (L >> 1)
                if g > 8: continue
                ci[i] += 1; cj[j] += 1
                rec(k + 1, word | (L << (2 * p)), g)
                ci[i] -= 1; cj[j] -= 1
        rec(0, 0, 0)
        return out
    A = half(list(range(8))); B = half(list(range(8, 16)))
    res = []
    for (a, b, g), la in A.items():
        lb = B.get((tuple(4 - v for v in a), tuple(4 - v for v in b), 8 - g))
        if lb:
            for x in la:
                for y in lb:
                    res.append(x | y)
    return res

def phantoms(U, cls):
    base = 0xAAAAAAAA if cls else 0
    sp = _spread()
    return [base | sp[m] for m in range(65536) if all(agree(base | sp[m], u) == 4 for u in U)]
_SP = None
def _spread():
    global _SP
    if _SP is None:
        _SP = [sum(1 << (2 * p) for p in range(16) if m >> p & 1) for m in range(65536)]
    return _SP
def canon_ph(x):
    return x ^ M5 if x & 1 else x
def rep_ph(x):
    return min(canon_ph(x), canon_ph(rev(x)))
def reduce_ph(l):
    return [x for x in l if x & 1 == 0 and x <= canon_ph(rev(x))]

# ---- stabiliser generators of Q1 u Q1* (used only to merge equivalent phantom pairs) ----
VMAPS = [(0, 1, 2, 3), (1, 0, 2, 3), (0, 1, 3, 2), (1, 0, 3, 2)]
def make_element(Q1, perm, cs, tau):
    invp = [0] * 16
    for p, q in enumerate(perm):
        invp[q] = p
    sig = [0] * 16
    for q in range(16):
        p = invp[q]
        found = -1
        for v in range(4):
            if all(VMAPS[v][let(Q1[i], p) ^ (2 if cs else 0)] == let(Q1[tau[i]], q) for i in range(4)):
                found = v; break
        if found < 0:
            return None
        sig[q] = found
    if any(sig[q] != sig[15 - q] for q in range(8)):
        return None
    def f(x):
        o = 0
        for p in range(16):
            L = let(x, p) ^ (2 if cs else 0)
            q = perm[p]
            o |= VMAPS[sig[q]][L] << (2 * q)
        return o
    return (f, cs)

def stabiliser_generators(Q1):
    gens = []
    idp = list(range(16)); idt = (0, 1, 2, 3)
    U = set(Q1) | {rev(x) for x in Q1}
    def add(perm, cs, tau):
        e = make_element(Q1, perm, cs, tau)
        if e is None:
            return
        assert all(e[0](u) in U for u in U)
        gens.append(e)
    for m in range(8):
        p = idp[:]; p[m] = 15 - m; p[15 - m] = m; add(p, 0, idt)
    for m in range(8):
        for n in range(m + 1, 8):
            p = idp[:]; p[m] = n; p[n] = m; p[15 - m] = 15 - n; p[15 - n] = 15 - m; add(p, 0, idt)
            p = idp[:]; p[m] = 15 - n; p[15 - n] = m; p[15 - m] = n; p[n] = 15 - m; add(p, 0, idt)
    t = [type_of_pair(Q1, m) for m in range(8)]
    for tau in PERMS:
        for cs in (0, 1):
            if cs == 0 and tau == idt:
                continue
            used = [False] * 8; p = [None] * 16; ok = True
            for m in range(8):
                u = relabel_type(t[m], tau, cs); hit = False
                for n in range(8):
                    if used[n]: continue
                    if t[n] == u:
                        used[n] = True; p[m] = n; p[15 - m] = 15 - n; hit = True; break
                    if t[n] == SWAP[u]:
                        used[n] = True; p[m] = 15 - n; p[15 - m] = n; hit = True; break
                if not hit:
                    ok = False; break
            if ok:
                add(p, cs, tau)
    return gens

# ---- bitset machinery over a word list ----
class Universe:
    """Bitsets over the list W: Latin/cross adjacency and orthogonality, by bit-sliced counting."""
    def __init__(self, W):
        self.W = W
        self.n = len(W)
        self.idx = {y: i for i, y in enumerate(W)}
        B = [[0] * 4 for _ in range(16)]
        for i, y in enumerate(W):
            bit = 1 << i
            for p in range(16):
                B[p][(y >> (2 * p)) & 3] |= bit
        self.B = B
        self.full = (1 << self.n) - 1
        self._adj = {}
        self._orth = {}
    def _count4(self, cols):      # bitset of words for which exactly 4 of the 16 given bitsets contain them
        c0 = c1 = c2 = ov = 0
        for x in cols:
            k = c0 & x; c0 ^= x
            k2 = c1 & k; c1 ^= k
            ov |= c2 & k2; c2 ^= k2
        return c2 & ~c1 & ~c0 & ~ov
    def adj(self, i):             # z with agree(y,z)=0 and agree(y,rev z)=4
        a = self._adj.get(i)
        if a is None:
            y = self.W[i]; B = self.B
            lat = self.full
            for p in range(16):
                lat &= ~B[p][(y >> (2 * p)) & 3]
            a = lat & self._count4([B[15 - p][(y >> (2 * p)) & 3] for p in range(16)])
            self._adj[i] = a
        return a
    def orth(self, u):            # z in W with agree(z,u)=4, u any word
        a = self._orth.get(u)
        if a is None:
            B = self.B
            a = self._count4([B[p][(u >> (2 * p)) & 3] for p in range(16)])
            self._orth[u] = a
        return a
    def cliques(self, mask):
        """Exchanged clique pairs inside the sub-universe mask; each pair once, as (key, Q, Q*)."""
        W = self.W; idx = self.idx; B0 = self.B[0]
        res = []
        m = B0[0] & mask
        while m:
            lb = m & -m; m ^= lb; i = lb.bit_length() - 1
            a1 = self.adj(i) & mask
            n2 = a1 & B0[1]
            if not n2: continue
            n3 = a1 & B0[2]
            if not n3: continue
            y1 = W[i]
            while n2:
                lb = n2 & -n2; n2 ^= lb; j = lb.bit_length() - 1
                aj = self.adj(j)
                n23 = n3 & aj
                y2 = W[j]
                while n23:
                    lb = n23 & -n23; n23 ^= lb; k = lb.bit_length() - 1
                    y3 = W[k]
                    l = idx.get(y1 ^ y2 ^ y3)
                    if l is None: continue
                    bl = 1 << l
                    if not (a1 & bl and aj & bl and self.adj(k) & bl): continue
                    Q = [y1, y2, y3, W[l]]; Qs = [rev(x) for x in Q]
                    key = min(Q); ks = min(Qs)
                    if key > ks: continue
                    res.append((key, Q, Qs))
        return res

def final_test(cands, need):
    cs = set(cands)
    R = []
    for y in cands:
        r = rev(y)
        if r == y or y > r or r not in cs or agree(y, r) > 4: continue
        R.append(y)
    n = len(R)
    if n < need:
        return min(n, need - 1) if n < need else 0, False
    revs = [rev(y) for y in R]
    comp = [0] * n
    for a in range(n):
        for b in range(a + 1, n):
            if agree(R[a], R[b]) <= 4 and agree(R[a], revs[b]) <= 4:
                comp[a] |= 1 << b; comp[b] |= 1 << a
    best = [0, None]
    def bb(cur, cand):               # cand: list of vertices
        if len(cur) > best[0]:
            best[0] = len(cur); best[1] = cur[:]
        if best[0] >= need or len(cur) + len(cand) <= best[0]: return
        classes = []
        for v in cand:
            for c in classes:
                if not (comp[v] & c[0]):
                    c[0] |= 1 << v; c[1].append(v); break
            else:
                classes.append([1 << v, [v]])
        order = []; col = []
        for k, c in enumerate(classes):
            for v in c[1]:
                order.append(v); col.append(k + 1)
        for t in range(len(order) - 1, -1, -1):
            if len(cur) + col[t] <= best[0]: return
            v = order[t]
            nc = [u for u in order[:t] if comp[v] >> u & 1]
            cur.append(v); bb(cur, nc); cur.pop()
            if best[0] >= need: return
    bb([], list(range(n)))
    return best[0], (best[0] >= need and [R[i] for i in best[1]])

def search_class(c, classes, class_index, use_stabiliser=True, need=13):
    """Returns the statistics of class c and a list of hits (each hit would be a 29-pair code)."""
    def class_of(Q):
        return class_index[canonical_key([type_of_pair(Q, m) for m in range(8)])]
    Q1 = build_q1(classes[c]); Q1s = [rev(x) for x in Q1]; U1 = Q1 + Q1s
    for w in Q1:
        assert gcw(w) == 8
        for v in Q1:
            assert v == w or agree(v, w) == 0
            assert agree(w, rev(v)) == 4
    assert class_of(Q1) == c
    PG = reduce_ph(phantoms(U1, 1)); PA = reduce_ph(phantoms(U1, 0))
    rec = dict(c=c, PG=len(PG), PA=len(PA), orbits=0, nQ2=0, nQ3=0, nQ4=0, finals=0, maxBest=0, hits=0)
    hits = []
    if not PG or not PA:
        return rec, hits
    C1 = cand1(Q1)
    P1 = [y for y in C1 if agree(y, rev(y)) == 4]
    UP = Universe(P1)
    def okmask(s):
        return UP.orth(s) & UP.orth(rev(s))
    MG = [okmask(s) for s in PG]; MA = [okmask(s) for s in PA]
    nG, nA = len(PG), len(PA)
    uf = list(range(nG * nA))
    def find(x):
        while uf[x] != x:
            uf[x] = uf[uf[x]]; x = uf[x]
        return x
    if use_stabiliser:
        iG = {x: i for i, x in enumerate(PG)}; iA = {x: i for i, x in enumerate(PA)}
        gens = stabiliser_generators(Q1)
        rec["gens"] = len(gens)
        for f, cs in gens:
            mapG = [rep_ph(f(x)) for x in PG]; mapA = [rep_ph(f(x)) for x in PA]
            for gi in range(nG):
                for ai in range(nA):
                    if cs:
                        g2 = iG[mapA[ai]]; a2 = iA[mapG[gi]]
                    else:
                        g2 = iG[mapG[gi]]; a2 = iA[mapA[ai]]
                    x = find(gi * nA + ai); y = find(g2 * nA + a2)
                    if x != y: uf[x] = y
    for gi in range(nG):
        for ai in range(nA):
            if find(gi * nA + ai) != gi * nA + ai: continue
            rec["orbits"] += 1
            wm = MG[gi] & MA[ai]
            W = [P1[i] for i in range(len(P1)) if wm >> i & 1] if wm else []
            if len(W) < 24: continue
            UW = Universe(W)
            def orth8(q):
                m = UW.full
                for u in q[1] + q[2]:
                    m &= UW.orth(u)
                return m
            L2 = [q for q in UW.cliques(UW.full) if class_of(q[1]) <= c]
            rec["nQ2"] += len(L2)
            for q2 in L2:
                m3 = orth8(q2)
                L3 = [q for q in UW.cliques(m3) if q[0] > q2[0] and class_of(q[1]) <= c]
                rec["nQ3"] += len(L3)
                for q3 in L3:
                    m4 = m3 & orth8(q3)
                    L4 = [q for q in UW.cliques(m4) if q[0] > q3[0] and class_of(q[1]) <= c]
                    rec["nQ4"] += len(L4)
                    for q4 in L4:
                        U = q2[1] + q2[2] + q3[1] + q3[2] + q4[1] + q4[2]
                        cands = [y for y in C1 if all(agree(y, u) == 4 for u in U)]
                        best, found = final_test(cands, need)
                        rec["finals"] += 1
                        rec["maxBest"] = max(rec["maxBest"], best)
                        if best >= need:
                            rec["hits"] += 1
                            hits.append(dict(Q1=Q1, Q2=q2[1], Q3=q3[1], Q4=q4[1], rest=found))
    return rec, hits

# =====================================================================================================================
# Part B.  Small exact facts quoted in the proof (README sections 1 to 5)
# =====================================================================================================================
def check(t, what=""):
    if not t:
        raise ArithmeticError("failed exact check " + what)

def lemma_arithmetic():
    from itertools import combinations_with_replacement as cwr
    from math import comb
    for m, expected in ((16, (4, 4, 4, 4)), (15, (3, 4, 4, 4))):
        cost = {h: sum(comb(x, 2) for x in h) for h in cwr(range(m + 1), 4) if sum(h) == m}
        best = min(cost.values())
        check([h for h in cost if cost[h] == best] == [expected])
        check(15 * best == 3 * comb(m, 2))            # Lemma 1 and Lemma 2: equality throughout
    check(120 not in (16 * 7, 16 * 8))                 # Lemma 1: no 16-word bucket
    check(58 * 8 == 32 * 15 - 16 and 15 * 7 == 105 and 15 * 8 == 120)
    check(58 - 47 == 11 and 29 - 24 == 5)              # kernel dimension, sign-changing kernel dimension
    check(max(l for l in range(12) if 4 * (11 - l) + 8 * l <= 58) == 3)
    # Lemma 4: splits of a component of 5, 6, 7 words over four letters, all letters present
    for b in (5, 6, 7):
        for h in cwr(range(1, b + 1), 4):
            if sum(h) != b:
                continue
            single = sum(1 for x in h if x == 1)
            light = [x for x in h if x > 1]
            agreeing = sum(comb(x, 2) for x in light)
            nl = b - single
            if b == 5:
                check(single == 3 and light == [2])                     # the two light words coincide
            elif single == 3:
                check(len(light) == 1)                                  # all light words coincide
            elif single == 2:
                check(16 * agreeing > 4 * comb(nl, 2))                  # too many agreements
            else:
                check(b == 7 and single == 1 and h == (1, 2, 2, 2))     # bucket argument: 53 > 52
    check(15 * 4 - 7 > 13 * 4)
    check(16 * 16 > 60 * 4)                            # no 30 pairs (README section 1)

# =====================================================================================================================
# Part C.  Lower bound: the 28 words of mrcoven94-160 (PR #1015), checked in the original coordinates
# =====================================================================================================================
WITNESS = ["AACTGGTACCTAGAGC", "AAGGCTGTGCCCTAAT", "AATCTCCTATCGGTCC", "ACAGGTCGGAAAGTTG", "ACCCACGGAGATTAGA", "ACGATATCTGGGGAAG", "ACTTCGACCAGCTTCA", "AGATTAGAGGCACCCA", "AGCACGCAAACTAGAG", "AGGCGTATTATGCGGA", "AGTGACTTCGTCACTG", "ATACCTTGTCGTACCC", "ATGTAACCGTACAGGC", "CACGCCACTAAGAATC", "CATAAGGGGGGAATAC", "CCCATGCTGTTCCATA", "CCGCATAACTCAAACG", "CCTGGCTATCCTCTAA", "CGAGATCCATGGTCAA", "CGGACATGCCAATGTA", "CTAAGAATCACCGCAC", "CTGGTTGAAGTTGGTC", "GAAGGGGTCTATAGCA", "GAGATCAAACGCACGA", "GCAAACTCAATACGCC", "GTCACTGCTTCAGTGA", "GTTGAAAGGCTGGACA", "TAATCCCGTGTCGGAA"]

def rc(w):
    return w[::-1].translate(str.maketrans("ACGT", "TGCA"))
def hd(a, b):
    return sum(x != y for x, y in zip(a, b))
def is_gcrc_code(words, n=16, d=12, w=8):
    if len(set(words)) != len(words):
        return False
    for x in words:
        if len(x) != n or set(x) - set("ACGT") or sum(ch in "CG" for ch in x) != w:
            return False
    for i, x in enumerate(words):
        for j, y in enumerate(words):
            if i < j and hd(x, y) < d:
                return False
            if hd(x, rc(y)) < d:
                return False
    return True

# =====================================================================================================================
# Part D.  Data: the class list of level 1, the per-class results of the complete run, and the JavaScript program
# =====================================================================================================================
import base64, hashlib, zlib
CLASSES_Z = (
    "eNpMvdtuG0my793fxcK+GKPH6Eav/QLtBsZKQLYlscQUWcmj+ARr8EFHKkEUD/UO4+lblv3OO/4H9xrd/BSRmZGRx8gqFlk//XR5ud2ezz+JgziY376T1fpq"
    "fbW+686m9F1vuae82x8k708/SP3bbjBlZ7fff3N+6qvrqbZbba+6fBd/Zi/uT2IveX8i9/sT9fvDERyPo0FiNQ/ShyPk7nAgq9Or0u+iY8xBrJarZfoD9uJe"
    "5d52Z1P5ooFkdfnq8tXlq8tXlZ9t2S9B9iPI/LO3o/RvJ8nV+q47iAfame3l/+xwOP7003h8Fw0wq/i2E6vkqEB8O4mV8mz29k08SJ5vJc+riXoi+xz9RA5i"
    "NdE+shejff/fxeV2F/NOHMSYD+Ax2keezibTq/NX56+YR6TKVZerLlddbod5KlruLfeS9yq326vcbq9yXXekn4Ee3B9PkGPemFGxaHl3IO+2RzEcNQfR+nDE"
    "7EX2R4wv/QjSjxhXy/WHTL/Gs91e+t3hbErfdbLT0d8Yf/k1O6je2amnfr6T3flOdoMsP1f7ZrMt+xkcRPbvbFatr9bXwXS6+hmUXv0MSlY/B09nk/q5xhW0"
    "PJiyO9e4BlVuznFNng/J8yF5HiTPg+R5kDwPkudB8jxIngfJ8yB5HiTPg+R5kDwPkudB8jxIHvfkcU8e3+TxTR7f5PFNHs/k8Uwex+RxTB7H5HFMHsfkcUwe"
    "x+RxTB7H5HFMHsfkcUwer+TxSh6n5HFKHqfkcUoep+RxSh6n5HFKHqfkcUoep+RxSh6n5HFKHqfLkfrncqR+IXtxb33sT2RPvfoFRL8E2R/gSensjyD7I3hS"
    "OfUHeDqbrF/9cdk0qh/sRZZrsuV2h34hB7GXzPEPcvwvm2J9sb5IP57Iz6Bl+TmeyM/xRH6Op/IzSD/HU/k30biQg9hb7iVzXMDT2aRe40JaxngEj8qv8SCR"
    "Pp0pP2iZ+acz5Q+ezibS21b5QcvM37bKHzydTaWfTkwvLldcrrhccbnicoXlRogvJ3KO/hjdYYKavbi3HvMF7KWfo39Hs0j/JmLeBOdHyfOTZdTTNLJL9mIv"
    "0k4zbmediXFsxsVykZxdLjv/XTs7Qr4rYhvpZ3MQMY5NEcfjCds3Hk9nIjqMLGIR7ya0P77DQIDoYLKQE7UPRPvC3IxykHLbSg5KLpaL5CJOol/OPziIGKcw"
    "M4OeHETowxz15CBSX6wv1hfq/+ujzpfiIA6m06v11fpqPdaDKD3Wg0iZ50vIWA8i9TxfkrLD86XyU19dT7XdanvV5Xm+FHsx5h3ZS8b5MsjzJYj1/V8fdb4k"
    "q3mQHudLEOdLsDq9Kp3nS3EQq+Vqmf7ofEnuVQ7nS1H5cL4Eq8tXl68uX12+qjzPlyT7UedLEOdL8iS5Wo/zJXmgHZ4vQZwv/+viQuNMDuJgYhyC1enV6dXp"
    "1ekcb1J6jjcpGfsfeTqb1L/tZPdtd7Y8mLKr8QcPZ5Pp1f5U+1PtT7U/1f5U+1PtT7U/1f5U+1Ptj+YP2Yvob7CXzPlzcaH5E+T8uUjuv+T+S+6/5P5L7rfk"
    "fkvut+R+S+635H5L7rfkdif3W3K/JfdTcj8l91Ny/yT3R3L7k9ud3M7kdia3M7mdye1MbmdyO5PbOdI6Aat5kJ7r5GKkdRKsTq9K1zohB7Farpbpz0jrBNyr"
    "HNcJqXxcJ8Hq8tXlq8tXl68qr3UCsh9HWidBrhPwdDalr85fnb86P9cPeKB9rZ+g1k+Q/dY0aic4iNVytUw/Qeenn0GXV3tB5Vd7m6baTrWdajvVdqrtVNnJ"
    "9iPbj2w/sv3I9iPbj2w/suvPrj+7/uz6s+vPrj+7/uz62y3nMziIveVecnV6dXp1enW65iXYi7aredm0mpdN20surq+4vuL6iusrrq+4vuL6iusrrq+4vuL6"
    "iusrrq+ovsnsjescHMTB5DqMcx3nT/BwNpk+1/4AWh5MlZtXp1enV6dXp2ufAKXXPgFK1n4WPJ1N6NtW9YKWB5N227Y6vTq9Or06XfWC0qteULLqDZ7OpvS9"
    "8/XKV+xHsR/FfhT7UexHsR/FfhT7UexHsR/FfhT7UexHsR+FfoxGvG8iVvFtJ1bJuG9Cvp3ESpn3TciDZNw3IauJ9T9qGtkHq0j7wSpZ9oNvyi/7TTPfSp5X"
    "c0d9tr1se9n2su1l28u2l23vLhac2YvVcpVcnF6cXpxelB7n5oN4oFwslx/yvDuJWA+j27H8BKtIP2/H8vN2LD9vx/Lzdiw/b3mfSRzEamIdkr2IdTgaTzQO"
    "QY7DeKJxGE80DkGOwxgTWqym9cX6Yn2h/m4iP8BBrCb9AHtx7/zY50d3WEjmIFbL1bLKY4GIKo+FQBaXLy5fXL64fHH54vIF5ZsGAcWsIvobrJKz07PTs9Oz"
    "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"
    "TZZvxvdb8+0kVsrZ+bPzZ+e/W0p/t6ym9ffbvfh2FCvldk3/gtWkf0276Uy091NTnK84X3G+4nzF+WZL5Zstq6l8s/u3szmIe/o1X7IfguqH+f32bA5itVwt"
    "Y5zIXty73OEocjxux+qfYDXZD7d3sbGZvVgtV8mxkYnV3KGfbmfr7iAemC/G9WwOYrVcLdNP0PnpZ5B+BuXnfM3+C54kb3ZncxCxr3waZ82D4JtlzoPx3WJr"
    "Sn+3sH7FdoK9WC2zneOJ5mWwmhyn8VTzMsjxGLf3bHeQ7R4Xy8XybPH2TTxQP1t1ptLnC9UzX1RT9cxXncl2Z8/n7PmcPZ+z53P2fM6ez9nzOXs+Z8/n7Pmc"
    "PZ+z53P2fM6ez9nzOXs+Z8/n7PmcPZ+z53P2fM6ez9nzOXs+Z8/n7PmcPZ+z53P2fM6ez9nzOXs+Z8/n7PmcPZ+z5/NdjPNeZHuDbO/dRPMyyP6+m2hegoNY"
    "LVfLrA90ftYXZH1B1TfVvAyeJGtegoPIeXnXLjtT+WK+7MU95eL04vTi9OL0mB9ncxCrKT+Dzic/Y/7Az0msp28i4geJcpNYT9/EXtwczdPZRL7pTPmCvah8"
    "QeYDka9tlS/Yi8oXZD6Q+YrzFecrzlecrzjfbKl8s6XyxbifzUHsLSMufSq2W2y32G6x3WK7xXaL7RbbLbZbbLfY7izW39m03FtG+pdRs8a+AmJfAavkDfYV"
    "sher5Uo54lRnUs62k20n2062nWw72Xay7cS670zL1bLSW8578CCZ854cxGq5Wu460/n3JxHzCeypL7ZbbLfYbrHdYrvFdovtFtsttltst9hujM9BlN051wV4"
    "ksx1AWJdfGkatR+0XC2z/c3tGvsBiP0ArJSzy2WXyy6XXW6yxr5FDiL2reCG9QdVf7tku8FBrCbbCzof2xtke5v2/u27uKe9YjvFdsqyWq6WZa/YXrG9Yntl"
    "2Utvu0V2b7PaH2T7g2z/bYyfyXbcxrh9F6u5R/7sfsrup+x+yu6nbL+z/c72N9vfbH+z/c32N9vPLD+vRhGnOrMXq+VKuWW8BREvrmK+SC6WZ4y34IH5Y56c"
    "RMybq6aRfdBytUz7mCcnsZqIn8G4kDGZL9tOtp1sO9l2JoyXYDUPtDdhvATlT8t4Rw5iNbvOdL79SUS/XcW4qlxxucI4SVpW+eLyxeXLX+UxT64wL05iNdne"
    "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"
    "uk5e18nrOnldJ6/r5HWdvK6T13Xyuk5e18nrOnldJ6/r5HWdvK6T13Xyuk5e18nrOnldJ6/r5HWdvK6T13Xyuk5e18nrOnldJ6/r5HWdvK6T13Xyuk5e18nr"
    "OnldJ6/r5HWdvK6T13Xyuk5e18nrOnldJ6/r5HWdvK6T13Xyuk5e18nrOnldJ6/r5HWdvK6T13Xyuk5e18nrOnldJ6/r5HWdvK6T13Xyuk5e18nrOnldJ6/r"
    "5HWdvK6T13Xyuk5e18nrOnldJ6/r5HWN+2JYJ2AVuU5wn0yy1kmwmlwPl6NifbG+WK91cjnSOsH9NclaJ8Fq7qTXOiHpj9YJWE3M38uR1glYTeu5TkCsE7BS"
    "1johe7FaxjrB/Tq2Gz+bIqrd+NkUMjs9Oz07PTu93XZmL1bLVXJxenF6cXpx+lL+gb1YLcu/9YPSg5arZae/YD2DWM9gpbx5YD8Fq8l+utX6B5n/Vusf9/04"
    "DuOJxms80XiNpxqv8bSaGq/x4vmtM+HHePmwPYnV3B3IF/oPKt9LtUz/xyv5E6Q/Qflz/7A1pb9/oD57PLLHI3s8sscjezyyxyN7PLLHI3s8sscjezyyxyN7"
    "PLLHI3s8sscjezyyxyN7PLLHI3s8sscjezyyxyN7PLLH424pfbCa1E9a7pfBanK/vJwU64v1xXrtf+RAcv+7nGj/I6nX/kdK5v4H9iL3v8uJ9r9gL732P5D7"
    "xUT7H1jNPdO1/4HVtJ77HzmI2P8uJ9r/QOx/l9OW8SDIeHA5LZaLZe2PIPbDy6n2R9Ay90dyEKvlahn7I9mL2B/Bg8v31Gt/BNnetlU/ggNZLVfL6kf8DJGo"
    "fmxb9SN+3okstlNsp9hOsZ1iO8V2iu0U2ym2s3hkPweryX5ul+qP4FGy+gMcxGq5WmZ/gL3I/ggeXJ790cZ8P5uDWC1Xy7ITdH7ZWT/IzvrBdl443kGOd3v/"
    "/PZd3FO/eWC/B9Xvmxe1c/NSTbazuB+L+7G4H4v7sbgfi/uxuB+L+7G4H4v7sbgfi/uxuB+L+7G4H4v7sbgfi/uxuB+L+7G4H4v7sbgfi/uxuB+L+7G4H4v7"
    "sbgfi/uxuB+L+7G4H4v7sbgfi/uxuB+L+7G4H4v7sbgfZ0v5Aw5itVwt0x+wF+lP8ODyvfTyJ0h/Ziv5E6Q/s9jHv4uU5wut+yDzz2PfO5uDeDyRL2xHkO2Y"
    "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")
CLASSES_SHA = "533b0d737f44c258ceed7a51d5320d7b716a71e99a2f648070ce48b21aa24e87"
RESULTS_Z = (
    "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")
RESULTS_SHA = "cecbc61612808d52a98dff11081715853f3a2fc0fdc3affeec495f740247cdce"
RESULT_FIELDS = ("PG", "PA", "gens", "orbits", "nQ2", "nQ3", "nQ4", "finals", "maxBest", "hits")
SAMPLE = (5126, 2830, 5474, 2780, 1637, 4222)           # classes re-run here in Python and compared with the table
DEMO = 5126               # class whose search is also used to exhibit a 28-pair code
SYM_CLASSES = frozenset(())   # classes finished with chain10.js (second pairs merged under the stabiliser of the phantom
                                   # pair): the columns nQ3, nQ4, finals count the reduced search and maxBest is a lower bound
DEC_CLASSES = frozenset((332, 334, 335, 336, 337, 338, 339, 350, 393, 395, 396, 397, 398, 399, 408, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 5621))   # classes finished with the decision form of the final clique search (chain8.js):
                                   # there the column maxBest is only a lower bound for the largest number of extra pairs

def load_classes():
    raw = zlib.decompress(base64.b64decode(CLASSES_Z))
    check(hashlib.sha256(raw).hexdigest() == CLASSES_SHA and len(raw) % 8 == 0)
    return [list(raw[i:i + 8]) for i in range(0, len(raw), 8)]

def load_results():
    raw = zlib.decompress(base64.b64decode(RESULTS_Z))
    check(hashlib.sha256(raw).hexdigest() == RESULTS_SHA)
    import json
    return json.loads(raw)

JS_FILES = {}
JS_FILES['lib.js'] = r'''// Level 2: for each class of exchanged clique pair (Q1,Q1*), enumerate every second exchanged pair (Q2,Q2*)
// orthogonal to it, then test whether the 16 words can be extended by 42 more (21 RC pairs).
// usage: node level2.js <startClass> <endClass> [verbose]
const fs=require('fs');
const perms=[]; (function g(a,r){ if(!r.length){perms.push(a);return;} for(let i=0;i<r.length;i++) g(a.concat(r[i]), r.filter((_,j)=>j!=i)); })([], [0,1,2,3]);
const subsets=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
const classes=JSON.parse(fs.readFileSync(__dirname+'/level1.json'));
const pc16=new Uint8Array(65536); for(let i=1;i<65536;i++) pc16[i]=pc16[i>>1]+(i&1);
const agree=(x,y)=>{const z=x^y; const t=(z|(z>>>1))&0x55555555; return 16-pc16[t&0xffff]-pc16[t>>>16];};
const rev=x=>{let r=0; for(let p=0;p<16;p++){ r|=((x>>>(2*p))&3)<<(2*(15-p)); } return r>>>0;};
const gcw=x=>{const t=(x>>>1)&0x55555555; return pc16[t&0xffff]+pc16[t>>>16];};
const AL="ATCG"; const str=x=>{let s=""; for(let p=0;p<16;p++) s+=AL[(x>>>(2*p))&3]; return s;};
function buildQ1(types){ // returns 4 words (recoded coordinates), letters: 0=A 1=T 2=C 3=G
  const w=[0,0,0,0];
  types.forEach((t,m)=>{ const P=perms[Math.floor(t/6)], S=subsets[t%6]; const nonS=[0,1,2,3].filter(i=>!S.includes(i));
    const alpha=[0,0,0,0]; alpha[S[0]]=2; alpha[S[1]]=3; alpha[nonS[0]]=0; alpha[nonS[1]]=1;
    for(let i=0;i<4;i++){ w[i]|=alpha[i]<<(2*m); w[P[i]]|=alpha[i]<<(2*(15-m)); } });
  return w.map(x=>x>>>0);
}
function cand1(Q){ // all GC-8 words agreeing exactly 4 times with each of Q and Q* (Q Latin). meet in the middle.
  const Qs=Q.map(rev);
  const let_=(w,p)=>(w>>>(2*p))&3;
  function half(ps){ const out=new Map(); const n=ps.length;
    const ci=[0,0,0,0], cj=[0,0,0,0];
    (function rec(k,word,gc){
      if(k==n){ const key=ci.join("")+cj.join("")+gc; let a=out.get(key); if(!a){a=[];out.set(key,a);} a.push(word>>>0); return; }
      const p=ps[k];
      for(let i=0;i<4;i++){ if(ci[i]==4) continue; const L=let_(Q[i],p); let j=-1; for(let q=0;q<4;q++) if(let_(Qs[q],p)==L){j=q;break;}
        if(cj[j]==4) continue; const g=gc+(L>>1); if(g>8) continue;
        ci[i]++; cj[j]++; rec(k+1, word|(L<<(2*p)), g); ci[i]--; cj[j]--; }
    })(0,0,0); return out; }
  const A=half([0,1,2,3,4,5,6,7]), B=half([8,9,10,11,12,13,14,15]); const res=[];
  for(const [key,la] of A){ const d=[...key.slice(0,8)].map(c=>4-(+c)).join("")+(8-(+key.slice(8))); const lb=B.get(d); if(!lb) continue;
    for(const x of la) for(const y of lb) res.push((x|y)>>>0); }
  return res;
}
function testExtension(base, C1){ // base: 16 words (two exchanged pairs). C1: candidates orthogonal to first pair.
  const Q2all=base.slice(8);
  const R=[]; for(const y of C1){ let ok=true; for(const u of Q2all){ if(agree(y,u)!=4){ok=false;break;} } if(!ok) continue; const r=rev(y); if(r===y) continue; if(agree(y,r)>4) continue; if(y<r) R.push(y); }
  // R holds representatives of RC pairs (rev(y) also qualifies by symmetry)
  let alive=R.slice(); const need=21; let changed=true; let adj=null;
  if(alive.length<need) return {pairs:R.length, core:0};
  const n=alive.length; const revs=alive.map(rev);
  const comp=new Array(n); for(let a=0;a<n;a++) comp[a]=new Uint8Array(n);
  for(let a=0;a<n;a++) for(let b=a+1;b<n;b++){ if(agree(alive[a],alive[b])<=4 && agree(alive[a],revs[b])<=4){comp[a][b]=1;comp[b][a]=1;} }
  const on=new Uint8Array(n).fill(1); let cnt=n;
  while(changed){ changed=false;
    // degree pruning
    for(let a=0;a<n;a++){ if(!on[a]) continue; let d=0; for(let b=0;b<n;b++) if(on[b]&&comp[a][b]) d++; if(d<need-1){on[a]=0;cnt--;changed=true;} }
    // bucket pruning: every (position,letter) needs >=9 surviving words (counting both members of each pair)
    if(cnt<need) break;
    const bc=new Int32Array(64); for(let a=0;a<n;a++){ if(!on[a]) continue; for(const y of [alive[a],revs[a]]) for(let p=0;p<16;p++) bc[p*4+((y>>>(2*p))&3)]++; }
    for(let k=0;k<64;k++) if(bc[k]<9){ cnt=0; on.fill(0); break; }
  }
  if(cnt<need) return {pairs:R.length, core:cnt};
  // exact max clique on the core (simple branch and bound with greedy colouring bound)
  const verts=[]; for(let a=0;a<n;a++) if(on[a]) verts.push(a);
  let best=0; let nodes=0; const LIMIT=5e7; let aborted=false;
  (function bb(cur,cand){ if(aborted) return; if(++nodes>LIMIT){aborted=true;return;} if(cur>best) best=cur; if(cur+cand.length<=best||best>=need) return;
    // greedy colouring
    const col=[]; const order=[]; let classes=[];
    for(const v of cand){ let placed=false; for(const c of classes){ let okc=true; for(const u of c) if(comp[v][u]){okc=false;break;} if(okc){c.push(v);placed=true;break;} } if(!placed) classes.push([v]); }
    let k=0; for(const c of classes){ k++; for(const v of c){order.push(v);col.push(k);} }
    for(let t=order.length-1;t>=0;t--){ if(cur+col[t]<=best) return; const v=order[t]; const nc=[]; for(let s=0;s<t;s++) if(comp[v][order[s]]) nc.push(order[s]); bb(cur+1,nc); if(best>=need||aborted) return; }
  })(0,verts);
  return {pairs:R.length, core:cnt, maxclique:best, aborted};
}

module.exports={perms,subsets,classes,agree,rev,gcw,str,buildQ1,cand1,testExtension,pc16};
'''
JS_FILES['level1.js'] = r'''// Level 1: classify four-cliques Q (4 GC-8 words, pairwise distance 16) that are orthogonal to their own
// reversal Q* (every a(w_i, w_j*) = 4), up to: mirror-pair permutations, swaps inside a mirror pair,
// class-preserving letter relabelings (same at p and 15-p), word relabeling (S4), global class swap.
// Coordinates are "recoded": RC is plain reversal p -> 15-p.
const perms=[]; (function g(a,r){ if(!r.length){perms.push(a);return;} for(let i=0;i<r.length;i++) g(a.concat(r[i]), r.filter((_,j)=>j!=i)); })([], [0,1,2,3]);
const pidx=new Map(perms.map((p,i)=>[p.join(""),i]));
const inv=p=>{const q=[0,0,0,0]; p.forEach((v,i)=>q[v]=i); return q;};
const comp=(p,q)=>p.map((_,i)=>p[q[i]]); // p∘q
const subsets=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
const smask=s=>(1<<s[0])|(1<<s[1]);
const masks=subsets.map(smask); const midx=new Map(masks.map((m,i)=>[m,i]));
const img=(p,m)=>{let r=0; for(let i=0;i<4;i++) if(m>>i&1) r|=1<<p[i]; return r;};
// type id = pi*6+si ; P(i)=j means w_i(m)=w_j(15-m) ; S = words GC at position m ; GC at 15-m = P(S)
const T=[]; for(let pi=0;pi<24;pi++) for(let si=0;si<6;si++) T.push({pi,si});
const tid=(pi,si)=>pi*6+si;
const swapT=t=>{const P=perms[T[t].pi]; return tid(pidx.get(inv(P).join("")), midx.get(img(P,masks[T[t].si])));};
const relabT=(t,tau)=>{const P=perms[T[t].pi]; const Q=comp(comp(tau,P),inv(tau)); return tid(pidx.get(Q.join("")), midx.get(img(tau,masks[T[t].si])));};
const cswapT=t=>tid(T[t].pi, midx.get(15^masks[T[t].si]));
const cls=t=>Math.min(t,swapT(t));
const reps=[...new Set(T.map((_,t)=>cls(t)))].sort((a,b)=>a-b);
// contributions
const sym=reps.map(t=>{const P=perms[T[t].pi]; const M=new Array(16).fill(0); for(let i=0;i<4;i++){M[i*4+P[i]]++; M[P[i]*4+i]++;} return M;});
const gcc=reps.map(t=>{const P=perms[T[t].pi]; const m=masks[T[t].si], m2=img(P,m); return [0,1,2,3].map(j=>(m>>j&1)+(m2>>j&1));});
const sols=[]; const M=new Array(16).fill(0), G=[0,0,0,0], cur=[];
(function rec(start,depth){
  if(depth==8){ if(M.every(v=>v==4)&&G.every(v=>v==8)) sols.push(cur.slice()); return; }
  const rem=8-depth;
  for(let r=start;r<reps.length;r++){
    let ok=true; for(let k=0;k<16;k++){ const v=M[k]+sym[r][k]; if(v>4||v<4-2*(rem-1)){ok=false;break;} }
    if(ok) for(let j=0;j<4;j++){ const v=G[j]+gcc[r][j]; if(v>8||v<8-2*(rem-1)){ok=false;break;} }
    if(!ok) continue;
    for(let k=0;k<16;k++) M[k]+=sym[r][k]; for(let j=0;j<4;j++) G[j]+=gcc[r][j]; cur.push(reps[r]);
    rec(r,depth+1);
    cur.pop(); for(let k=0;k<16;k++) M[k]-=sym[r][k]; for(let j=0;j<4;j++) G[j]-=gcc[r][j];
  }
})(0,0);
console.log("swap-classes of local types:",reps.length,"multisets satisfying self-orthogonality and GC-8:",sols.length);
// canonical reps under S4 x Z2
const keyOf=a=>a.join(",");
const canon=new Map();
for(const s of sols){
  let best=null;
  for(const tau of perms) for(const cs of [0,1]){
    const im=s.map(t=>{let u=relabT(t,tau); if(cs) u=cswapT(u); return cls(u);}).sort((a,b)=>a-b);
    const k=keyOf(im); if(best===null||k<best) best=k; }
  canon.set(best,(canon.get(best)||0)+1);
}
console.log("classes up to word relabeling and class swap:",canon.size);
require('fs').writeFileSync('level1.json',JSON.stringify([...canon.keys()].map(k=>k.split(",").map(Number))));
'''
JS_FILES['chain5.js'] = r'''// Exhaustive chain search.  usage: node chain5.js <startClass> <endClass> [v]   (env RUN=dir, NEED=13, SPLIT=res/mod)
// For each class of exchanged clique pair (Q1,Q1*): for each pair of class-monochrome "phantom" words
// (s_G,s_A) orthogonal to Q1,Q1*: enumerate chains of further exchanged clique pairs Q2<Q3<Q4 orthogonal to
// everything chosen so far and to the phantoms and their reversals; for every 4-chain test exhaustively
// whether 13 further RC pairs exist.
const fs=require('fs');
const {classes,buildQ1,cand1,agree,rev,gcw,str}=require('./lib.js');
const s=+process.argv[2], e=Math.min(+process.argv[3],classes.length), verbose=!!process.argv[4];
const FULL=0x55555555;
// ---- class index of an exchanged clique pair (same canonical form as level1.js) ----
const {perms}=require('./lib.js');
const pidx=new Map(perms.map((p,i)=>[p.join(""),i])); const pinv=p=>{const q=[0,0,0,0]; p.forEach((v,i)=>q[v]=i); return q;}; const pcomp=(p,q)=>p.map((_,i)=>p[q[i]]);
const subs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]; const smasks=subs.map(x=>(1<<x[0])|(1<<x[1])); const midx=new Map(smasks.map((m,i)=>[m,i]));
const pimg=(p,m)=>{let r=0; for(let i=0;i<4;i++) if(m>>i&1) r|=1<<p[i]; return r;};
const tid=(pi,si)=>pi*6+si;
const swapTab=new Uint8Array(144), clsTab=new Uint8Array(144), imgTab=[]; // imgTab[tau*2+cs][t] = cls(image)
for(let t=0;t<144;t++){ const Pm=perms[Math.floor(t/6)]; swapTab[t]=tid(pidx.get(pinv(Pm).join("")), midx.get(pimg(Pm,smasks[t%6]))); }
for(let t=0;t<144;t++) clsTab[t]=Math.min(t,swapTab[t]);
for(let ti=0;ti<24;ti++){ const tau=perms[ti]; for(const cs of [0,1]){ const tab=new Uint8Array(144); for(let t=0;t<144;t++){ const Pm=perms[Math.floor(t/6)]; const Qm=pcomp(pcomp(tau,Pm),pinv(tau)); let m=pimg(tau,smasks[t%6]); if(cs) m^=15; tab[t]=clsTab[tid(pidx.get(Qm.join("")),midx.get(m))]; } imgTab.push(tab); } }
const classIndex=new Map(classes.map((c,i)=>[c.join(","),i]));
for(const tab of imgTab) for(let t=0;t<144;t++) if(tab[t]!==tab[swapTab[t]]) throw new Error("image tables are not swap-invariant");   // justifies the cache below
const classCache=new Map();
function classOf(Q){ const types=new Array(8); for(let m=0;m<8;m++){ const Pm=[0,0,0,0]; let mask=0; for(let i=0;i<4;i++){ const L=(Q[i]>>>(2*m))&3; if(L>=2) mask|=1<<i; for(let j=0;j<4;j++) if(((Q[j]>>>(2*(15-m)))&3)===L) Pm[i]=j; } types[m]=tid(pidx.get(Pm.join("")),midx.get(mask)); }
  const ck=types.map(t=>clsTab[t]).sort((a,b)=>a-b).join(","); const hit=classCache.get(ck); if(hit!==undefined) return hit;   // the class depends only on the multiset of swap-classes of types
  let best=null; const im=new Array(8); for(const tab of imgTab){ for(let m=0;m<8;m++) im[m]=tab[types[m]]; im.sort((a,b)=>a-b); const k=im.join(","); if(best===null||k<best) best=k; }
  const idx=classIndex.get(best); if(idx===undefined) throw new Error("clique pair not in classification: "+best); classCache.set(ck,idx); return idx; }

const diffAll=(x,y)=>{const z=x^y; return ((z|(z>>>1))&FULL)===FULL;};

// ---- stabilizer of Q1 u Q1* inside the symmetry group, used only to merge equivalent phantom pairs ----
const VMAPS=[[0,1,2,3],[1,0,2,3],[0,1,3,2],[1,0,3,2]];
const letAt=(x,p)=>(x>>>(2*p))&3;
function makeElement(Q1,perm,cs,tau){ // perm: source position -> target position (commutes with reversal). returns apply function or null
  const invp=new Array(16); perm.forEach((q,p)=>invp[q]=p); const sig=new Array(16);
  for(let q=0;q<16;q++){ const p=invp[q]; let found=-1; for(let v=0;v<4;v++){ let ok=true; for(let i=0;i<4;i++){ let L=letAt(Q1[i],p); if(cs) L^=2; if(VMAPS[v][L]!==letAt(Q1[tau[i]],q)){ok=false;break;} } if(ok){found=v;break;} } if(found<0) return null; sig[q]=found; }
  for(let q=0;q<8;q++) if(sig[q]!==sig[15-q]) return null;
  const f=x=>{ let o=0; for(let p=0;p<16;p++){ let L=letAt(x,p); if(cs) L^=2; const q=perm[p]; o|=VMAPS[sig[q]][L]<<(2*q); } return o>>>0; };
  f.cs=cs; return f;
}
function typeOfPair(Q,m){ const Pm=[0,0,0,0]; let mask=0; for(let i=0;i<4;i++){ const L=letAt(Q[i],m); if(L>=2) mask|=1<<i; for(let j=0;j<4;j++) if(letAt(Q[j],15-m)===L) Pm[i]=j; } return tid(pidx.get(Pm.join("")),midx.get(mask)); }
function relabExact(t,tau,cs){ const Pm=perms[Math.floor(t/6)]; const Qm=pcomp(pcomp(tau,Pm),pinv(tau)); let m=pimg(tau,smasks[t%6]); if(cs) m^=15; return tid(pidx.get(Qm.join("")),midx.get(m)); }
function stabilizerGenerators(Q1){
  const gens=[]; const idp=[...Array(16).keys()], idt=[0,1,2,3]; const U=new Set([...Q1,...Q1.map(rev)]);
  const add=(perm,cs,tau)=>{ const f=makeElement(Q1,perm,cs,tau); if(!f) return false; for(const u of U) if(!U.has(f(u))) throw new Error("bad stabilizer element"); gens.push(f); return true; };
  for(let m=0;m<8;m++){ const p=idp.slice(); p[m]=15-m; p[15-m]=m; add(p,0,idt); }
  for(let m=0;m<8;m++) for(let n=m+1;n<8;n++){ let p=idp.slice(); p[m]=n;p[n]=m;p[15-m]=15-n;p[15-n]=15-m; add(p,0,idt); p=idp.slice(); p[m]=15-n;p[15-n]=m;p[15-m]=n;p[n]=15-m; add(p,0,idt); }
  const t=[]; for(let m=0;m<8;m++) t.push(typeOfPair(Q1,m));
  for(const tau of perms) for(const cs of [0,1]){ if(cs===0&&tau.join("")==="0123") continue;
    const used=new Array(8).fill(false); const p=new Array(16); let ok=true;
    for(let m=0;m<8&&ok;m++){ const u=relabExact(t[m],tau,cs); let hit=false;
      for(let n=0;n<8;n++){ if(used[n]) continue; if(t[n]===u){ used[n]=true; p[m]=n; p[15-m]=15-n; hit=true; break; } if(t[n]===swapTab[u]){ used[n]=true; p[m]=15-n; p[15-m]=n; hit=true; break; } }
      if(!hit) ok=false; }
    if(ok) add(p,cs,tau); }
  return gens;
}
function phantoms(U,cls){ // class-monochrome words agreeing 4 times with every word of U; cls 1 = GC (letters 2,3), 0 = AT (0,1)
  const base=cls?0xAAAAAAAA:0; const out=[];
  for(let m=0;m<65536;m++){ let x=base; for(let p=0;p<16;p++) if(m>>p&1) x|=1<<(2*p); x>>>=0; let ok=true; for(const u of U) if(agree(x,u)!==4){ok=false;break;} if(ok) out.push(x); }
  return out;
}
// For large lists the partners of y1 are looked up through buckets on positions 1..6: a Latin partner differs from y1
// at each of them, so only 3^6 = 729 of the 4096 buckets can contain one.
let COMPAT=null;
function compatTable(){ if(COMPAT) return COMPAT; COMPAT=new Array(4096);
  for(let key=0;key<4096;key++){ const out=new Uint16Array(729); let n=0;
    (function rec(p,acc){ if(p===6){ out[n++]=acc; return; } const a=(key>>>(2*p))&3; for(let l=0;l<4;l++) if(l!==a) rec(p+1,acc|(l<<(2*p))); })(0,0);
    COMPAT[key]=out; }
  return COMPAT; }
function bucketSort(arr){ const st=new Int32Array(4097); for(let i=0;i<arr.length;i++) st[((arr[i]>>>2)&0xFFF)+1]++; for(let k=0;k<4096;k++) st[k+1]+=st[k];
  const pos=st.slice(0,4096); const S=new Uint32Array(arr.length); for(let i=0;i<arr.length;i++){ const k=(arr[i]>>>2)&0xFFF; S[pos[k]++]=arr[i]; } return {S,st}; }
function cliquesIn(W){ // all Latin 4-sets {y1..y4} in W with agree(y_i,rev y_j)=4 for all i,j (i=j prefiltered); each exchanged pair once (min(Q)<min(Q*))
  const set=new Set(W); const G=[[],[],[],[]]; for(const y of W) G[y&3].push(y); const res=[];
  const big=G[1].length>=1500||G[2].length>=1500; let G1,G2,st1=null,st2=null,CT=null;
  if(big){ const b1=bucketSort(G[1]), b2=bucketSort(G[2]); G1=b1.S; st1=b1.st; G2=b2.S; st2=b2.st; CT=compatTable(); }
  else { G1=Uint32Array.from(G[1]); G2=Uint32Array.from(G[2]); }
  const R1=G1.map(rev), R2=G2.map(rev);
  const n2=[], n3=[];
  for(const y1 of G[0]){ const r1=rev(y1); n2.length=0; n3.length=0;
    if(big){ const ck=CT[(y1>>>2)&0xFFF];
      for(let t=0;t<729;t++){ const k=ck[t]; for(let b=st1[k];b<st1[k+1];b++){ const z=y1^G1[b]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R1[b])===4) n2.push(b); } }
      if(!n2.length) continue;
      for(let t=0;t<729;t++){ const k=ck[t]; for(let d=st2[k];d<st2[k+1];d++){ const z=y1^G2[d]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R2[d])===4) n3.push(d); } }
    } else {
      for(let b=0;b<G1.length;b++){ const z=y1^G1[b]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R1[b])===4) n2.push(b); }
      if(!n2.length) continue;
      for(let d=0;d<G2.length;d++){ const z=y1^G2[d]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R2[d])===4) n3.push(d); }
    }
    for(const b of n2){ const y2=G1[b], r2=R1[b];
      for(const d of n3){ const y3=G2[d]; const z=y2^y3; if(((z|(z>>>1))&FULL)!==FULL) continue; if(agree(y3,r2)!==4) continue;
        const y4=(y1^y2^y3)>>>0; if(!set.has(y4)) continue; const r3=R2[d], r4=rev(y4);
        if(agree(y4,r1)!==4||agree(y4,r2)!==4||agree(y4,r3)!==4) continue;
        const Q=[y1,y2,y3,y4], Qs=[r1,r2,r3,r4]; const k=Math.min(...Q), ks=Math.min(...Qs); if(k>ks) continue; res.push({Q,Qs,key:k}); } } }
  return res;
}
function finalTest(cands, need){ // cands: words orthogonal to all chosen cliques. Find max number of mutually compatible RC pairs (stop at need).
  const R=[]; const cs=new Set(cands);
  for(const y of cands){ const r=rev(y); if(r===y||y>r) continue; if(!cs.has(r)) continue; if(agree(y,r)>4) continue; R.push(y); }
  const n=R.length; if(n<need) return {pairs:n,best:n<need?Math.min(n,need-1):0,exact:false};
  const revs=R.map(rev); const comp=[]; for(let a=0;a<n;a++) comp.push(new Uint8Array(n));
  for(let a=0;a<n;a++) for(let b=a+1;b<n;b++) if(agree(R[a],R[b])<=4&&agree(R[a],revs[b])<=4){comp[a][b]=1;comp[b][a]=1;}
  let best=0, nodes=0, aborted=false, bestSet=null;
  (function bb(cur,cand){ if(aborted) return; if(++nodes>2e8){aborted=true;return;} if(cur.length>best){best=cur.length;bestSet=cur.slice();} if(best>=need||cur.length+cand.length<=best) return;
    const classesC=[]; for(const v of cand){ let placed=false; for(const c of classesC){ let okc=true; for(const u of c) if(comp[v][u]){okc=false;break;} if(okc){c.push(v);placed=true;break;} } if(!placed) classesC.push([v]); }
    const order=[],col=[]; let k=0; for(const c of classesC){k++; for(const v of c){order.push(v);col.push(k);} }
    for(let t=order.length-1;t>=0;t--){ if(cur.length+col[t]<=best) return; const v=order[t]; const nc=[]; for(let q=0;q<t;q++) if(comp[v][order[q]]) nc.push(order[q]); cur.push(v); bb(cur,nc); cur.pop(); if(best>=need||aborted) return; }
  })([],[...Array(n).keys()]);
  return {pairs:n,best,aborted,exact:true,set:best>=need?bestSet.map(i=>R[i]):null};
}
const RUN=process.env.RUN||'runs5';
const NEED=+(process.env.NEED||13);                       // 13 extra pairs = a 29-pair code; NEED=12 exhibits 28-pair codes
const [SPLIT_RES,SPLIT_MOD]=(process.env.SPLIT||'0/1').split('/').map(Number);   // process only phantom-pair orbits = RES mod MOD
const SUF=SPLIT_MOD>1?`_s${SPLIT_RES}of${SPLIT_MOD}`:'';
function filt(src,words){ const out=[]; const n=src.length, k=words.length; for(let i=0;i<n;i++){ const y=src[i]; let ok=true; for(let j=0;j<k;j++) if(agree(y,words[j])!==4){ok=false;break;} if(ok) out.push(y); } return out; }
const out=[]; let T={classes:0,noPh:0,phPairs:0,nQ2:0,nQ3:0,nQ4:0,finals:0,maxBest:0,hits:0,aborted:0};
for(let c=s;c<e;c++){
  const t0=Date.now(); T.classes++;
  const Q1=buildQ1(classes[c]); const Q1s=Q1.map(rev); const U1=[...Q1,...Q1s];
  for(const w of Q1){ if(gcw(w)!=8) throw new Error("gc"); for(const v of Q1){ if(v!==w&&agree(v,w)!=0) throw new Error("latin"); if(agree(w,rev(v))!=4) throw new Error("selforth"); } }
  const canonPh=x=>{ x=x>>>0; return (x&1)?((x^0x55555555)>>>0):x; }; // complement inside the class so that position 0 has low bit 0
  const redPh=l=>l.filter(x=>(x&1)===0).filter(x=>x<=canonPh(rev(x)));   // one per orbit of {complement, reversal}
  const PG=redPh(phantoms(U1,1)), PA=redPh(phantoms(U1,0));
  const rec={c,PG:PG.length,PA:PA.length,nQ2:0,nQ3:0,nQ4:0,finals:0,maxBest:0,hits:0,aborted:0}; if(SPLIT_MOD>1) rec.split=SPLIT_RES+'/'+SPLIT_MOD;
  if(PG.length===0||PA.length===0){ T.noPh++; rec.ms=Date.now()-t0; out.push(rec); fs.appendFileSync(__dirname+`/${RUN}/log_${s}_${e}${SUF}.jsonl`,JSON.stringify(rec)+'\n'); if(verbose) console.log(JSON.stringify(rec)); continue; }
  const C1=Uint32Array.from(cand1(Q1));
  const P1=[]; for(const y of C1) if(agree(y,rev(y))===4) P1.push(y);
  const okMask=l=>l.map(sx=>{const sr=rev(sx); const m=new Uint8Array(P1.length); for(let i=0;i<P1.length;i++){ const y=P1[i]; if(agree(y,sx)===4&&agree(y,sr)===4) m[i]=1; } return m;});
  const MG=okMask(PG), MA=okMask(PA);
  // merge phantom pairs equivalent under the stabilizer of Q1 u Q1*
  const nG=PG.length,nA=PA.length; const iG=new Map(PG.map((x,i)=>[x,i])), iA=new Map(PA.map((x,i)=>[x,i]));
  const repOf=x=>{ const a=canonPh(x), b=canonPh(rev(x)); return a<b?a:b; };
  const uf=new Int32Array(nG*nA).map((_,i)=>i); const find=x=>{ while(uf[x]!==x){ uf[x]=uf[uf[x]]; x=uf[x]; } return x; };
  const gens=stabilizerGenerators(Q1); rec.gens=gens.length;
  for(const f of gens){ const mapG=PG.map(x=>repOf(f(x))), mapA=PA.map(x=>repOf(f(x)));
    for(let gi=0;gi<nG;gi++) for(let ai=0;ai<nA;ai++){ let g2,a2; if(f.cs){ g2=iG.get(mapA[ai]); a2=iA.get(mapG[gi]); } else { g2=iG.get(mapG[gi]); a2=iA.get(mapA[ai]); }
      if(g2===undefined||a2===undefined) throw new Error("phantom image not in list"); const x=find(gi*nA+ai), y=find(g2*nA+a2); if(x!==y) uf[x]=y; } }
  let cacheY1=-1, cacheC=null, orbNo=-1;
  for(let gi=0;gi<PG.length;gi++){ for(let ai=0;ai<PA.length;ai++){ if(find(gi*nA+ai)!==gi*nA+ai) continue; orbNo++; if(orbNo%SPLIT_MOD!==SPLIT_RES) continue; T.phPairs++; rec.orbits=(rec.orbits||0)+1;
    const mg=MG[gi], ma=MA[ai]; const W=[]; for(let i=0;i<P1.length;i++) if(mg[i]&&ma[i]) W.push(P1[i]);
    let L2=cliquesIn(W); L2=L2.filter(q=>classOf(q.Q)<=c); rec.nQ2+=L2.length;
    // The words orthogonal to a clique pair are obtained by successive filtering; pairs sharing y1 (then y2) are
    // consecutive in L2, so the first filters are shared.  All filters keep the order of the source list.
    let lastY1=-1, lastY2=-1, N1=null, N2=null;
    for(const q2 of L2){ const U2=[...q2.Q,...q2.Qs]; const y1=q2.Q[0], y2=q2.Q[1];
      if(y1!==lastY1){ N1=filt(W,[y1,q2.Qs[0]]); lastY1=y1; lastY2=-1; }
      if(y2!==lastY2){ N2=filt(N1,[y2,q2.Qs[1]]); lastY2=y2; }
      const W3=filt(N2,[q2.Q[2],q2.Qs[2],q2.Q[3],q2.Qs[3]]);
      let C2=null;
      let L3=cliquesIn(W3).filter(q=>q.key>q2.key); L3=L3.filter(q=>classOf(q.Q)<=c); rec.nQ3+=L3.length;
      for(const q3 of L3){ const U3=[...q3.Q,...q3.Qs];
        const W4=filt(W3,U3); let C3=null;
        let L4=cliquesIn(W4).filter(q=>q.key>q3.key); L4=L4.filter(q=>classOf(q.Q)<=c); rec.nQ4+=L4.length;
        for(const q4 of L4){
          if(C2===null){ if(cacheY1!==y1){ cacheC=filt(C1,[y1,q2.Qs[0]]); cacheY1=y1; } C2=filt(cacheC,[q2.Q[1],q2.Qs[1],q2.Q[2],q2.Qs[2],q2.Q[3],q2.Qs[3]]); }
          if(C3===null) C3=filt(C2,U3);
          const cands=filt(C3,[...q4.Q,...q4.Qs]);   // = words of C1 orthogonal to all 24 words, in the order of C1
          const r=finalTest(cands,NEED); rec.finals++; if(r.best>rec.maxBest) rec.maxBest=r.best; if(r.aborted){ T.aborted++; rec.aborted=(rec.aborted||0)+1; }
          if(r.best>=NEED){ rec.hits++; console.log("HIT",c,JSON.stringify({Q1:Q1.map(str),Q2:q2.Q.map(str),Q3:q3.Q.map(str),Q4:q4.Q.map(str),set:r.set.map(str)})); }
        } } }
  } }
  rec.ms=Date.now()-t0; out.push(rec); if(verbose) console.log(JSON.stringify(rec)); fs.appendFileSync(__dirname+`/${RUN}/log_${s}_${e}${SUF}.jsonl`,JSON.stringify(rec)+'\n');
  T.nQ2+=rec.nQ2; T.nQ3+=rec.nQ3; T.nQ4+=rec.nQ4; T.finals+=rec.finals; T.hits+=rec.hits; if(rec.maxBest>T.maxBest) T.maxBest=rec.maxBest;
}
console.log("SUMMARY",s,e,JSON.stringify(T));
fs.writeFileSync(__dirname+`/${RUN}/chain_${s}_${e}${SUF}.json`,JSON.stringify({range:[s,e],T,out}));
'''
JS_FILES['chain6.js'] = r'''// Exhaustive chain search.  usage: node chain6.js <startClass> <endClass> [v]   (env RUN=dir, NEED=13, SPLIT=res/mod)
// For each class of exchanged clique pair (Q1,Q1*): for each pair of class-monochrome "phantom" words
// (s_G,s_A) orthogonal to Q1,Q1*: enumerate chains of further exchanged clique pairs Q2<Q3<Q4 orthogonal to
// everything chosen so far and to the phantoms and their reversals; for every 4-chain test exhaustively
// whether 13 further RC pairs exist.
const fs=require('fs');
const {classes,buildQ1,cand1,agree,rev,gcw,str}=require('./lib.js');
const s=+process.argv[2], e=Math.min(+process.argv[3],classes.length), verbose=!!process.argv[4];
const FULL=0x55555555;
// ---- class index of an exchanged clique pair (same canonical form as level1.js) ----
const {perms}=require('./lib.js');
const pidx=new Map(perms.map((p,i)=>[p.join(""),i])); const pinv=p=>{const q=[0,0,0,0]; p.forEach((v,i)=>q[v]=i); return q;}; const pcomp=(p,q)=>p.map((_,i)=>p[q[i]]);
const subs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]; const smasks=subs.map(x=>(1<<x[0])|(1<<x[1])); const midx=new Map(smasks.map((m,i)=>[m,i]));
const pimg=(p,m)=>{let r=0; for(let i=0;i<4;i++) if(m>>i&1) r|=1<<p[i]; return r;};
const tid=(pi,si)=>pi*6+si;
const swapTab=new Uint8Array(144), clsTab=new Uint8Array(144), imgTab=[]; // imgTab[tau*2+cs][t] = cls(image)
for(let t=0;t<144;t++){ const Pm=perms[Math.floor(t/6)]; swapTab[t]=tid(pidx.get(pinv(Pm).join("")), midx.get(pimg(Pm,smasks[t%6]))); }
for(let t=0;t<144;t++) clsTab[t]=Math.min(t,swapTab[t]);
for(let ti=0;ti<24;ti++){ const tau=perms[ti]; for(const cs of [0,1]){ const tab=new Uint8Array(144); for(let t=0;t<144;t++){ const Pm=perms[Math.floor(t/6)]; const Qm=pcomp(pcomp(tau,Pm),pinv(tau)); let m=pimg(tau,smasks[t%6]); if(cs) m^=15; tab[t]=clsTab[tid(pidx.get(Qm.join("")),midx.get(m))]; } imgTab.push(tab); } }
const classIndex=new Map(classes.map((c,i)=>[c.join(","),i]));
for(const tab of imgTab) for(let t=0;t<144;t++) if(tab[t]!==tab[swapTab[t]]) throw new Error("image tables are not swap-invariant");   // justifies the cache below
const classCache=new Map();
function classOf(Q){ const types=new Array(8); for(let m=0;m<8;m++){ const Pm=[0,0,0,0]; let mask=0; for(let i=0;i<4;i++){ const L=(Q[i]>>>(2*m))&3; if(L>=2) mask|=1<<i; for(let j=0;j<4;j++) if(((Q[j]>>>(2*(15-m)))&3)===L) Pm[i]=j; } types[m]=tid(pidx.get(Pm.join("")),midx.get(mask)); }
  const ck=types.map(t=>clsTab[t]).sort((a,b)=>a-b).join(","); const hit=classCache.get(ck); if(hit!==undefined) return hit;   // the class depends only on the multiset of swap-classes of types
  let best=null; const im=new Array(8); for(const tab of imgTab){ for(let m=0;m<8;m++) im[m]=tab[types[m]]; im.sort((a,b)=>a-b); const k=im.join(","); if(best===null||k<best) best=k; }
  const idx=classIndex.get(best); if(idx===undefined) throw new Error("clique pair not in classification: "+best); classCache.set(ck,idx); return idx; }

const diffAll=(x,y)=>{const z=x^y; return ((z|(z>>>1))&FULL)===FULL;};

// ---- stabilizer of Q1 u Q1* inside the symmetry group, used only to merge equivalent phantom pairs ----
const VMAPS=[[0,1,2,3],[1,0,2,3],[0,1,3,2],[1,0,3,2]];
const letAt=(x,p)=>(x>>>(2*p))&3;
function makeElement(Q1,perm,cs,tau){ // perm: source position -> target position (commutes with reversal). returns apply function or null
  const invp=new Array(16); perm.forEach((q,p)=>invp[q]=p); const sig=new Array(16);
  for(let q=0;q<16;q++){ const p=invp[q]; let found=-1; for(let v=0;v<4;v++){ let ok=true; for(let i=0;i<4;i++){ let L=letAt(Q1[i],p); if(cs) L^=2; if(VMAPS[v][L]!==letAt(Q1[tau[i]],q)){ok=false;break;} } if(ok){found=v;break;} } if(found<0) return null; sig[q]=found; }
  for(let q=0;q<8;q++) if(sig[q]!==sig[15-q]) return null;
  const f=x=>{ let o=0; for(let p=0;p<16;p++){ let L=letAt(x,p); if(cs) L^=2; const q=perm[p]; o|=VMAPS[sig[q]][L]<<(2*q); } return o>>>0; };
  f.cs=cs; return f;
}
function typeOfPair(Q,m){ const Pm=[0,0,0,0]; let mask=0; for(let i=0;i<4;i++){ const L=letAt(Q[i],m); if(L>=2) mask|=1<<i; for(let j=0;j<4;j++) if(letAt(Q[j],15-m)===L) Pm[i]=j; } return tid(pidx.get(Pm.join("")),midx.get(mask)); }
function relabExact(t,tau,cs){ const Pm=perms[Math.floor(t/6)]; const Qm=pcomp(pcomp(tau,Pm),pinv(tau)); let m=pimg(tau,smasks[t%6]); if(cs) m^=15; return tid(pidx.get(Qm.join("")),midx.get(m)); }
function stabilizerGenerators(Q1){
  const gens=[]; const idp=[...Array(16).keys()], idt=[0,1,2,3]; const U=new Set([...Q1,...Q1.map(rev)]);
  const add=(perm,cs,tau)=>{ const f=makeElement(Q1,perm,cs,tau); if(!f) return false; for(const u of U) if(!U.has(f(u))) throw new Error("bad stabilizer element"); gens.push(f); return true; };
  for(let m=0;m<8;m++){ const p=idp.slice(); p[m]=15-m; p[15-m]=m; add(p,0,idt); }
  for(let m=0;m<8;m++) for(let n=m+1;n<8;n++){ let p=idp.slice(); p[m]=n;p[n]=m;p[15-m]=15-n;p[15-n]=15-m; add(p,0,idt); p=idp.slice(); p[m]=15-n;p[15-n]=m;p[15-m]=n;p[n]=15-m; add(p,0,idt); }
  const t=[]; for(let m=0;m<8;m++) t.push(typeOfPair(Q1,m));
  for(const tau of perms) for(const cs of [0,1]){ if(cs===0&&tau.join("")==="0123") continue;
    const used=new Array(8).fill(false); const p=new Array(16); let ok=true;
    for(let m=0;m<8&&ok;m++){ const u=relabExact(t[m],tau,cs); let hit=false;
      for(let n=0;n<8;n++){ if(used[n]) continue; if(t[n]===u){ used[n]=true; p[m]=n; p[15-m]=15-n; hit=true; break; } if(t[n]===swapTab[u]){ used[n]=true; p[m]=15-n; p[15-m]=n; hit=true; break; } }
      if(!hit) ok=false; }
    if(ok) add(p,cs,tau); }
  return gens;
}
function phantoms(U,cls){ // class-monochrome words agreeing 4 times with every word of U; cls 1 = GC (letters 2,3), 0 = AT (0,1)
  const base=cls?0xAAAAAAAA:0; const out=[];
  for(let m=0;m<65536;m++){ let x=base; for(let p=0;p<16;p++) if(m>>p&1) x|=1<<(2*p); x>>>=0; let ok=true; for(const u of U) if(agree(x,u)!==4){ok=false;break;} if(ok) out.push(x); }
  return out;
}
// For large lists the partners of y1 are looked up through buckets on positions 1..6: a Latin partner differs from y1
// at each of them, so only 3^6 = 729 of the 4096 buckets can contain one.
let COMPAT=null;
function compatTable(){ if(COMPAT) return COMPAT; COMPAT=new Array(4096);
  for(let key=0;key<4096;key++){ const out=new Uint16Array(729); let n=0;
    (function rec(p,acc){ if(p===6){ out[n++]=acc; return; } const a=(key>>>(2*p))&3; for(let l=0;l<4;l++) if(l!==a) rec(p+1,acc|(l<<(2*p))); })(0,0);
    COMPAT[key]=out; }
  return COMPAT; }
function bucketSort(arr){ const st=new Int32Array(4097); for(let i=0;i<arr.length;i++) st[((arr[i]>>>2)&0xFFF)+1]++; for(let k=0;k<4096;k++) st[k+1]+=st[k];
  const pos=st.slice(0,4096); const S=new Uint32Array(arr.length); for(let i=0;i<arr.length;i++){ const k=(arr[i]>>>2)&0xFFF; S[pos[k]++]=arr[i]; } return {S,st}; }
function cliquesIn(W,keep){   // keep(Q,key): optional filter applied before a pair is stored // all Latin 4-sets {y1..y4} in W with agree(y_i,rev y_j)=4 for all i,j (i=j prefiltered); each exchanged pair once (min(Q)<min(Q*))
  const set=new Set(W); const G=[[],[],[],[]]; for(const y of W) G[y&3].push(y); const res=[];
  const big=G[1].length>=1500||G[2].length>=1500; let G1,G2,st1=null,st2=null,CT=null;
  if(big){ const b1=bucketSort(G[1]), b2=bucketSort(G[2]); G1=b1.S; st1=b1.st; G2=b2.S; st2=b2.st; CT=compatTable(); }
  else { G1=Uint32Array.from(G[1]); G2=Uint32Array.from(G[2]); }
  const R1=G1.map(rev), R2=G2.map(rev);
  const n2=[], n3=[];
  for(const y1 of G[0]){ const r1=rev(y1); n2.length=0; n3.length=0;
    if(big){ const ck=CT[(y1>>>2)&0xFFF];
      for(let t=0;t<729;t++){ const k=ck[t]; for(let b=st1[k];b<st1[k+1];b++){ const z=y1^G1[b]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R1[b])===4) n2.push(b); } }
      if(!n2.length) continue;
      for(let t=0;t<729;t++){ const k=ck[t]; for(let d=st2[k];d<st2[k+1];d++){ const z=y1^G2[d]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R2[d])===4) n3.push(d); } }
    } else {
      for(let b=0;b<G1.length;b++){ const z=y1^G1[b]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R1[b])===4) n2.push(b); }
      if(!n2.length) continue;
      for(let d=0;d<G2.length;d++){ const z=y1^G2[d]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R2[d])===4) n3.push(d); }
    }
    for(const b of n2){ const y2=G1[b], r2=R1[b];
      for(const d of n3){ const y3=G2[d]; const z=y2^y3; if(((z|(z>>>1))&FULL)!==FULL) continue; if(agree(y3,r2)!==4) continue;
        const y4=(y1^y2^y3)>>>0; if(!set.has(y4)) continue; const r3=R2[d], r4=rev(y4);
        if(agree(y4,r1)!==4||agree(y4,r2)!==4||agree(y4,r3)!==4) continue;
        const Q=[y1,y2,y3,y4], Qs=[r1,r2,r3,r4]; const k=Math.min(...Q), ks=Math.min(...Qs); if(k>ks) continue; if(keep&&!keep(Q,k)) continue; res.push({Q,Qs,key:k}); } } }
  return res;
}
function finalTest(R, need){ // R: representatives (y<y*, agree(y,y*)<=4) of the candidate RC pairs orthogonal to all chosen cliques. Find max number of mutually compatible pairs (stop at need).
  const n=R.length; if(n<need) return {pairs:n,best:n<need?Math.min(n,need-1):0,exact:false};
  const revs=R.map(rev); const comp=[]; for(let a=0;a<n;a++) comp.push(new Uint8Array(n));
  for(let a=0;a<n;a++) for(let b=a+1;b<n;b++) if(agree(R[a],R[b])<=4&&agree(R[a],revs[b])<=4){comp[a][b]=1;comp[b][a]=1;}
  let best=0, nodes=0, aborted=false, bestSet=null;
  (function bb(cur,cand){ if(aborted) return; if(++nodes>2e8){aborted=true;return;} if(cur.length>best){best=cur.length;bestSet=cur.slice();} if(best>=need||cur.length+cand.length<=best) return;
    const classesC=[]; for(const v of cand){ let placed=false; for(const c of classesC){ let okc=true; for(const u of c) if(comp[v][u]){okc=false;break;} if(okc){c.push(v);placed=true;break;} } if(!placed) classesC.push([v]); }
    const order=[],col=[]; let k=0; for(const c of classesC){k++; for(const v of c){order.push(v);col.push(k);} }
    for(let t=order.length-1;t>=0;t--){ if(cur.length+col[t]<=best) return; const v=order[t]; const nc=[]; for(let q=0;q<t;q++) if(comp[v][order[q]]) nc.push(order[q]); cur.push(v); bb(cur,nc); cur.pop(); if(best>=need||aborted) return; }
  })([],[...Array(n).keys()]);
  return {pairs:n,best,aborted,exact:true,set:best>=need?bestSet.map(i=>R[i]):null};
}
const RUN=process.env.RUN||'runs5';
const NEED=+(process.env.NEED||13);                       // 13 extra pairs = a 29-pair code; NEED=12 exhibits 28-pair codes
const [SPLIT_RES,SPLIT_MOD]=(process.env.SPLIT||'0/1').split('/').map(Number);   // process only phantom-pair orbits = RES mod MOD
const SUF=SPLIT_MOD>1?`_s${SPLIT_RES}of${SPLIT_MOD}`:'';
function filt(src,words){ const out=[]; const n=src.length, k=words.length; for(let i=0;i<n;i++){ const y=src[i]; let ok=true; for(let j=0;j<k;j++) if(agree(y,words[j])!==4){ok=false;break;} if(ok) out.push(y); } return out; }
const out=[]; let T={classes:0,noPh:0,phPairs:0,nQ2:0,nQ3:0,nQ4:0,finals:0,maxBest:0,hits:0,aborted:0};
for(let c=s;c<e;c++){
  const t0=Date.now(); T.classes++;
  const Q1=buildQ1(classes[c]); const Q1s=Q1.map(rev); const U1=[...Q1,...Q1s];
  for(const w of Q1){ if(gcw(w)!=8) throw new Error("gc"); for(const v of Q1){ if(v!==w&&agree(v,w)!=0) throw new Error("latin"); if(agree(w,rev(v))!=4) throw new Error("selforth"); } }
  const canonPh=x=>{ x=x>>>0; return (x&1)?((x^0x55555555)>>>0):x; }; // complement inside the class so that position 0 has low bit 0
  const redPh=l=>l.filter(x=>(x&1)===0).filter(x=>x<=canonPh(rev(x)));   // one per orbit of {complement, reversal}
  const PG=redPh(phantoms(U1,1)), PA=redPh(phantoms(U1,0));
  const rec={c,PG:PG.length,PA:PA.length,nQ2:0,nQ3:0,nQ4:0,finals:0,maxBest:0,hits:0,aborted:0}; if(SPLIT_MOD>1) rec.split=SPLIT_RES+'/'+SPLIT_MOD;
  if(PG.length===0||PA.length===0){ T.noPh++; rec.ms=Date.now()-t0; out.push(rec); fs.appendFileSync(__dirname+`/${RUN}/log_${s}_${e}${SUF}.jsonl`,JSON.stringify(rec)+'\n'); if(verbose) console.log(JSON.stringify(rec)); continue; }
  const C1=Uint32Array.from(cand1(Q1));
  const P1=[]; for(const y of C1) if(agree(y,rev(y))===4) P1.push(y);
  // candidates for the extra RC pairs: one word y<y* per pair with agree(y,y*)<=4 (lists orthogonal to reversal-closed sets are reversal-closed)
  const R1=[]; for(const y of C1){ const r=rev(y); if(y<r&&agree(y,r)<=4) R1.push(y); }
  const okMask=l=>l.map(sx=>{const sr=rev(sx); const m=new Uint8Array(P1.length); for(let i=0;i<P1.length;i++){ const y=P1[i]; if(agree(y,sx)===4&&agree(y,sr)===4) m[i]=1; } return m;});
  const MG=okMask(PG), MA=okMask(PA);
  // merge phantom pairs equivalent under the stabilizer of Q1 u Q1*
  const nG=PG.length,nA=PA.length; const iG=new Map(PG.map((x,i)=>[x,i])), iA=new Map(PA.map((x,i)=>[x,i]));
  const repOf=x=>{ const a=canonPh(x), b=canonPh(rev(x)); return a<b?a:b; };
  const uf=new Int32Array(nG*nA).map((_,i)=>i); const find=x=>{ while(uf[x]!==x){ uf[x]=uf[uf[x]]; x=uf[x]; } return x; };
  const gens=stabilizerGenerators(Q1); rec.gens=gens.length;
  for(const f of gens){ const mapG=PG.map(x=>repOf(f(x))), mapA=PA.map(x=>repOf(f(x)));
    for(let gi=0;gi<nG;gi++) for(let ai=0;ai<nA;ai++){ let g2,a2; if(f.cs){ g2=iG.get(mapA[ai]); a2=iA.get(mapG[gi]); } else { g2=iG.get(mapG[gi]); a2=iA.get(mapA[ai]); }
      if(g2===undefined||a2===undefined) throw new Error("phantom image not in list"); const x=find(gi*nA+ai), y=find(g2*nA+a2); if(x!==y) uf[x]=y; } }
  let cacheY1=-1, cacheC=null, orbNo=-1;
  for(let gi=0;gi<PG.length;gi++){ for(let ai=0;ai<PA.length;ai++){ if(find(gi*nA+ai)!==gi*nA+ai) continue; orbNo++; if(orbNo%SPLIT_MOD!==SPLIT_RES) continue; T.phPairs++; rec.orbits=(rec.orbits||0)+1;
    const mg=MG[gi], ma=MA[ai]; const W=[]; for(let i=0;i<P1.length;i++) if(mg[i]&&ma[i]) W.push(P1[i]);
    const L2=cliquesIn(W,Q=>classOf(Q)<=c); rec.nQ2+=L2.length;
    // The words orthogonal to a clique pair are obtained by successive filtering; pairs sharing y1 (then y2) are
    // consecutive in L2, so the first filters are shared.  All filters keep the order of the source list.
    let lastY1=-1, lastY2=-1, N1=null, N2=null;
    for(const q2 of L2){ const U2=[...q2.Q,...q2.Qs]; const y1=q2.Q[0], y2=q2.Q[1];
      if(y1!==lastY1){ N1=filt(W,[y1,q2.Qs[0]]); lastY1=y1; lastY2=-1; }
      if(y2!==lastY2){ N2=filt(N1,[y2,q2.Qs[1]]); lastY2=y2; }
      const k2=q2.key; const W3=filt(N2,[q2.Q[2],q2.Qs[2],q2.Q[3],q2.Qs[3]]).filter(y=>y>k2&&rev(y)>k2);   // later pairs have larger key: all their 8 words exceed k2
      let C2=null;
      const L3=cliquesIn(W3,(Q,k)=>k>k2&&classOf(Q)<=c); rec.nQ3+=L3.length;
      for(const q3 of L3){ const U3=[...q3.Q,...q3.Qs];
        const k3=q3.key; const W4=filt(W3,U3).filter(y=>y>k3&&rev(y)>k3); let C3=null;
        const L4=cliquesIn(W4,(Q,k)=>k>k3&&classOf(Q)<=c); rec.nQ4+=L4.length;
        for(const q4 of L4){
          if(C2===null){ if(cacheY1!==y1){ cacheC=filt(R1,[y1,q2.Qs[0]]); cacheY1=y1; } C2=filt(cacheC,[q2.Q[1],q2.Qs[1],q2.Q[2],q2.Qs[2],q2.Q[3],q2.Qs[3]]); }
          if(C3===null) C3=filt(C2,U3);
          const reps=filt(C3,[...q4.Q,...q4.Qs]);   // = representatives of the candidate pairs orthogonal to all 24 words, in the order of C1
          const r=finalTest(reps,NEED); rec.finals++; if(r.best>rec.maxBest) rec.maxBest=r.best; if(r.aborted){ T.aborted++; rec.aborted=(rec.aborted||0)+1; }
          if(r.best>=NEED){ rec.hits++; console.log("HIT",c,JSON.stringify({Q1:Q1.map(str),Q2:q2.Q.map(str),Q3:q3.Q.map(str),Q4:q4.Q.map(str),set:r.set.map(str)})); }
        } } }
  } }
  rec.ms=Date.now()-t0; out.push(rec); if(verbose) console.log(JSON.stringify(rec)); fs.appendFileSync(__dirname+`/${RUN}/log_${s}_${e}${SUF}.jsonl`,JSON.stringify(rec)+'\n');
  T.nQ2+=rec.nQ2; T.nQ3+=rec.nQ3; T.nQ4+=rec.nQ4; T.finals+=rec.finals; T.hits+=rec.hits; if(rec.maxBest>T.maxBest) T.maxBest=rec.maxBest;
}
console.log("SUMMARY",s,e,JSON.stringify(T));
fs.writeFileSync(__dirname+`/${RUN}/chain_${s}_${e}${SUF}.json`,JSON.stringify({range:[s,e],T,out}));
'''
JS_FILES['chain7.js'] = r'''// Exhaustive chain search.  usage: node chain7.js <startClass> <endClass> [v]   (env RUN=dir, NEED=13, SPLIT=res/mod)
// For each class of exchanged clique pair (Q1,Q1*): for each pair of class-monochrome "phantom" words
// (s_G,s_A) orthogonal to Q1,Q1*: enumerate chains of further exchanged clique pairs Q2<Q3<Q4 orthogonal to
// everything chosen so far and to the phantoms and their reversals; for every 4-chain test exhaustively
// whether 13 further RC pairs exist.
const fs=require('fs');
const {classes,buildQ1,cand1,agree,rev,gcw,str}=require('./lib.js');
const s=+process.argv[2], e=Math.min(+process.argv[3],classes.length), verbose=!!process.argv[4];
const FULL=0x55555555;
// ---- class index of an exchanged clique pair (same canonical form as level1.js) ----
const {perms}=require('./lib.js');
const pidx=new Map(perms.map((p,i)=>[p.join(""),i])); const pinv=p=>{const q=[0,0,0,0]; p.forEach((v,i)=>q[v]=i); return q;}; const pcomp=(p,q)=>p.map((_,i)=>p[q[i]]);
const subs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]; const smasks=subs.map(x=>(1<<x[0])|(1<<x[1])); const midx=new Map(smasks.map((m,i)=>[m,i]));
const pimg=(p,m)=>{let r=0; for(let i=0;i<4;i++) if(m>>i&1) r|=1<<p[i]; return r;};
const tid=(pi,si)=>pi*6+si;
const swapTab=new Uint8Array(144), clsTab=new Uint8Array(144), imgTab=[]; // imgTab[tau*2+cs][t] = cls(image)
for(let t=0;t<144;t++){ const Pm=perms[Math.floor(t/6)]; swapTab[t]=tid(pidx.get(pinv(Pm).join("")), midx.get(pimg(Pm,smasks[t%6]))); }
for(let t=0;t<144;t++) clsTab[t]=Math.min(t,swapTab[t]);
for(let ti=0;ti<24;ti++){ const tau=perms[ti]; for(const cs of [0,1]){ const tab=new Uint8Array(144); for(let t=0;t<144;t++){ const Pm=perms[Math.floor(t/6)]; const Qm=pcomp(pcomp(tau,Pm),pinv(tau)); let m=pimg(tau,smasks[t%6]); if(cs) m^=15; tab[t]=clsTab[tid(pidx.get(Qm.join("")),midx.get(m))]; } imgTab.push(tab); } }
const classIndex=new Map(classes.map((c,i)=>[c.join(","),i]));
for(const tab of imgTab) for(let t=0;t<144;t++) if(tab[t]!==tab[swapTab[t]]) throw new Error("image tables are not swap-invariant");   // justifies the cache below
const classCache=new Map();
function classOf(Q){ const types=new Array(8); for(let m=0;m<8;m++){ const Pm=[0,0,0,0]; let mask=0; for(let i=0;i<4;i++){ const L=(Q[i]>>>(2*m))&3; if(L>=2) mask|=1<<i; for(let j=0;j<4;j++) if(((Q[j]>>>(2*(15-m)))&3)===L) Pm[i]=j; } types[m]=tid(pidx.get(Pm.join("")),midx.get(mask)); }
  const ck=types.map(t=>clsTab[t]).sort((a,b)=>a-b).join(","); const hit=classCache.get(ck); if(hit!==undefined) return hit;   // the class depends only on the multiset of swap-classes of types
  let best=null; const im=new Array(8); for(const tab of imgTab){ for(let m=0;m<8;m++) im[m]=tab[types[m]]; im.sort((a,b)=>a-b); const k=im.join(","); if(best===null||k<best) best=k; }
  const idx=classIndex.get(best); if(idx===undefined) throw new Error("clique pair not in classification: "+best); classCache.set(ck,idx); return idx; }

const diffAll=(x,y)=>{const z=x^y; return ((z|(z>>>1))&FULL)===FULL;};

// ---- stabilizer of Q1 u Q1* inside the symmetry group, used only to merge equivalent phantom pairs ----
const VMAPS=[[0,1,2,3],[1,0,2,3],[0,1,3,2],[1,0,3,2]];
const letAt=(x,p)=>(x>>>(2*p))&3;
function makeElement(Q1,perm,cs,tau){ // perm: source position -> target position (commutes with reversal). returns apply function or null
  const invp=new Array(16); perm.forEach((q,p)=>invp[q]=p); const sig=new Array(16);
  for(let q=0;q<16;q++){ const p=invp[q]; let found=-1; for(let v=0;v<4;v++){ let ok=true; for(let i=0;i<4;i++){ let L=letAt(Q1[i],p); if(cs) L^=2; if(VMAPS[v][L]!==letAt(Q1[tau[i]],q)){ok=false;break;} } if(ok){found=v;break;} } if(found<0) return null; sig[q]=found; }
  for(let q=0;q<8;q++) if(sig[q]!==sig[15-q]) return null;
  const f=x=>{ let o=0; for(let p=0;p<16;p++){ let L=letAt(x,p); if(cs) L^=2; const q=perm[p]; o|=VMAPS[sig[q]][L]<<(2*q); } return o>>>0; };
  f.cs=cs; return f;
}
function typeOfPair(Q,m){ const Pm=[0,0,0,0]; let mask=0; for(let i=0;i<4;i++){ const L=letAt(Q[i],m); if(L>=2) mask|=1<<i; for(let j=0;j<4;j++) if(letAt(Q[j],15-m)===L) Pm[i]=j; } return tid(pidx.get(Pm.join("")),midx.get(mask)); }
function relabExact(t,tau,cs){ const Pm=perms[Math.floor(t/6)]; const Qm=pcomp(pcomp(tau,Pm),pinv(tau)); let m=pimg(tau,smasks[t%6]); if(cs) m^=15; return tid(pidx.get(Qm.join("")),midx.get(m)); }
function stabilizerGenerators(Q1){
  const gens=[]; const idp=[...Array(16).keys()], idt=[0,1,2,3]; const U=new Set([...Q1,...Q1.map(rev)]);
  const add=(perm,cs,tau)=>{ const f=makeElement(Q1,perm,cs,tau); if(!f) return false; for(const u of U) if(!U.has(f(u))) throw new Error("bad stabilizer element"); gens.push(f); return true; };
  for(let m=0;m<8;m++){ const p=idp.slice(); p[m]=15-m; p[15-m]=m; add(p,0,idt); }
  for(let m=0;m<8;m++) for(let n=m+1;n<8;n++){ let p=idp.slice(); p[m]=n;p[n]=m;p[15-m]=15-n;p[15-n]=15-m; add(p,0,idt); p=idp.slice(); p[m]=15-n;p[15-n]=m;p[15-m]=n;p[n]=15-m; add(p,0,idt); }
  const t=[]; for(let m=0;m<8;m++) t.push(typeOfPair(Q1,m));
  for(const tau of perms) for(const cs of [0,1]){ if(cs===0&&tau.join("")==="0123") continue;
    const used=new Array(8).fill(false); const p=new Array(16); let ok=true;
    for(let m=0;m<8&&ok;m++){ const u=relabExact(t[m],tau,cs); let hit=false;
      for(let n=0;n<8;n++){ if(used[n]) continue; if(t[n]===u){ used[n]=true; p[m]=n; p[15-m]=15-n; hit=true; break; } if(t[n]===swapTab[u]){ used[n]=true; p[m]=15-n; p[15-m]=n; hit=true; break; } }
      if(!hit) ok=false; }
    if(ok) add(p,cs,tau); }
  return gens;
}
function phantoms(U,cls){ // class-monochrome words agreeing 4 times with every word of U; cls 1 = GC (letters 2,3), 0 = AT (0,1)
  const base=cls?0xAAAAAAAA:0; const out=[];
  for(let m=0;m<65536;m++){ let x=base; for(let p=0;p<16;p++) if(m>>p&1) x|=1<<(2*p); x>>>=0; let ok=true; for(const u of U) if(agree(x,u)!==4){ok=false;break;} if(ok) out.push(x); }
  return out;
}
// For large lists the partners of y1 are looked up through buckets on positions 1..6: a Latin partner differs from y1
// at each of them, so only 3^6 = 729 of the 4096 buckets can contain one.
let COMPAT=null;
function compatTable(){ if(COMPAT) return COMPAT; COMPAT=new Array(4096);
  for(let key=0;key<4096;key++){ const out=new Uint16Array(729); let n=0;
    (function rec(p,acc){ if(p===6){ out[n++]=acc; return; } const a=(key>>>(2*p))&3; for(let l=0;l<4;l++) if(l!==a) rec(p+1,acc|(l<<(2*p))); })(0,0);
    COMPAT[key]=out; }
  return COMPAT; }
function bucketSort(arr){ const st=new Int32Array(4097); for(let i=0;i<arr.length;i++) st[((arr[i]>>>2)&0xFFF)+1]++; for(let k=0;k<4096;k++) st[k+1]+=st[k];
  const pos=st.slice(0,4096); const S=new Uint32Array(arr.length); for(let i=0;i<arr.length;i++){ const k=(arr[i]>>>2)&0xFFF; S[pos[k]++]=arr[i]; } return {S,st}; }
function cliquesIn(W,keep,ctx){   // keep(Q,key): optional filter applied before a pair is stored; ctx: if given, receives the partner lists for cliquesSub
  const set=new Set(W); const G=[[],[],[],[]]; for(const y of W) G[y&3].push(y); const res=[];
  const big=G[1].length>=1500||G[2].length>=1500; let G1,G2,st1=null,st2=null,CT=null;
  if(big){ const b1=bucketSort(G[1]), b2=bucketSort(G[2]); G1=b1.S; st1=b1.st; G2=b2.S; st2=b2.st; CT=compatTable(); }
  else { G1=Uint32Array.from(G[1]); G2=Uint32Array.from(G[2]); }
  const R1=G1.map(rev), R2=G2.map(rev);
  if(ctx){ ctx.G0=G[0]; ctx.G1=G1; ctx.G2=G2; ctx.R1=R1; ctx.R2=R2; ctx.adj1=new Array(G[0].length); ctx.adj2=new Array(G[0].length);
    ctx.index=new Map(); G[0].forEach((y,i)=>ctx.index.set(y,i)); G1.forEach((y,i)=>ctx.index.set(y,i)); G2.forEach((y,i)=>ctx.index.set(y,i)); G[3].forEach((y,i)=>ctx.index.set(y,i));
    ctx.mark=[new Uint8Array(G[0].length),new Uint8Array(G1.length),new Uint8Array(G2.length),new Uint8Array(G[3].length)]; }
  const n2=[], n3=[]; let i0=-1;
  for(const y1 of G[0]){ const r1=rev(y1); n2.length=0; n3.length=0; i0++;
    if(big){ const ck=CT[(y1>>>2)&0xFFF];
      for(let t=0;t<729;t++){ const k=ck[t]; for(let b=st1[k];b<st1[k+1];b++){ const z=y1^G1[b]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R1[b])===4) n2.push(b); } }
      if(n2.length) for(let t=0;t<729;t++){ const k=ck[t]; for(let d=st2[k];d<st2[k+1];d++){ const z=y1^G2[d]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R2[d])===4) n3.push(d); } }
    } else {
      for(let b=0;b<G1.length;b++){ const z=y1^G1[b]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R1[b])===4) n2.push(b); }
      if(n2.length) for(let d=0;d<G2.length;d++){ const z=y1^G2[d]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R2[d])===4) n3.push(d); }
    }
    if(ctx){ ctx.adj1[i0]=Int32Array.from(n2); ctx.adj2[i0]=Int32Array.from(n3); }
    if(!n2.length) continue;
    for(const b of n2){ const y2=G1[b], r2=R1[b];
      for(const d of n3){ const y3=G2[d]; const z=y2^y3; if(((z|(z>>>1))&FULL)!==FULL) continue; if(agree(y3,r2)!==4) continue;
        const y4=(y1^y2^y3)>>>0; if(!set.has(y4)) continue; const r3=R2[d], r4=rev(y4);
        if(agree(y4,r1)!==4||agree(y4,r2)!==4||agree(y4,r3)!==4) continue;
        const Q=[y1,y2,y3,y4], Qs=[r1,r2,r3,r4]; const k=Math.min(...Q), ks=Math.min(...Qs); if(k>ks) continue; if(keep&&!keep(Q,k)) continue; res.push({Q,Qs,key:k}); } } }
  return res;
}
// Same enumeration inside a subset S of the list W that produced ctx: the partners of y1 inside S are the stored partners of y1 that lie in S.
function cliquesSub(ctx,S,keep){ const res=[]; const {G0,G1,G2,R1,R2,adj1,adj2,index,mark}=ctx; const l0=[];
  for(const y of S){ const i=index.get(y); mark[y&3][i]=1; if((y&3)===0) l0.push(i); }
  const m1=mark[1], m2=mark[2], m3=mark[3]; const n2=[], n3=[];
  for(const i of l0){ const a1=adj1[i]; n2.length=0; for(let t=0;t<a1.length;t++) if(m1[a1[t]]) n2.push(a1[t]); if(!n2.length) continue;
    const a2=adj2[i]; n3.length=0; for(let t=0;t<a2.length;t++) if(m2[a2[t]]) n3.push(a2[t]); if(!n3.length) continue;
    const y1=G0[i], r1=rev(y1);
    for(const b of n2){ const y2=G1[b], r2=R1[b];
      for(const d of n3){ const y3=G2[d]; const z=y2^y3; if(((z|(z>>>1))&FULL)!==FULL) continue; if(agree(y3,r2)!==4) continue;
        const y4=(y1^y2^y3)>>>0; const i4=index.get(y4); if(i4===undefined||!m3[i4]) continue; const r3=R2[d], r4=rev(y4);
        if(agree(y4,r1)!==4||agree(y4,r2)!==4||agree(y4,r3)!==4) continue;
        const Q=[y1,y2,y3,y4], Qs=[r1,r2,r3,r4]; const k=Math.min(...Q), ks=Math.min(...Qs); if(k>ks) continue; if(keep&&!keep(Q,k)) continue; res.push({Q,Qs,key:k}); } } }
  for(const y of S) mark[y&3][index.get(y)]=0;
  return res;
}
function finalTest(R, need){ // R: representatives (y<y*, agree(y,y*)<=4) of the candidate RC pairs orthogonal to all chosen cliques. Find max number of mutually compatible pairs (stop at need).
  const n=R.length; if(n<need) return {pairs:n,best:n<need?Math.min(n,need-1):0,exact:false};
  const revs=R.map(rev); const comp=[]; for(let a=0;a<n;a++) comp.push(new Uint8Array(n));
  for(let a=0;a<n;a++) for(let b=a+1;b<n;b++) if(agree(R[a],R[b])<=4&&agree(R[a],revs[b])<=4){comp[a][b]=1;comp[b][a]=1;}
  let best=0, nodes=0, aborted=false, bestSet=null;
  (function bb(cur,cand){ if(aborted) return; if(++nodes>2e8){aborted=true;return;} if(cur.length>best){best=cur.length;bestSet=cur.slice();} if(best>=need||cur.length+cand.length<=best) return;
    const classesC=[]; for(const v of cand){ let placed=false; for(const c of classesC){ let okc=true; for(const u of c) if(comp[v][u]){okc=false;break;} if(okc){c.push(v);placed=true;break;} } if(!placed) classesC.push([v]); }
    const order=[],col=[]; let k=0; for(const c of classesC){k++; for(const v of c){order.push(v);col.push(k);} }
    for(let t=order.length-1;t>=0;t--){ if(cur.length+col[t]<=best) return; const v=order[t]; const nc=[]; for(let q=0;q<t;q++) if(comp[v][order[q]]) nc.push(order[q]); cur.push(v); bb(cur,nc); cur.pop(); if(best>=need||aborted) return; }
  })([],[...Array(n).keys()]);
  return {pairs:n,best,aborted,exact:true,set:best>=need?bestSet.map(i=>R[i]):null};
}
const RUN=process.env.RUN||'runs5';
const NEED=+(process.env.NEED||13);                       // 13 extra pairs = a 29-pair code; NEED=12 exhibits 28-pair codes
const [SPLIT_RES,SPLIT_MOD]=(process.env.SPLIT||'0/1').split('/').map(Number);   // process only phantom-pair orbits = RES mod MOD
const SUF=SPLIT_MOD>1?`_s${SPLIT_RES}of${SPLIT_MOD}`:'';
function filt(src,words){ const out=[]; const n=src.length, k=words.length; for(let i=0;i<n;i++){ const y=src[i]; let ok=true; for(let j=0;j<k;j++) if(agree(y,words[j])!==4){ok=false;break;} if(ok) out.push(y); } return out; }
const out=[]; let T={classes:0,noPh:0,phPairs:0,nQ2:0,nQ3:0,nQ4:0,finals:0,maxBest:0,hits:0,aborted:0};
for(let c=s;c<e;c++){
  const t0=Date.now(); T.classes++;
  const Q1=buildQ1(classes[c]); const Q1s=Q1.map(rev); const U1=[...Q1,...Q1s];
  for(const w of Q1){ if(gcw(w)!=8) throw new Error("gc"); for(const v of Q1){ if(v!==w&&agree(v,w)!=0) throw new Error("latin"); if(agree(w,rev(v))!=4) throw new Error("selforth"); } }
  const canonPh=x=>{ x=x>>>0; return (x&1)?((x^0x55555555)>>>0):x; }; // complement inside the class so that position 0 has low bit 0
  const redPh=l=>l.filter(x=>(x&1)===0).filter(x=>x<=canonPh(rev(x)));   // one per orbit of {complement, reversal}
  const PG=redPh(phantoms(U1,1)), PA=redPh(phantoms(U1,0));
  const rec={c,PG:PG.length,PA:PA.length,nQ2:0,nQ3:0,nQ4:0,finals:0,maxBest:0,hits:0,aborted:0}; if(SPLIT_MOD>1) rec.split=SPLIT_RES+'/'+SPLIT_MOD;
  if(PG.length===0||PA.length===0){ T.noPh++; rec.ms=Date.now()-t0; out.push(rec); fs.appendFileSync(__dirname+`/${RUN}/log_${s}_${e}${SUF}.jsonl`,JSON.stringify(rec)+'\n'); if(verbose) console.log(JSON.stringify(rec)); continue; }
  const C1=Uint32Array.from(cand1(Q1));
  const P1=[]; for(const y of C1) if(agree(y,rev(y))===4) P1.push(y);
  // candidates for the extra RC pairs: one word y<y* per pair with agree(y,y*)<=4 (lists orthogonal to reversal-closed sets are reversal-closed)
  const R1=[]; for(const y of C1){ const r=rev(y); if(y<r&&agree(y,r)<=4) R1.push(y); }
  const okMask=l=>l.map(sx=>{const sr=rev(sx); const m=new Uint8Array(P1.length); for(let i=0;i<P1.length;i++){ const y=P1[i]; if(agree(y,sx)===4&&agree(y,sr)===4) m[i]=1; } return m;});
  const MG=okMask(PG), MA=okMask(PA);
  // merge phantom pairs equivalent under the stabilizer of Q1 u Q1*
  const nG=PG.length,nA=PA.length; const iG=new Map(PG.map((x,i)=>[x,i])), iA=new Map(PA.map((x,i)=>[x,i]));
  const repOf=x=>{ const a=canonPh(x), b=canonPh(rev(x)); return a<b?a:b; };
  const uf=new Int32Array(nG*nA).map((_,i)=>i); const find=x=>{ while(uf[x]!==x){ uf[x]=uf[uf[x]]; x=uf[x]; } return x; };
  const gens=stabilizerGenerators(Q1); rec.gens=gens.length;
  for(const f of gens){ const mapG=PG.map(x=>repOf(f(x))), mapA=PA.map(x=>repOf(f(x)));
    for(let gi=0;gi<nG;gi++) for(let ai=0;ai<nA;ai++){ let g2,a2; if(f.cs){ g2=iG.get(mapA[ai]); a2=iA.get(mapG[gi]); } else { g2=iG.get(mapG[gi]); a2=iA.get(mapA[ai]); }
      if(g2===undefined||a2===undefined) throw new Error("phantom image not in list"); const x=find(gi*nA+ai), y=find(g2*nA+a2); if(x!==y) uf[x]=y; } }
  let cacheY1=-1, cacheC=null, orbNo=-1;
  for(let gi=0;gi<PG.length;gi++){ for(let ai=0;ai<PA.length;ai++){ if(find(gi*nA+ai)!==gi*nA+ai) continue; orbNo++; if(orbNo%SPLIT_MOD!==SPLIT_RES) continue; T.phPairs++; rec.orbits=(rec.orbits||0)+1;
    const mg=MG[gi], ma=MA[ai]; const W=[]; for(let i=0;i<P1.length;i++) if(mg[i]&&ma[i]) W.push(P1[i]);
    const ctx={}; const L2=cliquesIn(W,Q=>classOf(Q)<=c,ctx); rec.nQ2+=L2.length;
    // The words orthogonal to a clique pair are obtained by successive filtering; pairs sharing y1 (then y2) are
    // consecutive in L2, so the first filters are shared.  All filters keep the order of the source list.
    let lastY1=-1, lastY2=-1, N1=null, N2=null;
    for(const q2 of L2){ const U2=[...q2.Q,...q2.Qs]; const y1=q2.Q[0], y2=q2.Q[1];
      if(y1!==lastY1){ N1=filt(W,[y1,q2.Qs[0]]); lastY1=y1; lastY2=-1; }
      if(y2!==lastY2){ N2=filt(N1,[y2,q2.Qs[1]]); lastY2=y2; }
      const k2=q2.key; const W3=filt(N2,[q2.Q[2],q2.Qs[2],q2.Q[3],q2.Qs[3]]).filter(y=>y>k2&&rev(y)>k2);   // later pairs have larger key: all their 8 words exceed k2
      let C2=null;
      const L3=cliquesSub(ctx,W3,(Q,k)=>k>k2&&classOf(Q)<=c); rec.nQ3+=L3.length;
      for(const q3 of L3){ const U3=[...q3.Q,...q3.Qs];
        const k3=q3.key; const W4=filt(W3,U3).filter(y=>y>k3&&rev(y)>k3); let C3=null;
        const L4=cliquesSub(ctx,W4,(Q,k)=>k>k3&&classOf(Q)<=c); rec.nQ4+=L4.length;
        for(const q4 of L4){
          if(C2===null){ if(cacheY1!==y1){ cacheC=filt(R1,[y1,q2.Qs[0]]); cacheY1=y1; } C2=filt(cacheC,[q2.Q[1],q2.Qs[1],q2.Q[2],q2.Qs[2],q2.Q[3],q2.Qs[3]]); }
          if(C3===null) C3=filt(C2,U3);
          const reps=filt(C3,[...q4.Q,...q4.Qs]);   // = representatives of the candidate pairs orthogonal to all 24 words, in the order of C1
          const r=finalTest(reps,NEED); rec.finals++; if(r.best>rec.maxBest) rec.maxBest=r.best; if(r.aborted){ T.aborted++; rec.aborted=(rec.aborted||0)+1; }
          if(r.best>=NEED){ rec.hits++; console.log("HIT",c,JSON.stringify({Q1:Q1.map(str),Q2:q2.Q.map(str),Q3:q3.Q.map(str),Q4:q4.Q.map(str),set:r.set.map(str)})); }
        } } }
  } }
  rec.ms=Date.now()-t0; out.push(rec); if(verbose) console.log(JSON.stringify(rec)); fs.appendFileSync(__dirname+`/${RUN}/log_${s}_${e}${SUF}.jsonl`,JSON.stringify(rec)+'\n');
  T.nQ2+=rec.nQ2; T.nQ3+=rec.nQ3; T.nQ4+=rec.nQ4; T.finals+=rec.finals; T.hits+=rec.hits; if(rec.maxBest>T.maxBest) T.maxBest=rec.maxBest;
}
console.log("SUMMARY",s,e,JSON.stringify(T));
fs.writeFileSync(__dirname+`/${RUN}/chain_${s}_${e}${SUF}.json`,JSON.stringify({range:[s,e],T,out}));
'''
JS_FILES['chain8.js'] = r'''// Exhaustive chain search.  usage: node chain8.js <startClass> <endClass> [v]   (env RUN=dir, NEED=13, SPLIT=res/mod)
// For each class of exchanged clique pair (Q1,Q1*): for each pair of class-monochrome "phantom" words
// (s_G,s_A) orthogonal to Q1,Q1*: enumerate chains of further exchanged clique pairs Q2<Q3<Q4 orthogonal to
// everything chosen so far and to the phantoms and their reversals; for every 4-chain test exhaustively
// whether 13 further RC pairs exist.  Revision 8: the final clique search is a decision search (branches that cannot reach NEED
// are cut), so maxBest is only a lower bound for the clique number when it is below NEED (records carry mode:'dec').
const fs=require('fs');
const {classes,buildQ1,cand1,agree,rev,gcw,str}=require('./lib.js');
const s=+process.argv[2], e=Math.min(+process.argv[3],classes.length), verbose=!!process.argv[4];
const FULL=0x55555555;
// ---- class index of an exchanged clique pair (same canonical form as level1.js) ----
const {perms}=require('./lib.js');
const pidx=new Map(perms.map((p,i)=>[p.join(""),i])); const pinv=p=>{const q=[0,0,0,0]; p.forEach((v,i)=>q[v]=i); return q;}; const pcomp=(p,q)=>p.map((_,i)=>p[q[i]]);
const subs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]; const smasks=subs.map(x=>(1<<x[0])|(1<<x[1])); const midx=new Map(smasks.map((m,i)=>[m,i]));
const pimg=(p,m)=>{let r=0; for(let i=0;i<4;i++) if(m>>i&1) r|=1<<p[i]; return r;};
const tid=(pi,si)=>pi*6+si;
const swapTab=new Uint8Array(144), clsTab=new Uint8Array(144), imgTab=[]; // imgTab[tau*2+cs][t] = cls(image)
for(let t=0;t<144;t++){ const Pm=perms[Math.floor(t/6)]; swapTab[t]=tid(pidx.get(pinv(Pm).join("")), midx.get(pimg(Pm,smasks[t%6]))); }
for(let t=0;t<144;t++) clsTab[t]=Math.min(t,swapTab[t]);
for(let ti=0;ti<24;ti++){ const tau=perms[ti]; for(const cs of [0,1]){ const tab=new Uint8Array(144); for(let t=0;t<144;t++){ const Pm=perms[Math.floor(t/6)]; const Qm=pcomp(pcomp(tau,Pm),pinv(tau)); let m=pimg(tau,smasks[t%6]); if(cs) m^=15; tab[t]=clsTab[tid(pidx.get(Qm.join("")),midx.get(m))]; } imgTab.push(tab); } }
const classIndex=new Map(classes.map((c,i)=>[c.join(","),i]));
for(const tab of imgTab) for(let t=0;t<144;t++) if(tab[t]!==tab[swapTab[t]]) throw new Error("image tables are not swap-invariant");   // justifies the cache below
const classCache=new Map();
function classOf(Q){ const types=new Array(8); for(let m=0;m<8;m++){ const Pm=[0,0,0,0]; let mask=0; for(let i=0;i<4;i++){ const L=(Q[i]>>>(2*m))&3; if(L>=2) mask|=1<<i; for(let j=0;j<4;j++) if(((Q[j]>>>(2*(15-m)))&3)===L) Pm[i]=j; } types[m]=tid(pidx.get(Pm.join("")),midx.get(mask)); }
  const ck=types.map(t=>clsTab[t]).sort((a,b)=>a-b).join(","); const hit=classCache.get(ck); if(hit!==undefined) return hit;   // the class depends only on the multiset of swap-classes of types
  let best=null; const im=new Array(8); for(const tab of imgTab){ for(let m=0;m<8;m++) im[m]=tab[types[m]]; im.sort((a,b)=>a-b); const k=im.join(","); if(best===null||k<best) best=k; }
  const idx=classIndex.get(best); if(idx===undefined) throw new Error("clique pair not in classification: "+best); classCache.set(ck,idx); return idx; }

const diffAll=(x,y)=>{const z=x^y; return ((z|(z>>>1))&FULL)===FULL;};

// ---- stabilizer of Q1 u Q1* inside the symmetry group, used only to merge equivalent phantom pairs ----
const VMAPS=[[0,1,2,3],[1,0,2,3],[0,1,3,2],[1,0,3,2]];
const letAt=(x,p)=>(x>>>(2*p))&3;
function makeElement(Q1,perm,cs,tau){ // perm: source position -> target position (commutes with reversal). returns apply function or null
  const invp=new Array(16); perm.forEach((q,p)=>invp[q]=p); const sig=new Array(16);
  for(let q=0;q<16;q++){ const p=invp[q]; let found=-1; for(let v=0;v<4;v++){ let ok=true; for(let i=0;i<4;i++){ let L=letAt(Q1[i],p); if(cs) L^=2; if(VMAPS[v][L]!==letAt(Q1[tau[i]],q)){ok=false;break;} } if(ok){found=v;break;} } if(found<0) return null; sig[q]=found; }
  for(let q=0;q<8;q++) if(sig[q]!==sig[15-q]) return null;
  const f=x=>{ let o=0; for(let p=0;p<16;p++){ let L=letAt(x,p); if(cs) L^=2; const q=perm[p]; o|=VMAPS[sig[q]][L]<<(2*q); } return o>>>0; };
  f.cs=cs; return f;
}
function typeOfPair(Q,m){ const Pm=[0,0,0,0]; let mask=0; for(let i=0;i<4;i++){ const L=letAt(Q[i],m); if(L>=2) mask|=1<<i; for(let j=0;j<4;j++) if(letAt(Q[j],15-m)===L) Pm[i]=j; } return tid(pidx.get(Pm.join("")),midx.get(mask)); }
function relabExact(t,tau,cs){ const Pm=perms[Math.floor(t/6)]; const Qm=pcomp(pcomp(tau,Pm),pinv(tau)); let m=pimg(tau,smasks[t%6]); if(cs) m^=15; return tid(pidx.get(Qm.join("")),midx.get(m)); }
function stabilizerGenerators(Q1){
  const gens=[]; const idp=[...Array(16).keys()], idt=[0,1,2,3]; const U=new Set([...Q1,...Q1.map(rev)]);
  const add=(perm,cs,tau)=>{ const f=makeElement(Q1,perm,cs,tau); if(!f) return false; for(const u of U) if(!U.has(f(u))) throw new Error("bad stabilizer element"); gens.push(f); return true; };
  for(let m=0;m<8;m++){ const p=idp.slice(); p[m]=15-m; p[15-m]=m; add(p,0,idt); }
  for(let m=0;m<8;m++) for(let n=m+1;n<8;n++){ let p=idp.slice(); p[m]=n;p[n]=m;p[15-m]=15-n;p[15-n]=15-m; add(p,0,idt); p=idp.slice(); p[m]=15-n;p[15-n]=m;p[15-m]=n;p[n]=15-m; add(p,0,idt); }
  const t=[]; for(let m=0;m<8;m++) t.push(typeOfPair(Q1,m));
  for(const tau of perms) for(const cs of [0,1]){ if(cs===0&&tau.join("")==="0123") continue;
    const used=new Array(8).fill(false); const p=new Array(16); let ok=true;
    for(let m=0;m<8&&ok;m++){ const u=relabExact(t[m],tau,cs); let hit=false;
      for(let n=0;n<8;n++){ if(used[n]) continue; if(t[n]===u){ used[n]=true; p[m]=n; p[15-m]=15-n; hit=true; break; } if(t[n]===swapTab[u]){ used[n]=true; p[m]=15-n; p[15-m]=n; hit=true; break; } }
      if(!hit) ok=false; }
    if(ok) add(p,cs,tau); }
  return gens;
}
function phantoms(U,cls){ // class-monochrome words agreeing 4 times with every word of U; cls 1 = GC (letters 2,3), 0 = AT (0,1)
  const base=cls?0xAAAAAAAA:0; const out=[];
  for(let m=0;m<65536;m++){ let x=base; for(let p=0;p<16;p++) if(m>>p&1) x|=1<<(2*p); x>>>=0; let ok=true; for(const u of U) if(agree(x,u)!==4){ok=false;break;} if(ok) out.push(x); }
  return out;
}
// For large lists the partners of y1 are looked up through buckets on positions 1..6: a Latin partner differs from y1
// at each of them, so only 3^6 = 729 of the 4096 buckets can contain one.
let COMPAT=null;
function compatTable(){ if(COMPAT) return COMPAT; COMPAT=new Array(4096);
  for(let key=0;key<4096;key++){ const out=new Uint16Array(729); let n=0;
    (function rec(p,acc){ if(p===6){ out[n++]=acc; return; } const a=(key>>>(2*p))&3; for(let l=0;l<4;l++) if(l!==a) rec(p+1,acc|(l<<(2*p))); })(0,0);
    COMPAT[key]=out; }
  return COMPAT; }
function bucketSort(arr){ const st=new Int32Array(4097); for(let i=0;i<arr.length;i++) st[((arr[i]>>>2)&0xFFF)+1]++; for(let k=0;k<4096;k++) st[k+1]+=st[k];
  const pos=st.slice(0,4096); const S=new Uint32Array(arr.length); for(let i=0;i<arr.length;i++){ const k=(arr[i]>>>2)&0xFFF; S[pos[k]++]=arr[i]; } return {S,st}; }
function cliquesIn(W,keep,ctx){   // keep(Q,key): optional filter applied before a pair is stored; ctx: if given, receives the partner lists for cliquesSub
  const set=new Set(W); const G=[[],[],[],[]]; for(const y of W) G[y&3].push(y); const res=[];
  const big=G[1].length>=1500||G[2].length>=1500; let G1,G2,st1=null,st2=null,CT=null;
  if(big){ const b1=bucketSort(G[1]), b2=bucketSort(G[2]); G1=b1.S; st1=b1.st; G2=b2.S; st2=b2.st; CT=compatTable(); }
  else { G1=Uint32Array.from(G[1]); G2=Uint32Array.from(G[2]); }
  const R1=G1.map(rev), R2=G2.map(rev);
  if(ctx){ ctx.G0=G[0]; ctx.G1=G1; ctx.G2=G2; ctx.R1=R1; ctx.R2=R2; ctx.adj1=new Array(G[0].length); ctx.adj2=new Array(G[0].length);
    ctx.index=new Map(); G[0].forEach((y,i)=>ctx.index.set(y,i)); G1.forEach((y,i)=>ctx.index.set(y,i)); G2.forEach((y,i)=>ctx.index.set(y,i)); G[3].forEach((y,i)=>ctx.index.set(y,i));
    ctx.mark=[new Uint8Array(G[0].length),new Uint8Array(G1.length),new Uint8Array(G2.length),new Uint8Array(G[3].length)]; }
  const n2=[], n3=[]; let i0=-1;
  for(const y1 of G[0]){ const r1=rev(y1); n2.length=0; n3.length=0; i0++;
    if(big){ const ck=CT[(y1>>>2)&0xFFF];
      for(let t=0;t<729;t++){ const k=ck[t]; for(let b=st1[k];b<st1[k+1];b++){ const z=y1^G1[b]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R1[b])===4) n2.push(b); } }
      if(n2.length) for(let t=0;t<729;t++){ const k=ck[t]; for(let d=st2[k];d<st2[k+1];d++){ const z=y1^G2[d]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R2[d])===4) n3.push(d); } }
    } else {
      for(let b=0;b<G1.length;b++){ const z=y1^G1[b]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R1[b])===4) n2.push(b); }
      if(n2.length) for(let d=0;d<G2.length;d++){ const z=y1^G2[d]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R2[d])===4) n3.push(d); }
    }
    if(ctx){ ctx.adj1[i0]=Int32Array.from(n2); ctx.adj2[i0]=Int32Array.from(n3); }
    if(!n2.length) continue;
    for(const b of n2){ const y2=G1[b], r2=R1[b];
      for(const d of n3){ const y3=G2[d]; const z=y2^y3; if(((z|(z>>>1))&FULL)!==FULL) continue; if(agree(y3,r2)!==4) continue;
        const y4=(y1^y2^y3)>>>0; if(!set.has(y4)) continue; const r3=R2[d], r4=rev(y4);
        if(agree(y4,r1)!==4||agree(y4,r2)!==4||agree(y4,r3)!==4) continue;
        const Q=[y1,y2,y3,y4], Qs=[r1,r2,r3,r4]; const k=Math.min(...Q), ks=Math.min(...Qs); if(k>ks) continue; if(keep&&!keep(Q,k)) continue; res.push({Q,Qs,key:k}); } } }
  return res;
}
// Same enumeration inside a subset S of the list W that produced ctx: the partners of y1 inside S are the stored partners of y1 that lie in S.
function cliquesSub(ctx,S,keep){ const res=[]; const {G0,G1,G2,R1,R2,adj1,adj2,index,mark}=ctx; const l0=[];
  for(const y of S){ const i=index.get(y); mark[y&3][i]=1; if((y&3)===0) l0.push(i); }
  const m1=mark[1], m2=mark[2], m3=mark[3]; const n2=[], n3=[];
  for(const i of l0){ const a1=adj1[i]; n2.length=0; for(let t=0;t<a1.length;t++) if(m1[a1[t]]) n2.push(a1[t]); if(!n2.length) continue;
    const a2=adj2[i]; n3.length=0; for(let t=0;t<a2.length;t++) if(m2[a2[t]]) n3.push(a2[t]); if(!n3.length) continue;
    const y1=G0[i], r1=rev(y1);
    for(const b of n2){ const y2=G1[b], r2=R1[b];
      for(const d of n3){ const y3=G2[d]; const z=y2^y3; if(((z|(z>>>1))&FULL)!==FULL) continue; if(agree(y3,r2)!==4) continue;
        const y4=(y1^y2^y3)>>>0; const i4=index.get(y4); if(i4===undefined||!m3[i4]) continue; const r3=R2[d], r4=rev(y4);
        if(agree(y4,r1)!==4||agree(y4,r2)!==4||agree(y4,r3)!==4) continue;
        const Q=[y1,y2,y3,y4], Qs=[r1,r2,r3,r4]; const k=Math.min(...Q), ks=Math.min(...Qs); if(k>ks) continue; if(keep&&!keep(Q,k)) continue; res.push({Q,Qs,key:k}); } } }
  for(const y of S) mark[y&3][index.get(y)]=0;
  return res;
}
function finalTest(R, need){ // R: representatives (y<y*, agree(y,y*)<=4) of the candidate RC pairs orthogonal to all chosen cliques. Find max number of mutually compatible pairs (stop at need).
  const n=R.length; if(n<need) return {pairs:n,best:n<need?Math.min(n,need-1):0,exact:false};
  const revs=R.map(rev); const comp=[]; for(let a=0;a<n;a++) comp.push(new Uint8Array(n));
  for(let a=0;a<n;a++) for(let b=a+1;b<n;b++) if(agree(R[a],R[b])<=4&&agree(R[a],revs[b])<=4){comp[a][b]=1;comp[b][a]=1;}
  let best=0, nodes=0, aborted=false, bestSet=null;
  (function bb(cur,cand){ if(aborted) return; if(++nodes>2e8){aborted=true;return;} if(cur.length>best){best=cur.length;bestSet=cur.slice();} if(best>=need||cur.length+cand.length<=Math.max(best,need-1)) return;   // decision search: only cliques of size >= need matter
    const classesC=[]; for(const v of cand){ let placed=false; for(const c of classesC){ let okc=true; for(const u of c) if(comp[v][u]){okc=false;break;} if(okc){c.push(v);placed=true;break;} } if(!placed) classesC.push([v]); }
    const order=[],col=[]; let k=0; for(const c of classesC){k++; for(const v of c){order.push(v);col.push(k);} }
    for(let t=order.length-1;t>=0;t--){ if(cur.length+col[t]<=Math.max(best,need-1)) return; const v=order[t]; const nc=[]; for(let q=0;q<t;q++) if(comp[v][order[q]]) nc.push(order[q]); cur.push(v); bb(cur,nc); cur.pop(); if(best>=need||aborted) return; }
  })([],[...Array(n).keys()]);
  return {pairs:n,best,aborted,exact:true,set:best>=need?bestSet.map(i=>R[i]):null};
}
const RUN=process.env.RUN||'runs5';
const NEED=+(process.env.NEED||13);                       // 13 extra pairs = a 29-pair code; NEED=12 exhibits 28-pair codes
const [SPLIT_RES,SPLIT_MOD]=(process.env.SPLIT||'0/1').split('/').map(Number);   // process only phantom-pair orbits = RES mod MOD
const SUF=SPLIT_MOD>1?`_s${SPLIT_RES}of${SPLIT_MOD}`:'';
function filt(src,words){ const out=[]; const n=src.length, k=words.length; for(let i=0;i<n;i++){ const y=src[i]; let ok=true; for(let j=0;j<k;j++) if(agree(y,words[j])!==4){ok=false;break;} if(ok) out.push(y); } return out; }
const out=[]; let T={classes:0,noPh:0,phPairs:0,nQ2:0,nQ3:0,nQ4:0,finals:0,maxBest:0,hits:0,aborted:0};
for(let c=s;c<e;c++){
  const t0=Date.now(); T.classes++;
  const Q1=buildQ1(classes[c]); const Q1s=Q1.map(rev); const U1=[...Q1,...Q1s];
  for(const w of Q1){ if(gcw(w)!=8) throw new Error("gc"); for(const v of Q1){ if(v!==w&&agree(v,w)!=0) throw new Error("latin"); if(agree(w,rev(v))!=4) throw new Error("selforth"); } }
  const canonPh=x=>{ x=x>>>0; return (x&1)?((x^0x55555555)>>>0):x; }; // complement inside the class so that position 0 has low bit 0
  const redPh=l=>l.filter(x=>(x&1)===0).filter(x=>x<=canonPh(rev(x)));   // one per orbit of {complement, reversal}
  const PG=redPh(phantoms(U1,1)), PA=redPh(phantoms(U1,0));
  const rec={c,PG:PG.length,PA:PA.length,nQ2:0,nQ3:0,nQ4:0,finals:0,maxBest:0,hits:0,aborted:0,mode:'dec'}; if(SPLIT_MOD>1) rec.split=SPLIT_RES+'/'+SPLIT_MOD;
  if(PG.length===0||PA.length===0){ T.noPh++; rec.ms=Date.now()-t0; out.push(rec); fs.appendFileSync(__dirname+`/${RUN}/log_${s}_${e}${SUF}.jsonl`,JSON.stringify(rec)+'\n'); if(verbose) console.log(JSON.stringify(rec)); continue; }
  const C1=Uint32Array.from(cand1(Q1));
  const P1=[]; for(const y of C1) if(agree(y,rev(y))===4) P1.push(y);
  // candidates for the extra RC pairs: one word y<y* per pair with agree(y,y*)<=4 (lists orthogonal to reversal-closed sets are reversal-closed)
  const R1=[]; for(const y of C1){ const r=rev(y); if(y<r&&agree(y,r)<=4) R1.push(y); }
  const okMask=l=>l.map(sx=>{const sr=rev(sx); const m=new Uint8Array(P1.length); for(let i=0;i<P1.length;i++){ const y=P1[i]; if(agree(y,sx)===4&&agree(y,sr)===4) m[i]=1; } return m;});
  const MG=okMask(PG), MA=okMask(PA);
  // merge phantom pairs equivalent under the stabilizer of Q1 u Q1*
  const nG=PG.length,nA=PA.length; const iG=new Map(PG.map((x,i)=>[x,i])), iA=new Map(PA.map((x,i)=>[x,i]));
  const repOf=x=>{ const a=canonPh(x), b=canonPh(rev(x)); return a<b?a:b; };
  const uf=new Int32Array(nG*nA).map((_,i)=>i); const find=x=>{ while(uf[x]!==x){ uf[x]=uf[uf[x]]; x=uf[x]; } return x; };
  const gens=stabilizerGenerators(Q1); rec.gens=gens.length;
  for(const f of gens){ const mapG=PG.map(x=>repOf(f(x))), mapA=PA.map(x=>repOf(f(x)));
    for(let gi=0;gi<nG;gi++) for(let ai=0;ai<nA;ai++){ let g2,a2; if(f.cs){ g2=iG.get(mapA[ai]); a2=iA.get(mapG[gi]); } else { g2=iG.get(mapG[gi]); a2=iA.get(mapA[ai]); }
      if(g2===undefined||a2===undefined) throw new Error("phantom image not in list"); const x=find(gi*nA+ai), y=find(g2*nA+a2); if(x!==y) uf[x]=y; } }
  let cacheY1=-1, cacheC=null, orbNo=-1;
  for(let gi=0;gi<PG.length;gi++){ for(let ai=0;ai<PA.length;ai++){ if(find(gi*nA+ai)!==gi*nA+ai) continue; orbNo++; if(orbNo%SPLIT_MOD!==SPLIT_RES) continue; T.phPairs++; rec.orbits=(rec.orbits||0)+1;
    const mg=MG[gi], ma=MA[ai]; const W=[]; for(let i=0;i<P1.length;i++) if(mg[i]&&ma[i]) W.push(P1[i]);
    const ctx={}; const L2=cliquesIn(W,Q=>classOf(Q)<=c,ctx); rec.nQ2+=L2.length;
    // The words orthogonal to a clique pair are obtained by successive filtering; pairs sharing y1 (then y2) are
    // consecutive in L2, so the first filters are shared.  All filters keep the order of the source list.
    let lastY1=-1, lastY2=-1, N1=null, N2=null;
    for(const q2 of L2){ const U2=[...q2.Q,...q2.Qs]; const y1=q2.Q[0], y2=q2.Q[1];
      if(y1!==lastY1){ N1=filt(W,[y1,q2.Qs[0]]); lastY1=y1; lastY2=-1; }
      if(y2!==lastY2){ N2=filt(N1,[y2,q2.Qs[1]]); lastY2=y2; }
      const k2=q2.key; const W3=filt(N2,[q2.Q[2],q2.Qs[2],q2.Q[3],q2.Qs[3]]).filter(y=>y>k2&&rev(y)>k2);   // later pairs have larger key: all their 8 words exceed k2
      let C2=null;
      const L3=cliquesSub(ctx,W3,(Q,k)=>k>k2&&classOf(Q)<=c); rec.nQ3+=L3.length;
      for(const q3 of L3){ const U3=[...q3.Q,...q3.Qs];
        const k3=q3.key; const W4=filt(W3,U3).filter(y=>y>k3&&rev(y)>k3); let C3=null;
        const L4=cliquesSub(ctx,W4,(Q,k)=>k>k3&&classOf(Q)<=c); rec.nQ4+=L4.length;
        for(const q4 of L4){
          if(C2===null){ if(cacheY1!==y1){ cacheC=filt(R1,[y1,q2.Qs[0]]); cacheY1=y1; } C2=filt(cacheC,[q2.Q[1],q2.Qs[1],q2.Q[2],q2.Qs[2],q2.Q[3],q2.Qs[3]]); }
          if(C3===null) C3=filt(C2,U3);
          const reps=filt(C3,[...q4.Q,...q4.Qs]);   // = representatives of the candidate pairs orthogonal to all 24 words, in the order of C1
          const r=finalTest(reps,NEED); rec.finals++; if(r.best>rec.maxBest) rec.maxBest=r.best; if(r.aborted){ T.aborted++; rec.aborted=(rec.aborted||0)+1; }
          if(r.best>=NEED){ rec.hits++; console.log("HIT",c,JSON.stringify({Q1:Q1.map(str),Q2:q2.Q.map(str),Q3:q3.Q.map(str),Q4:q4.Q.map(str),set:r.set.map(str)})); }
        } } }
  } }
  rec.ms=Date.now()-t0; out.push(rec); if(verbose) console.log(JSON.stringify(rec)); fs.appendFileSync(__dirname+`/${RUN}/log_${s}_${e}${SUF}.jsonl`,JSON.stringify(rec)+'\n');
  T.nQ2+=rec.nQ2; T.nQ3+=rec.nQ3; T.nQ4+=rec.nQ4; T.finals+=rec.finals; T.hits+=rec.hits; if(rec.maxBest>T.maxBest) T.maxBest=rec.maxBest;
}
console.log("SUMMARY",s,e,JSON.stringify(T));
fs.writeFileSync(__dirname+`/${RUN}/chain_${s}_${e}${SUF}.json`,JSON.stringify({range:[s,e],T,out}));
'''
JS_FILES['chain9.js'] = r'''// Exhaustive chain search.  usage: node chain9.js <startClass> <endClass> [v]   (env RUN=dir, NEED=13, SPLIT=res/mod)
// For each class of exchanged clique pair (Q1,Q1*): for each pair of class-monochrome "phantom" words
// (s_G,s_A) orthogonal to Q1,Q1*: enumerate chains of further exchanged clique pairs Q2<Q3<Q4 orthogonal to
// everything chosen so far and to the phantoms and their reversals; for every 4-chain test exhaustively
// whether 13 further RC pairs exist.  Revisions 8 and 9: the final clique search is a decision search (branches that cannot reach NEED
// are cut), so maxBest is only a lower bound for the clique number when it is below NEED (records carry mode:'dec').
const fs=require('fs');
const {classes,buildQ1,cand1,agree,rev,gcw,str}=require('./lib.js');
const s=+process.argv[2], e=Math.min(+process.argv[3],classes.length), verbose=!!process.argv[4];
const FULL=0x55555555;
// ---- class index of an exchanged clique pair (same canonical form as level1.js) ----
const {perms}=require('./lib.js');
const pidx=new Map(perms.map((p,i)=>[p.join(""),i])); const pinv=p=>{const q=[0,0,0,0]; p.forEach((v,i)=>q[v]=i); return q;}; const pcomp=(p,q)=>p.map((_,i)=>p[q[i]]);
const subs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]; const smasks=subs.map(x=>(1<<x[0])|(1<<x[1])); const midx=new Map(smasks.map((m,i)=>[m,i]));
const pimg=(p,m)=>{let r=0; for(let i=0;i<4;i++) if(m>>i&1) r|=1<<p[i]; return r;};
const tid=(pi,si)=>pi*6+si;
const swapTab=new Uint8Array(144), clsTab=new Uint8Array(144), imgTab=[]; // imgTab[tau*2+cs][t] = cls(image)
for(let t=0;t<144;t++){ const Pm=perms[Math.floor(t/6)]; swapTab[t]=tid(pidx.get(pinv(Pm).join("")), midx.get(pimg(Pm,smasks[t%6]))); }
for(let t=0;t<144;t++) clsTab[t]=Math.min(t,swapTab[t]);
for(let ti=0;ti<24;ti++){ const tau=perms[ti]; for(const cs of [0,1]){ const tab=new Uint8Array(144); for(let t=0;t<144;t++){ const Pm=perms[Math.floor(t/6)]; const Qm=pcomp(pcomp(tau,Pm),pinv(tau)); let m=pimg(tau,smasks[t%6]); if(cs) m^=15; tab[t]=clsTab[tid(pidx.get(Qm.join("")),midx.get(m))]; } imgTab.push(tab); } }
const classIndex=new Map(classes.map((c,i)=>[c.join(","),i]));
for(const tab of imgTab) for(let t=0;t<144;t++) if(tab[t]!==tab[swapTab[t]]) throw new Error("image tables are not swap-invariant");   // justifies the cache below
const classCache=new Map();
function classOf(Q){ const types=new Array(8); for(let m=0;m<8;m++){ const Pm=[0,0,0,0]; let mask=0; for(let i=0;i<4;i++){ const L=(Q[i]>>>(2*m))&3; if(L>=2) mask|=1<<i; for(let j=0;j<4;j++) if(((Q[j]>>>(2*(15-m)))&3)===L) Pm[i]=j; } types[m]=tid(pidx.get(Pm.join("")),midx.get(mask)); }
  const ck=types.map(t=>clsTab[t]).sort((a,b)=>a-b).join(","); const hit=classCache.get(ck); if(hit!==undefined) return hit;   // the class depends only on the multiset of swap-classes of types
  let best=null; const im=new Array(8); for(const tab of imgTab){ for(let m=0;m<8;m++) im[m]=tab[types[m]]; im.sort((a,b)=>a-b); const k=im.join(","); if(best===null||k<best) best=k; }
  const idx=classIndex.get(best); if(idx===undefined) throw new Error("clique pair not in classification: "+best); classCache.set(ck,idx); return idx; }

const diffAll=(x,y)=>{const z=x^y; return ((z|(z>>>1))&FULL)===FULL;};

// ---- stabilizer of Q1 u Q1* inside the symmetry group, used only to merge equivalent phantom pairs ----
const VMAPS=[[0,1,2,3],[1,0,2,3],[0,1,3,2],[1,0,3,2]];
const letAt=(x,p)=>(x>>>(2*p))&3;
function makeElement(Q1,perm,cs,tau){ // perm: source position -> target position (commutes with reversal). returns apply function or null
  const invp=new Array(16); perm.forEach((q,p)=>invp[q]=p); const sig=new Array(16);
  for(let q=0;q<16;q++){ const p=invp[q]; let found=-1; for(let v=0;v<4;v++){ let ok=true; for(let i=0;i<4;i++){ let L=letAt(Q1[i],p); if(cs) L^=2; if(VMAPS[v][L]!==letAt(Q1[tau[i]],q)){ok=false;break;} } if(ok){found=v;break;} } if(found<0) return null; sig[q]=found; }
  for(let q=0;q<8;q++) if(sig[q]!==sig[15-q]) return null;
  const f=x=>{ let o=0; for(let p=0;p<16;p++){ let L=letAt(x,p); if(cs) L^=2; const q=perm[p]; o|=VMAPS[sig[q]][L]<<(2*q); } return o>>>0; };
  f.cs=cs; return f;
}
function typeOfPair(Q,m){ const Pm=[0,0,0,0]; let mask=0; for(let i=0;i<4;i++){ const L=letAt(Q[i],m); if(L>=2) mask|=1<<i; for(let j=0;j<4;j++) if(letAt(Q[j],15-m)===L) Pm[i]=j; } return tid(pidx.get(Pm.join("")),midx.get(mask)); }
function relabExact(t,tau,cs){ const Pm=perms[Math.floor(t/6)]; const Qm=pcomp(pcomp(tau,Pm),pinv(tau)); let m=pimg(tau,smasks[t%6]); if(cs) m^=15; return tid(pidx.get(Qm.join("")),midx.get(m)); }
function stabilizerGenerators(Q1){
  const gens=[]; const idp=[...Array(16).keys()], idt=[0,1,2,3]; const U=new Set([...Q1,...Q1.map(rev)]);
  const add=(perm,cs,tau)=>{ const f=makeElement(Q1,perm,cs,tau); if(!f) return false; for(const u of U) if(!U.has(f(u))) throw new Error("bad stabilizer element"); gens.push(f); return true; };
  for(let m=0;m<8;m++){ const p=idp.slice(); p[m]=15-m; p[15-m]=m; add(p,0,idt); }
  for(let m=0;m<8;m++) for(let n=m+1;n<8;n++){ let p=idp.slice(); p[m]=n;p[n]=m;p[15-m]=15-n;p[15-n]=15-m; add(p,0,idt); p=idp.slice(); p[m]=15-n;p[15-n]=m;p[15-m]=n;p[n]=15-m; add(p,0,idt); }
  const t=[]; for(let m=0;m<8;m++) t.push(typeOfPair(Q1,m));
  for(const tau of perms) for(const cs of [0,1]){ if(cs===0&&tau.join("")==="0123") continue;
    const used=new Array(8).fill(false); const p=new Array(16); let ok=true;
    for(let m=0;m<8&&ok;m++){ const u=relabExact(t[m],tau,cs); let hit=false;
      for(let n=0;n<8;n++){ if(used[n]) continue; if(t[n]===u){ used[n]=true; p[m]=n; p[15-m]=15-n; hit=true; break; } if(t[n]===swapTab[u]){ used[n]=true; p[m]=15-n; p[15-m]=n; hit=true; break; } }
      if(!hit) ok=false; }
    if(ok) add(p,cs,tau); }
  return gens;
}
function phantoms(U,cls){ // class-monochrome words agreeing 4 times with every word of U; cls 1 = GC (letters 2,3), 0 = AT (0,1)
  const base=cls?0xAAAAAAAA:0; const out=[];
  for(let m=0;m<65536;m++){ let x=base; for(let p=0;p<16;p++) if(m>>p&1) x|=1<<(2*p); x>>>=0; let ok=true; for(const u of U) if(agree(x,u)!==4){ok=false;break;} if(ok) out.push(x); }
  return out;
}
// For large lists the partners of y1 are looked up through buckets on positions 1..6: a Latin partner differs from y1
// at each of them, so only 3^6 = 729 of the 4096 buckets can contain one.
let COMPAT=null;
function compatTable(){ if(COMPAT) return COMPAT; COMPAT=new Array(4096);
  for(let key=0;key<4096;key++){ const out=new Uint16Array(729); let n=0;
    (function rec(p,acc){ if(p===6){ out[n++]=acc; return; } const a=(key>>>(2*p))&3; for(let l=0;l<4;l++) if(l!==a) rec(p+1,acc|(l<<(2*p))); })(0,0);
    COMPAT[key]=out; }
  return COMPAT; }
function bucketSort(arr){ const st=new Int32Array(4097); for(let i=0;i<arr.length;i++) st[((arr[i]>>>2)&0xFFF)+1]++; for(let k=0;k<4096;k++) st[k+1]+=st[k];
  const pos=st.slice(0,4096); const S=new Uint32Array(arr.length); for(let i=0;i<arr.length;i++){ const k=(arr[i]>>>2)&0xFFF; S[pos[k]++]=arr[i]; } return {S,st}; }
function cliquesIn(W,keep,ctx){   // keep(Q,key): optional filter applied before a pair is stored; ctx: if given, receives the partner lists for cliquesSub
  const set=new Set(W); const G=[[],[],[],[]]; for(const y of W) G[y&3].push(y); const res=[];
  const big=G[1].length>=1500||G[2].length>=1500; let G1,G2,st1=null,st2=null,CT=null;
  if(big){ const b1=bucketSort(G[1]), b2=bucketSort(G[2]); G1=b1.S; st1=b1.st; G2=b2.S; st2=b2.st; CT=compatTable(); }
  else { G1=Uint32Array.from(G[1]); G2=Uint32Array.from(G[2]); }
  const R1=G1.map(rev), R2=G2.map(rev);
  if(ctx){ ctx.G0=G[0]; ctx.G1=G1; ctx.G2=G2; ctx.R1=R1; ctx.R2=R2; ctx.adj1=new Array(G[0].length); ctx.adj2=new Array(G[0].length);
    ctx.index=new Map(); G[0].forEach((y,i)=>ctx.index.set(y,i)); G1.forEach((y,i)=>ctx.index.set(y,i)); G2.forEach((y,i)=>ctx.index.set(y,i)); G[3].forEach((y,i)=>ctx.index.set(y,i));
    ctx.mark=[new Uint8Array(G[0].length),new Uint8Array(G1.length),new Uint8Array(G2.length),new Uint8Array(G[3].length)]; }
  const n2=[], n3=[]; let i0=-1;
  for(const y1 of G[0]){ const r1=rev(y1); n2.length=0; n3.length=0; i0++;
    if(big){ const ck=CT[(y1>>>2)&0xFFF];
      for(let t=0;t<729;t++){ const k=ck[t]; for(let b=st1[k];b<st1[k+1];b++){ const z=y1^G1[b]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R1[b])===4) n2.push(b); } }
      if(n2.length) for(let t=0;t<729;t++){ const k=ck[t]; for(let d=st2[k];d<st2[k+1];d++){ const z=y1^G2[d]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R2[d])===4) n3.push(d); } }
    } else {
      for(let b=0;b<G1.length;b++){ const z=y1^G1[b]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R1[b])===4) n2.push(b); }
      if(n2.length) for(let d=0;d<G2.length;d++){ const z=y1^G2[d]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R2[d])===4) n3.push(d); }
    }
    if(ctx){ ctx.adj1[i0]=Int32Array.from(n2); ctx.adj2[i0]=Int32Array.from(n3); }
    if(!n2.length) continue;
    for(const b of n2){ const y2=G1[b], r2=R1[b];
      for(const d of n3){ const y3=G2[d]; const z=y2^y3; if(((z|(z>>>1))&FULL)!==FULL) continue; if(agree(y3,r2)!==4) continue;
        const y4=(y1^y2^y3)>>>0; if(!set.has(y4)) continue; const r3=R2[d], r4=rev(y4);
        if(agree(y4,r1)!==4||agree(y4,r2)!==4||agree(y4,r3)!==4) continue;
        const Q=[y1,y2,y3,y4], Qs=[r1,r2,r3,r4]; const k=Math.min(...Q), ks=Math.min(...Qs); if(k>ks) continue; if(keep&&!keep(Q,k)) continue; res.push({Q,Qs,key:k}); } } }
  return res;
}
// Same enumeration inside a subset S of the list W that produced ctx: the partners of y1 inside S are the stored partners of y1 that lie in S.
function cliquesSub(ctx,S,keep){ const res=[]; const {G0,G1,G2,R1,R2,adj1,adj2,index,mark}=ctx; const l0=[];
  for(const y of S){ const i=index.get(y); mark[y&3][i]=1; if((y&3)===0) l0.push(i); }
  const m1=mark[1], m2=mark[2], m3=mark[3]; const n2=[], n3=[];
  for(const i of l0){ const a1=adj1[i]; n2.length=0; for(let t=0;t<a1.length;t++) if(m1[a1[t]]) n2.push(a1[t]); if(!n2.length) continue;
    const a2=adj2[i]; n3.length=0; for(let t=0;t<a2.length;t++) if(m2[a2[t]]) n3.push(a2[t]); if(!n3.length) continue;
    const y1=G0[i], r1=rev(y1);
    for(const b of n2){ const y2=G1[b], r2=R1[b];
      for(const d of n3){ const y3=G2[d]; const z=y2^y3; if(((z|(z>>>1))&FULL)!==FULL) continue; if(agree(y3,r2)!==4) continue;
        const y4=(y1^y2^y3)>>>0; const i4=index.get(y4); if(i4===undefined||!m3[i4]) continue; const r3=R2[d], r4=rev(y4);
        if(agree(y4,r1)!==4||agree(y4,r2)!==4||agree(y4,r3)!==4) continue;
        const Q=[y1,y2,y3,y4], Qs=[r1,r2,r3,r4]; const k=Math.min(...Q), ks=Math.min(...Qs); if(k>ks) continue; if(keep&&!keep(Q,k)) continue; res.push({Q,Qs,key:k}); } } }
  for(const y of S) mark[y&3][index.get(y)]=0;
  return res;
}
// bitset decision search: is there a set of `need` mutually compatible pairs?  (Tomita-style branch and bound with greedy colouring,
// vertices relabelled by decreasing degree; branches whose colour bound is below need are cut.)
let POOL=null;
function pool(n,Wd,depth){ if(POOL&&POOL.n>=n&&POOL.depth>=depth) return POOL; const N=Math.max(n,POOL?POOL.n:0,256), W=(N+31)>>>5, Dp=Math.max(depth,POOL?POOL.depth:0);
  POOL={n:N,depth:Dp,U:[],col:[],P:[],Q:new Int32Array(W),T:new Int32Array(W),adj0:new Int32Array(N*W),adj:new Int32Array(N*W),deg:new Int32Array(N),pos:new Int32Array(N),revs:new Uint32Array(N)};
  for(let d=0;d<=Dp+1;d++){ POOL.U.push(new Int32Array(N)); POOL.col.push(new Int32Array(N)); POOL.P.push(new Int32Array(W)); } return POOL; }
function finalTest(R,need){ const n=R.length; if(n<need) return {pairs:n,best:Math.min(n,need-1),exact:false};
  const Wd=(n+31)>>>5; const PL=pool(n,Wd,need); const {deg,adj0,adj,pos,revs,Q,T}=PL;
  for(let a=0;a<n;a++){ revs[a]=rev(R[a]); deg[a]=0; } adj0.fill(0,0,n*Wd); adj.fill(0,0,n*Wd);
  for(let a=0;a<n;a++){ const x=R[a]; for(let b=a+1;b<n;b++) if(agree(x,R[b])<=4&&agree(x,revs[b])<=4){ adj0[a*Wd+(b>>>5)]|=1<<(b&31); adj0[b*Wd+(a>>>5)]|=1<<(a&31); deg[a]++; deg[b]++; } }
  const ord=new Array(n); for(let i=0;i<n;i++) ord[i]=i; ord.sort((x,y)=>deg[y]-deg[x]||x-y); for(let i=0;i<n;i++) pos[ord[i]]=i;
  for(let a=0;a<n;a++){ const ia=pos[a]*Wd, oa=a*Wd; for(let w=0;w<Wd;w++){ let x=adj0[oa+w]; while(x!==0){ const bit=x&-x; x^=bit; const ib=pos[(w<<5)+31-Math.clz32(bit)]; adj[ia+(ib>>>5)]|=1<<(ib&31); } } }
  let nodes=0, found=null, best=0, aborted=false; const cur=[]; const lim=need-1;
  function expand(d,cnt){ if(++nodes>2e8){ aborted=true; return; } const P=PL.P[d], U=PL.U[d], col=PL.col[d]; let k=0, m=0, left=cnt; for(let w=0;w<Wd;w++) Q[w]=P[w];
    while(left>0){ k++; for(let w=0;w<Wd;w++) T[w]=Q[w]; for(let w=0;w<Wd;w++){ while(T[w]!==0){ const bit=T[w]&-T[w]; const v=(w<<5)+(31-Math.clz32(bit)); Q[w]&=~bit; T[w]&=~bit; left--; U[m]=v; col[m++]=k; const o=v*Wd; for(let x=w;x<Wd;x++) T[x]&=~adj[o+x]; } } }
    const NP=PL.P[d+1];
    for(let i=m-1;i>=0;i--){ if(d+col[i]<=lim) return; const v=U[i]; const o=v*Wd; let c=0; for(let w=0;w<Wd;w++){ let x=P[w]&adj[o+w]; NP[w]=x; while(x!==0){ x&=x-1; c++; } }
      cur.push(v); if(cur.length>best) best=cur.length; if(cur.length>=need){ found=cur.map(i=>R[ord[i]]); return; } if(c>0) expand(d+1,c); if(found||aborted) return; cur.pop(); P[v>>>5]&=~(1<<(v&31)); } }
  const P0=PL.P[0]; P0.fill(0,0,Wd); for(let v=0;v<n;v++) P0[v>>>5]|=1<<(v&31); expand(0,n);
  return {pairs:n,best,aborted,exact:true,set:found,nodes}; }
const RUN=process.env.RUN||'runs5';
const NEED=+(process.env.NEED||13);                       // 13 extra pairs = a 29-pair code; NEED=12 exhibits 28-pair codes
const [SPLIT_RES,SPLIT_MOD]=(process.env.SPLIT||'0/1').split('/').map(Number);   // process only phantom-pair orbits = RES mod MOD
const SUF=SPLIT_MOD>1?`_s${SPLIT_RES}of${SPLIT_MOD}`:'';
function filt(src,words){ const out=[]; const n=src.length, k=words.length; for(let i=0;i<n;i++){ const y=src[i]; let ok=true; for(let j=0;j<k;j++) if(agree(y,words[j])!==4){ok=false;break;} if(ok) out.push(y); } return out; }
const out=[]; let T={classes:0,noPh:0,phPairs:0,nQ2:0,nQ3:0,nQ4:0,finals:0,maxBest:0,hits:0,aborted:0};
for(let c=s;c<e;c++){
  const t0=Date.now(); T.classes++;
  const Q1=buildQ1(classes[c]); const Q1s=Q1.map(rev); const U1=[...Q1,...Q1s];
  for(const w of Q1){ if(gcw(w)!=8) throw new Error("gc"); for(const v of Q1){ if(v!==w&&agree(v,w)!=0) throw new Error("latin"); if(agree(w,rev(v))!=4) throw new Error("selforth"); } }
  const canonPh=x=>{ x=x>>>0; return (x&1)?((x^0x55555555)>>>0):x; }; // complement inside the class so that position 0 has low bit 0
  const redPh=l=>l.filter(x=>(x&1)===0).filter(x=>x<=canonPh(rev(x)));   // one per orbit of {complement, reversal}
  const PG=redPh(phantoms(U1,1)), PA=redPh(phantoms(U1,0));
  const rec={c,PG:PG.length,PA:PA.length,nQ2:0,nQ3:0,nQ4:0,finals:0,maxBest:0,hits:0,aborted:0,mode:'dec9'}; if(SPLIT_MOD>1) rec.split=SPLIT_RES+'/'+SPLIT_MOD;
  if(PG.length===0||PA.length===0){ T.noPh++; rec.ms=Date.now()-t0; out.push(rec); fs.appendFileSync(__dirname+`/${RUN}/log_${s}_${e}${SUF}.jsonl`,JSON.stringify(rec)+'\n'); if(verbose) console.log(JSON.stringify(rec)); continue; }
  const C1=Uint32Array.from(cand1(Q1));
  const P1=[]; for(const y of C1) if(agree(y,rev(y))===4) P1.push(y);
  // candidates for the extra RC pairs: one word y<y* per pair with agree(y,y*)<=4 (lists orthogonal to reversal-closed sets are reversal-closed)
  const R1=[]; for(const y of C1){ const r=rev(y); if(y<r&&agree(y,r)<=4) R1.push(y); }
  const okMask=l=>l.map(sx=>{const sr=rev(sx); const m=new Uint8Array(P1.length); for(let i=0;i<P1.length;i++){ const y=P1[i]; if(agree(y,sx)===4&&agree(y,sr)===4) m[i]=1; } return m;});
  const MG=okMask(PG), MA=okMask(PA);
  // merge phantom pairs equivalent under the stabilizer of Q1 u Q1*
  const nG=PG.length,nA=PA.length; const iG=new Map(PG.map((x,i)=>[x,i])), iA=new Map(PA.map((x,i)=>[x,i]));
  const repOf=x=>{ const a=canonPh(x), b=canonPh(rev(x)); return a<b?a:b; };
  const uf=new Int32Array(nG*nA).map((_,i)=>i); const find=x=>{ while(uf[x]!==x){ uf[x]=uf[uf[x]]; x=uf[x]; } return x; };
  const gens=stabilizerGenerators(Q1); rec.gens=gens.length;
  for(const f of gens){ const mapG=PG.map(x=>repOf(f(x))), mapA=PA.map(x=>repOf(f(x)));
    for(let gi=0;gi<nG;gi++) for(let ai=0;ai<nA;ai++){ let g2,a2; if(f.cs){ g2=iG.get(mapA[ai]); a2=iA.get(mapG[gi]); } else { g2=iG.get(mapG[gi]); a2=iA.get(mapA[ai]); }
      if(g2===undefined||a2===undefined) throw new Error("phantom image not in list"); const x=find(gi*nA+ai), y=find(g2*nA+a2); if(x!==y) uf[x]=y; } }
  let cacheY1=-1, cacheC=null, orbNo=-1;
  for(let gi=0;gi<PG.length;gi++){ for(let ai=0;ai<PA.length;ai++){ if(find(gi*nA+ai)!==gi*nA+ai) continue; orbNo++; if(orbNo%SPLIT_MOD!==SPLIT_RES) continue; T.phPairs++; rec.orbits=(rec.orbits||0)+1;
    const mg=MG[gi], ma=MA[ai]; const W=[]; for(let i=0;i<P1.length;i++) if(mg[i]&&ma[i]) W.push(P1[i]);
    const ctx={}; const L2=cliquesIn(W,Q=>classOf(Q)<=c,ctx); rec.nQ2+=L2.length;
    // The words orthogonal to a clique pair are obtained by successive filtering; pairs sharing y1 (then y2) are
    // consecutive in L2, so the first filters are shared.  All filters keep the order of the source list.
    let lastY1=-1, lastY2=-1, N1=null, N2=null;
    for(const q2 of L2){ const U2=[...q2.Q,...q2.Qs]; const y1=q2.Q[0], y2=q2.Q[1];
      if(y1!==lastY1){ N1=filt(W,[y1,q2.Qs[0]]); lastY1=y1; lastY2=-1; }
      if(y2!==lastY2){ N2=filt(N1,[y2,q2.Qs[1]]); lastY2=y2; }
      const k2=q2.key; const W3=filt(N2,[q2.Q[2],q2.Qs[2],q2.Q[3],q2.Qs[3]]).filter(y=>y>k2&&rev(y)>k2);   // later pairs have larger key: all their 8 words exceed k2
      let C2=null;
      const L3=cliquesSub(ctx,W3,(Q,k)=>k>k2&&classOf(Q)<=c); rec.nQ3+=L3.length;
      for(const q3 of L3){ const U3=[...q3.Q,...q3.Qs];
        const k3=q3.key; const W4=filt(W3,U3).filter(y=>y>k3&&rev(y)>k3); let C3=null;
        const L4=cliquesSub(ctx,W4,(Q,k)=>k>k3&&classOf(Q)<=c); rec.nQ4+=L4.length;
        for(const q4 of L4){
          if(C2===null){ if(cacheY1!==y1){ cacheC=filt(R1,[y1,q2.Qs[0]]); cacheY1=y1; } C2=filt(cacheC,[q2.Q[1],q2.Qs[1],q2.Q[2],q2.Qs[2],q2.Q[3],q2.Qs[3]]); }
          if(C3===null) C3=filt(C2,U3);
          const reps=filt(C3,[...q4.Q,...q4.Qs]);   // = representatives of the candidate pairs orthogonal to all 24 words, in the order of C1
          const r=finalTest(reps,NEED); rec.finals++; if(r.best>rec.maxBest) rec.maxBest=r.best; if(r.aborted){ T.aborted++; rec.aborted=(rec.aborted||0)+1; }
          if(r.best>=NEED){ rec.hits++; console.log("HIT",c,JSON.stringify({Q1:Q1.map(str),Q2:q2.Q.map(str),Q3:q3.Q.map(str),Q4:q4.Q.map(str),set:r.set.map(str)})); }
        } } }
  } }
  rec.ms=Date.now()-t0; out.push(rec); if(verbose) console.log(JSON.stringify(rec)); fs.appendFileSync(__dirname+`/${RUN}/log_${s}_${e}${SUF}.jsonl`,JSON.stringify(rec)+'\n');
  T.nQ2+=rec.nQ2; T.nQ3+=rec.nQ3; T.nQ4+=rec.nQ4; T.finals+=rec.finals; T.hits+=rec.hits; if(rec.maxBest>T.maxBest) T.maxBest=rec.maxBest;
}
console.log("SUMMARY",s,e,JSON.stringify(T));
fs.writeFileSync(__dirname+`/${RUN}/chain_${s}_${e}${SUF}.json`,JSON.stringify({range:[s,e],T,out}));
'''
JS_FILES['chain10.js'] = r'''// Exhaustive chain search.  usage: node chain10.js <startClass> <endClass> [v]   (env RUN=dir, NEED=13, SPLIT=res/mod)
// For each class of exchanged clique pair (Q1,Q1*): for each pair of class-monochrome "phantom" words
// (s_G,s_A) orthogonal to Q1,Q1*: enumerate chains of further exchanged clique pairs Q2<Q3<Q4 orthogonal to
// everything chosen so far and to the phantoms and their reversals; for every 4-chain test exhaustively
// whether 13 further RC pairs exist.
// Revision 10: inside one phantom pair, second pairs equivalent under the stabiliser H of that phantom pair (in the
// stabiliser of Q1 u Q1*) are merged: only second pairs Q2 of smallest key in their H-orbit are expanded, and the
// third and fourth pairs are then required to lie in H-orbits whose smallest key is >= key(Q2) (instead of having
// key > key(Q2)).  Every triple of pairs has an H-image of this form: move a member of smallest orbit key to the
// representative of its orbit.  Revisions 8 and 9: the final clique search is a decision search (branches that cannot reach NEED
// are cut), so maxBest is only a lower bound for the clique number when it is below NEED (records carry mode:'dec').
const fs=require('fs');
const {classes,buildQ1,cand1,agree,rev,gcw,str}=require('./lib.js');
const s=+process.argv[2], e=Math.min(+process.argv[3],classes.length), verbose=!!process.argv[4];
const FULL=0x55555555;
// ---- class index of an exchanged clique pair (same canonical form as level1.js) ----
const {perms}=require('./lib.js');
const pidx=new Map(perms.map((p,i)=>[p.join(""),i])); const pinv=p=>{const q=[0,0,0,0]; p.forEach((v,i)=>q[v]=i); return q;}; const pcomp=(p,q)=>p.map((_,i)=>p[q[i]]);
const subs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]; const smasks=subs.map(x=>(1<<x[0])|(1<<x[1])); const midx=new Map(smasks.map((m,i)=>[m,i]));
const pimg=(p,m)=>{let r=0; for(let i=0;i<4;i++) if(m>>i&1) r|=1<<p[i]; return r;};
const tid=(pi,si)=>pi*6+si;
const swapTab=new Uint8Array(144), clsTab=new Uint8Array(144), imgTab=[]; // imgTab[tau*2+cs][t] = cls(image)
for(let t=0;t<144;t++){ const Pm=perms[Math.floor(t/6)]; swapTab[t]=tid(pidx.get(pinv(Pm).join("")), midx.get(pimg(Pm,smasks[t%6]))); }
for(let t=0;t<144;t++) clsTab[t]=Math.min(t,swapTab[t]);
for(let ti=0;ti<24;ti++){ const tau=perms[ti]; for(const cs of [0,1]){ const tab=new Uint8Array(144); for(let t=0;t<144;t++){ const Pm=perms[Math.floor(t/6)]; const Qm=pcomp(pcomp(tau,Pm),pinv(tau)); let m=pimg(tau,smasks[t%6]); if(cs) m^=15; tab[t]=clsTab[tid(pidx.get(Qm.join("")),midx.get(m))]; } imgTab.push(tab); } }
const classIndex=new Map(classes.map((c,i)=>[c.join(","),i]));
for(const tab of imgTab) for(let t=0;t<144;t++) if(tab[t]!==tab[swapTab[t]]) throw new Error("image tables are not swap-invariant");   // justifies the cache below
const classCache=new Map();
function classOf(Q){ const types=new Array(8); for(let m=0;m<8;m++){ const Pm=[0,0,0,0]; let mask=0; for(let i=0;i<4;i++){ const L=(Q[i]>>>(2*m))&3; if(L>=2) mask|=1<<i; for(let j=0;j<4;j++) if(((Q[j]>>>(2*(15-m)))&3)===L) Pm[i]=j; } types[m]=tid(pidx.get(Pm.join("")),midx.get(mask)); }
  const ck=types.map(t=>clsTab[t]).sort((a,b)=>a-b).join(","); const hit=classCache.get(ck); if(hit!==undefined) return hit;   // the class depends only on the multiset of swap-classes of types
  let best=null; const im=new Array(8); for(const tab of imgTab){ for(let m=0;m<8;m++) im[m]=tab[types[m]]; im.sort((a,b)=>a-b); const k=im.join(","); if(best===null||k<best) best=k; }
  const idx=classIndex.get(best); if(idx===undefined) throw new Error("clique pair not in classification: "+best); classCache.set(ck,idx); return idx; }

const diffAll=(x,y)=>{const z=x^y; return ((z|(z>>>1))&FULL)===FULL;};

// ---- stabilizer of Q1 u Q1* inside the symmetry group, used only to merge equivalent phantom pairs ----
const VMAPS=[[0,1,2,3],[1,0,2,3],[0,1,3,2],[1,0,3,2]];
const letAt=(x,p)=>(x>>>(2*p))&3;
function makeElement(Q1,perm,cs,tau){ // perm: source position -> target position (commutes with reversal). returns apply function or null
  const invp=new Array(16); perm.forEach((q,p)=>invp[q]=p); const sig=new Array(16);
  for(let q=0;q<16;q++){ const p=invp[q]; let found=-1; for(let v=0;v<4;v++){ let ok=true; for(let i=0;i<4;i++){ let L=letAt(Q1[i],p); if(cs) L^=2; if(VMAPS[v][L]!==letAt(Q1[tau[i]],q)){ok=false;break;} } if(ok){found=v;break;} } if(found<0) return null; sig[q]=found; }
  for(let q=0;q<8;q++) if(sig[q]!==sig[15-q]) return null;
  const f=x=>{ let o=0; for(let p=0;p<16;p++){ let L=letAt(x,p); if(cs) L^=2; const q=perm[p]; o|=VMAPS[sig[q]][L]<<(2*q); } return o>>>0; };
  f.cs=cs; const lm=new Array(16); for(let p=0;p<16;p++){ const q=perm[p]; lm[p]=[0,1,2,3].map(L=>VMAPS[sig[q]][cs?L^2:L]); } f.E={perm:perm.slice(),lm}; return f;
}
// explicit form of a symmetry: position p goes to perm[p], letter L at p becomes lm[p][L]
const applyE=(E,x)=>{ let o=0; for(let p=0;p<16;p++) o|=E.lm[p][(x>>>(2*p))&3]<<(2*E.perm[p]); return o>>>0; };
const compE=(A,B)=>{ const perm=new Array(16), lm=new Array(16); for(let p=0;p<16;p++){ const q=B.perm[p]; perm[p]=A.perm[q]; const m=[0,0,0,0]; for(let L=0;L<4;L++) m[L]=A.lm[q][B.lm[p][L]]; lm[p]=m; } return {perm,lm}; };   // A after B
const invE=E=>{ const perm=new Array(16), lm=new Array(16); for(let p=0;p<16;p++){ const q=E.perm[p]; perm[q]=p; const m=[0,0,0,0]; for(let L=0;L<4;L++) m[E.lm[p][L]]=L; lm[q]=m; } return {perm,lm}; };
const keyE=E=>E.perm.join(',')+'|'+E.lm.map(m=>m.join('')).join('');
const ID_E={perm:[...Array(16).keys()],lm:[...Array(16)].map(()=>[0,1,2,3])}; const ID_KEY=keyE(ID_E);
function typeOfPair(Q,m){ const Pm=[0,0,0,0]; let mask=0; for(let i=0;i<4;i++){ const L=letAt(Q[i],m); if(L>=2) mask|=1<<i; for(let j=0;j<4;j++) if(letAt(Q[j],15-m)===L) Pm[i]=j; } return tid(pidx.get(Pm.join("")),midx.get(mask)); }
function relabExact(t,tau,cs){ const Pm=perms[Math.floor(t/6)]; const Qm=pcomp(pcomp(tau,Pm),pinv(tau)); let m=pimg(tau,smasks[t%6]); if(cs) m^=15; return tid(pidx.get(Qm.join("")),midx.get(m)); }
function stabilizerGenerators(Q1){
  const gens=[]; const idp=[...Array(16).keys()], idt=[0,1,2,3]; const U=new Set([...Q1,...Q1.map(rev)]);
  const add=(perm,cs,tau)=>{ const f=makeElement(Q1,perm,cs,tau); if(!f) return false; for(const u of U) if(!U.has(f(u))) throw new Error("bad stabilizer element"); gens.push(f); return true; };
  for(let m=0;m<8;m++){ const p=idp.slice(); p[m]=15-m; p[15-m]=m; add(p,0,idt); }
  for(let m=0;m<8;m++) for(let n=m+1;n<8;n++){ let p=idp.slice(); p[m]=n;p[n]=m;p[15-m]=15-n;p[15-n]=15-m; add(p,0,idt); p=idp.slice(); p[m]=15-n;p[15-n]=m;p[15-m]=n;p[n]=15-m; add(p,0,idt); }
  const t=[]; for(let m=0;m<8;m++) t.push(typeOfPair(Q1,m));
  for(const tau of perms) for(const cs of [0,1]){ if(cs===0&&tau.join("")==="0123") continue;
    const used=new Array(8).fill(false); const p=new Array(16); let ok=true;
    for(let m=0;m<8&&ok;m++){ const u=relabExact(t[m],tau,cs); let hit=false;
      for(let n=0;n<8;n++){ if(used[n]) continue; if(t[n]===u){ used[n]=true; p[m]=n; p[15-m]=15-n; hit=true; break; } if(t[n]===swapTab[u]){ used[n]=true; p[m]=15-n; p[15-m]=n; hit=true; break; } }
      if(!hit) ok=false; }
    if(ok) add(p,cs,tau); }
  return gens;
}
function phantoms(U,cls){ // class-monochrome words agreeing 4 times with every word of U; cls 1 = GC (letters 2,3), 0 = AT (0,1)
  const base=cls?0xAAAAAAAA:0; const out=[];
  for(let m=0;m<65536;m++){ let x=base; for(let p=0;p<16;p++) if(m>>p&1) x|=1<<(2*p); x>>>=0; let ok=true; for(const u of U) if(agree(x,u)!==4){ok=false;break;} if(ok) out.push(x); }
  return out;
}
// For large lists the partners of y1 are looked up through buckets on positions 1..6: a Latin partner differs from y1
// at each of them, so only 3^6 = 729 of the 4096 buckets can contain one.
let COMPAT=null;
function compatTable(){ if(COMPAT) return COMPAT; COMPAT=new Array(4096);
  for(let key=0;key<4096;key++){ const out=new Uint16Array(729); let n=0;
    (function rec(p,acc){ if(p===6){ out[n++]=acc; return; } const a=(key>>>(2*p))&3; for(let l=0;l<4;l++) if(l!==a) rec(p+1,acc|(l<<(2*p))); })(0,0);
    COMPAT[key]=out; }
  return COMPAT; }
function bucketSort(arr){ const st=new Int32Array(4097); for(let i=0;i<arr.length;i++) st[((arr[i]>>>2)&0xFFF)+1]++; for(let k=0;k<4096;k++) st[k+1]+=st[k];
  const pos=st.slice(0,4096); const S=new Uint32Array(arr.length); for(let i=0;i<arr.length;i++){ const k=(arr[i]>>>2)&0xFFF; S[pos[k]++]=arr[i]; } return {S,st}; }
function cliquesIn(W,keep,ctx){   // keep(Q,key): optional filter applied before a pair is stored; ctx: if given, receives the partner lists for cliquesSub
  const set=new Set(W); const G=[[],[],[],[]]; for(const y of W) G[y&3].push(y); const res=[];
  const big=G[1].length>=1500||G[2].length>=1500; let G1,G2,st1=null,st2=null,CT=null;
  if(big){ const b1=bucketSort(G[1]), b2=bucketSort(G[2]); G1=b1.S; st1=b1.st; G2=b2.S; st2=b2.st; CT=compatTable(); }
  else { G1=Uint32Array.from(G[1]); G2=Uint32Array.from(G[2]); }
  const R1=G1.map(rev), R2=G2.map(rev);
  if(ctx){ ctx.G0=G[0]; ctx.G1=G1; ctx.G2=G2; ctx.R1=R1; ctx.R2=R2; ctx.adj1=new Array(G[0].length); ctx.adj2=new Array(G[0].length);
    ctx.index=new Map(); G[0].forEach((y,i)=>ctx.index.set(y,i)); G1.forEach((y,i)=>ctx.index.set(y,i)); G2.forEach((y,i)=>ctx.index.set(y,i)); G[3].forEach((y,i)=>ctx.index.set(y,i));
    ctx.mark=[new Uint8Array(G[0].length),new Uint8Array(G1.length),new Uint8Array(G2.length),new Uint8Array(G[3].length)]; }
  const n2=[], n3=[]; let i0=-1;
  for(const y1 of G[0]){ const r1=rev(y1); n2.length=0; n3.length=0; i0++;
    if(big){ const ck=CT[(y1>>>2)&0xFFF];
      for(let t=0;t<729;t++){ const k=ck[t]; for(let b=st1[k];b<st1[k+1];b++){ const z=y1^G1[b]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R1[b])===4) n2.push(b); } }
      if(n2.length) for(let t=0;t<729;t++){ const k=ck[t]; for(let d=st2[k];d<st2[k+1];d++){ const z=y1^G2[d]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R2[d])===4) n3.push(d); } }
    } else {
      for(let b=0;b<G1.length;b++){ const z=y1^G1[b]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R1[b])===4) n2.push(b); }
      if(n2.length) for(let d=0;d<G2.length;d++){ const z=y1^G2[d]; if(((z|(z>>>1))&FULL)===FULL && agree(y1,R2[d])===4) n3.push(d); }
    }
    if(ctx){ ctx.adj1[i0]=Int32Array.from(n2); ctx.adj2[i0]=Int32Array.from(n3); }
    if(!n2.length) continue;
    for(const b of n2){ const y2=G1[b], r2=R1[b];
      for(const d of n3){ const y3=G2[d]; const z=y2^y3; if(((z|(z>>>1))&FULL)!==FULL) continue; if(agree(y3,r2)!==4) continue;
        const y4=(y1^y2^y3)>>>0; if(!set.has(y4)) continue; const r3=R2[d], r4=rev(y4);
        if(agree(y4,r1)!==4||agree(y4,r2)!==4||agree(y4,r3)!==4) continue;
        const Q=[y1,y2,y3,y4], Qs=[r1,r2,r3,r4]; const k=Math.min(...Q), ks=Math.min(...Qs); if(k>ks) continue; if(keep&&!keep(Q,k)) continue; res.push({Q,Qs,key:k}); } } }
  return res;
}
// Same enumeration inside a subset S of the list W that produced ctx: the partners of y1 inside S are the stored partners of y1 that lie in S.
function cliquesSub(ctx,S,keep){ const res=[]; const {G0,G1,G2,R1,R2,adj1,adj2,index,mark}=ctx; const l0=[];
  for(const y of S){ const i=index.get(y); mark[y&3][i]=1; if((y&3)===0) l0.push(i); }
  const m1=mark[1], m2=mark[2], m3=mark[3]; const n2=[], n3=[];
  for(const i of l0){ const a1=adj1[i]; n2.length=0; for(let t=0;t<a1.length;t++) if(m1[a1[t]]) n2.push(a1[t]); if(!n2.length) continue;
    const a2=adj2[i]; n3.length=0; for(let t=0;t<a2.length;t++) if(m2[a2[t]]) n3.push(a2[t]); if(!n3.length) continue;
    const y1=G0[i], r1=rev(y1);
    for(const b of n2){ const y2=G1[b], r2=R1[b];
      for(const d of n3){ const y3=G2[d]; const z=y2^y3; if(((z|(z>>>1))&FULL)!==FULL) continue; if(agree(y3,r2)!==4) continue;
        const y4=(y1^y2^y3)>>>0; const i4=index.get(y4); if(i4===undefined||!m3[i4]) continue; const r3=R2[d], r4=rev(y4);
        if(agree(y4,r1)!==4||agree(y4,r2)!==4||agree(y4,r3)!==4) continue;
        const Q=[y1,y2,y3,y4], Qs=[r1,r2,r3,r4]; const k=Math.min(...Q), ks=Math.min(...Qs); if(k>ks) continue; if(keep&&!keep(Q,k)) continue; res.push({Q,Qs,key:k}); } } }
  for(const y of S) mark[y&3][index.get(y)]=0;
  return res;
}
// bitset decision search: is there a set of `need` mutually compatible pairs?  (Tomita-style branch and bound with greedy colouring,
// vertices relabelled by decreasing degree; branches whose colour bound is below need are cut.)
let POOL=null;
function pool(n,Wd,depth){ if(POOL&&POOL.n>=n&&POOL.depth>=depth) return POOL; const N=Math.max(n,POOL?POOL.n:0,256), W=(N+31)>>>5, Dp=Math.max(depth,POOL?POOL.depth:0);
  POOL={n:N,depth:Dp,U:[],col:[],P:[],Q:new Int32Array(W),T:new Int32Array(W),adj0:new Int32Array(N*W),adj:new Int32Array(N*W),deg:new Int32Array(N),pos:new Int32Array(N),revs:new Uint32Array(N)};
  for(let d=0;d<=Dp+1;d++){ POOL.U.push(new Int32Array(N)); POOL.col.push(new Int32Array(N)); POOL.P.push(new Int32Array(W)); } return POOL; }
function finalTest(R,need){ const n=R.length; if(n<need) return {pairs:n,best:Math.min(n,need-1),exact:false};
  const Wd=(n+31)>>>5; const PL=pool(n,Wd,need); const {deg,adj0,adj,pos,revs,Q,T}=PL;
  for(let a=0;a<n;a++){ revs[a]=rev(R[a]); deg[a]=0; } adj0.fill(0,0,n*Wd); adj.fill(0,0,n*Wd);
  for(let a=0;a<n;a++){ const x=R[a]; for(let b=a+1;b<n;b++) if(agree(x,R[b])<=4&&agree(x,revs[b])<=4){ adj0[a*Wd+(b>>>5)]|=1<<(b&31); adj0[b*Wd+(a>>>5)]|=1<<(a&31); deg[a]++; deg[b]++; } }
  const ord=new Array(n); for(let i=0;i<n;i++) ord[i]=i; ord.sort((x,y)=>deg[y]-deg[x]||x-y); for(let i=0;i<n;i++) pos[ord[i]]=i;
  for(let a=0;a<n;a++){ const ia=pos[a]*Wd, oa=a*Wd; for(let w=0;w<Wd;w++){ let x=adj0[oa+w]; while(x!==0){ const bit=x&-x; x^=bit; const ib=pos[(w<<5)+31-Math.clz32(bit)]; adj[ia+(ib>>>5)]|=1<<(ib&31); } } }
  let nodes=0, found=null, best=0, aborted=false; const cur=[]; const lim=need-1;
  function expand(d,cnt){ if(++nodes>2e8){ aborted=true; return; } const P=PL.P[d], U=PL.U[d], col=PL.col[d]; let k=0, m=0, left=cnt; for(let w=0;w<Wd;w++) Q[w]=P[w];
    while(left>0){ k++; for(let w=0;w<Wd;w++) T[w]=Q[w]; for(let w=0;w<Wd;w++){ while(T[w]!==0){ const bit=T[w]&-T[w]; const v=(w<<5)+(31-Math.clz32(bit)); Q[w]&=~bit; T[w]&=~bit; left--; U[m]=v; col[m++]=k; const o=v*Wd; for(let x=w;x<Wd;x++) T[x]&=~adj[o+x]; } } }
    const NP=PL.P[d+1];
    for(let i=m-1;i>=0;i--){ if(d+col[i]<=lim) return; const v=U[i]; const o=v*Wd; let c=0; for(let w=0;w<Wd;w++){ let x=P[w]&adj[o+w]; NP[w]=x; while(x!==0){ x&=x-1; c++; } }
      cur.push(v); if(cur.length>best) best=cur.length; if(cur.length>=need){ found=cur.map(i=>R[ord[i]]); return; } if(c>0) expand(d+1,c); if(found||aborted) return; cur.pop(); P[v>>>5]&=~(1<<(v&31)); } }
  const P0=PL.P[0]; P0.fill(0,0,Wd); for(let v=0;v<n;v++) P0[v>>>5]|=1<<(v&31); expand(0,n);
  return {pairs:n,best,aborted,exact:true,set:found,nodes}; }
const RUN=process.env.RUN||'runs5';
const CHECK=!!process.env.CHECK, ORBLOG=!!process.env.ORBLOG;
const NEED=+(process.env.NEED||13);                       // 13 extra pairs = a 29-pair code; NEED=12 exhibits 28-pair codes
const [SPLIT_RES,SPLIT_MOD]=(process.env.SPLIT||'0/1').split('/').map(Number);   // process only phantom-pair orbits = RES mod MOD
const SUF=SPLIT_MOD>1?`_s${SPLIT_RES}of${SPLIT_MOD}`:'';
function filt(src,words){ const out=[]; const n=src.length, k=words.length; for(let i=0;i<n;i++){ const y=src[i]; let ok=true; for(let j=0;j<k;j++) if(agree(y,words[j])!==4){ok=false;break;} if(ok) out.push(y); } return out; }
const out=[]; let T={classes:0,noPh:0,phPairs:0,nQ2:0,nQ3:0,nQ4:0,finals:0,maxBest:0,hits:0,aborted:0};
for(let c=s;c<e;c++){
  const t0=Date.now(); T.classes++;
  const Q1=buildQ1(classes[c]); const Q1s=Q1.map(rev); const U1=[...Q1,...Q1s];
  for(const w of Q1){ if(gcw(w)!=8) throw new Error("gc"); for(const v of Q1){ if(v!==w&&agree(v,w)!=0) throw new Error("latin"); if(agree(w,rev(v))!=4) throw new Error("selforth"); } }
  const canonPh=x=>{ x=x>>>0; return (x&1)?((x^0x55555555)>>>0):x; }; // complement inside the class so that position 0 has low bit 0
  const redPh=l=>l.filter(x=>(x&1)===0).filter(x=>x<=canonPh(rev(x)));   // one per orbit of {complement, reversal}
  const PG=redPh(phantoms(U1,1)), PA=redPh(phantoms(U1,0));
  const rec={c,PG:PG.length,PA:PA.length,nQ2:0,nQ3:0,nQ4:0,finals:0,maxBest:0,hits:0,aborted:0,mode:'sym10'}; if(SPLIT_MOD>1) rec.split=SPLIT_RES+'/'+SPLIT_MOD;
  if(PG.length===0||PA.length===0){ T.noPh++; rec.ms=Date.now()-t0; out.push(rec); fs.appendFileSync(__dirname+`/${RUN}/log_${s}_${e}${SUF}.jsonl`,JSON.stringify(rec)+'\n'); if(verbose) console.log(JSON.stringify(rec)); continue; }
  const C1=Uint32Array.from(cand1(Q1));
  const P1=[]; for(const y of C1) if(agree(y,rev(y))===4) P1.push(y);
  // candidates for the extra RC pairs: one word y<y* per pair with agree(y,y*)<=4 (lists orthogonal to reversal-closed sets are reversal-closed)
  const R1=[]; for(const y of C1){ const r=rev(y); if(y<r&&agree(y,r)<=4) R1.push(y); }
  const okMask=l=>l.map(sx=>{const sr=rev(sx); const m=new Uint8Array(P1.length); for(let i=0;i<P1.length;i++){ const y=P1[i]; if(agree(y,sx)===4&&agree(y,sr)===4) m[i]=1; } return m;});
  const MG=okMask(PG), MA=okMask(PA);
  // merge phantom pairs equivalent under the stabilizer of Q1 u Q1*
  const nG=PG.length,nA=PA.length; const iG=new Map(PG.map((x,i)=>[x,i])), iA=new Map(PA.map((x,i)=>[x,i]));
  const repOf=x=>{ const a=canonPh(x), b=canonPh(rev(x)); return a<b?a:b; };
  const uf=new Int32Array(nG*nA).map((_,i)=>i); const find=x=>{ while(uf[x]!==x){ uf[x]=uf[uf[x]]; x=uf[x]; } return x; };
  const gens=stabilizerGenerators(Q1); rec.gens=gens.length;
  const gensE=gens.map(f=>f.E); for(const f of gens){ for(let t=0;t<200;t++){ const x=t<8?U1[t]:C1[(t*7919)%C1.length]; if(applyE(f.E,x)!==f(x)) throw new Error("explicit form of a generator is wrong"); } const fi=invE(f.E); for(const u of U1) if(applyE(fi,f(u))!==u) throw new Error("inverse is wrong"); }
  const imgIdx=(E,idx)=>{ const xg=repOf(applyE(E,PG[Math.floor(idx/nA)])), xa=repOf(applyE(E,PA[idx%nA])); const sw=E.lm[0][0]>=2; const g2=iG.get(sw?xa:xg), a2=iA.get(sw?xg:xa); if(g2===undefined||a2===undefined) throw new Error("phantom image not in list"); return g2*nA+a2; };
  // generators (Schreier) of the stabiliser H of the phantom pair with index x0
  const stabOfPair=x0=>{ const t=new Map([[x0,ID_E]]); const queue=[x0]; for(let h=0;h<queue.length;h++){ const x=queue[h]; for(const g of gensE){ const y=imgIdx(g,x); if(!t.has(y)){ t.set(y,compE(g,t.get(x))); queue.push(y); } } }
    const seen=new Set([ID_KEY]); const out=[]; for(const x of queue) for(const g of gensE){ const y=imgIdx(g,x); const sE=compE(invE(t.get(y)),compE(g,t.get(x))); const k=keyE(sE); if(seen.has(k)) continue; seen.add(k); if(imgIdx(sE,x0)!==x0) throw new Error("Schreier generator moves the phantom pair"); for(const u of U1) if(!U1.includes(applyE(sE,u))) throw new Error("Schreier generator moves Q1 u Q1*"); out.push(sE); }
    return {orbit:queue.length,gensH:out}; };
  for(const f of gens){ const mapG=PG.map(x=>repOf(f(x))), mapA=PA.map(x=>repOf(f(x)));
    for(let gi=0;gi<nG;gi++) for(let ai=0;ai<nA;ai++){ let g2,a2; if(f.cs){ g2=iG.get(mapA[ai]); a2=iA.get(mapG[gi]); } else { g2=iG.get(mapG[gi]); a2=iA.get(mapA[ai]); }
      if(g2===undefined||a2===undefined) throw new Error("phantom image not in list"); const x=find(gi*nA+ai), y=find(g2*nA+a2); if(x!==y) uf[x]=y; } }
  let cacheY1=-1, cacheC=null, orbNo=-1;
  for(let gi=0;gi<PG.length;gi++){ for(let ai=0;ai<PA.length;ai++){ if(find(gi*nA+ai)!==gi*nA+ai) continue; orbNo++; if(orbNo%SPLIT_MOD!==SPLIT_RES) continue; T.phPairs++; rec.orbits=(rec.orbits||0)+1;
    const mg=MG[gi], ma=MA[ai]; const W=[]; for(let i=0;i<P1.length;i++) if(mg[i]&&ma[i]) W.push(P1[i]);
    const ctx={}; const L2=cliquesIn(W,Q=>classOf(Q)<=c,ctx); rec.nQ2+=L2.length;
    // index of the pairs of L2 (a stored clique is determined by its first three words) and their orbits under H
    const idMap=new Map(); L2.forEach((q,i)=>{ let a=idMap.get(q.Q[0]); if(!a){ a=new Map(); idMap.set(q.Q[0],a); } let b=a.get(q.Q[1]); if(!b){ b=new Map(); a.set(q.Q[1],b); } if(b.has(q.Q[2])) throw new Error("clique listed twice"); b.set(q.Q[2],i); });
    const idGet=Q=>{ const a=idMap.get(Q[0]); if(!a) return -1; const b=a.get(Q[1]); if(!b) return -1; const i=b.get(Q[2]); return i===undefined?-1:i; };
    const {orbit:orbSize,gensH}=stabOfPair(gi*nA+ai); let orbKey=null;
    if(gensH.length){ const u2=new Int32Array(L2.length).map((_,i)=>i); const f2=x=>{ while(u2[x]!==x){ u2[x]=u2[u2[x]]; x=u2[x]; } return x; }; const im=[0,0,0,0], ims=[0,0,0,0], oq=[0,0,0,0];
      const mask=new Uint8Array(P1.length), inW=new Set(W);
      for(const h of gensH){ for(let t=0;t<W.length;t+=Math.max(1,W.length>>6)) if(!inW.has(applyE(h,W[t]))) throw new Error("H does not preserve W");
        for(let i=0;i<L2.length;i++){ const Q=L2[i].Q; let k1=0xFFFFFFFF, k2=0xFFFFFFFF; for(let j=0;j<4;j++){ const w=applyE(h,Q[j]); im[j]=w; if(w<k1) k1=w; const r=rev(w); ims[j]=r; if(r<k2) k2=r; }
          const src=k1<k2?im:ims; for(let j=0;j<4;j++) oq[src[j]&3]=src[j]; const j2=idGet(oq); if(j2<0) throw new Error("image of a clique pair under H is not in the list"); const a=f2(i), b=f2(j2); if(a!==b) u2[a]=b; } }
      const mn=new Uint32Array(L2.length).fill(0xFFFFFFFF); for(let i=0;i<L2.length;i++){ const r=f2(i); if(L2[i].key<mn[r]) mn[r]=L2[i].key; } orbKey=new Uint32Array(L2.length); for(let i=0;i<L2.length;i++) orbKey[i]=mn[f2(i)]; }
    rec.nH=(rec.nH||0)+(gensH.length?1:0); let qi=-1; const hits0=rec.hits;
    // The words orthogonal to a clique pair are obtained by successive filtering; pairs sharing y1 (then y2) are
    // consecutive in L2, so the first filters are shared.  All filters keep the order of the source list.
    let lastY1=-1, lastY2=-1, N1=null, N2=null;
    for(const q2 of L2){ qi++; if(orbKey&&orbKey[qi]!==q2.key) continue; rec.nQ2rep=(rec.nQ2rep||0)+1; const U2=[...q2.Q,...q2.Qs]; const y1=q2.Q[0], y2=q2.Q[1];
      if(y1!==lastY1){ N1=filt(W,[y1,q2.Qs[0]]); lastY1=y1; lastY2=-1; }
      if(y2!==lastY2){ N2=filt(N1,[y2,q2.Qs[1]]); lastY2=y2; }
      const k2=q2.key; let W3=filt(N2,[q2.Q[2],q2.Qs[2],q2.Q[3],q2.Qs[3]]); if(!orbKey) W3=W3.filter(y=>y>k2&&rev(y)>k2);   // without H: later pairs have larger key, all their 8 words exceed k2
      // with H: later pairs lie in H-orbits of smallest key >= k2; a pair found below is in L2 exactly when its class index is <= c
      const keep3=orbKey?((Q,k)=>{ const j=idGet(Q); if(CHECK&&(j>=0)!==(classOf(Q)<=c)) throw new Error("list membership differs from the class test"); return j>=0&&orbKey[j]>=k2; }):((Q,k)=>k>k2&&classOf(Q)<=c);
      let C2=null;
      const L3=cliquesSub(ctx,W3,keep3); rec.nQ3+=L3.length;
      for(const q3 of L3){ const U3=[...q3.Q,...q3.Qs];
        const k3=q3.key; const W4=filt(W3,U3).filter(y=>y>k3&&rev(y)>k3); let C3=null;
        const L4=cliquesSub(ctx,W4,(Q,k)=>k>k3&&keep3(Q,k)); rec.nQ4+=L4.length;
        for(const q4 of L4){
          if(C2===null){ if(cacheY1!==y1){ cacheC=filt(R1,[y1,q2.Qs[0]]); cacheY1=y1; } C2=filt(cacheC,[q2.Q[1],q2.Qs[1],q2.Q[2],q2.Qs[2],q2.Q[3],q2.Qs[3]]); }
          if(C3===null) C3=filt(C2,U3);
          const reps=filt(C3,[...q4.Q,...q4.Qs]);   // = representatives of the candidate pairs orthogonal to all 24 words, in the order of C1
          const r=finalTest(reps,NEED); rec.finals++; if(r.best>rec.maxBest) rec.maxBest=r.best; if(r.aborted){ T.aborted++; rec.aborted=(rec.aborted||0)+1; }
          if(r.best>=NEED){ rec.hits++; console.log("HIT",c,JSON.stringify({Q1:Q1.map(str),Q2:q2.Q.map(str),Q3:q3.Q.map(str),Q4:q4.Q.map(str),set:r.set.map(str)})); }
        } } }
    if(ORBLOG) console.log('ORBRES',c,orbNo,rec.hits>hits0?1:0,'orbit',orbSize,'gensH',gensH.length,'L2',L2.length);
  } }
  rec.ms=Date.now()-t0; out.push(rec); if(verbose) console.log(JSON.stringify(rec)); fs.appendFileSync(__dirname+`/${RUN}/log_${s}_${e}${SUF}.jsonl`,JSON.stringify(rec)+'\n');
  T.nQ2+=rec.nQ2; T.nQ3+=rec.nQ3; T.nQ4+=rec.nQ4; T.finals+=rec.finals; T.hits+=rec.hits; if(rec.maxBest>T.maxBest) T.maxBest=rec.maxBest;
}
console.log("SUMMARY",s,e,JSON.stringify(T));
fs.writeFileSync(__dirname+`/${RUN}/chain_${s}_${e}${SUF}.json`,JSON.stringify({range:[s,e],T,out}));
'''
JS_FILES['agg4.js'] = r'''// totals of a run directory (default runs4).  Records of a class processed in SPLIT parts are merged;
// a class counts as done only when all parts res/mod are present.  If a class has parts for several moduli, the largest
// modulus with all parts present is used.
const fs=require('fs');const dir=process.argv[2]||'runs4';
const whole=new Map(), parts=new Map(); let bad=0;
for(const f of fs.readdirSync(dir).filter(f=>f.startsWith('log_')))for(const l of fs.readFileSync(dir+'/'+f,'utf8').split('\n')){if(!l.trim())continue;let r;try{r=JSON.parse(l)}catch(e){bad++;continue}
  if(r.split){const [res,mod]=r.split.split('/').map(Number); if(!parts.has(r.c))parts.set(r.c,new Map()); parts.get(r.c).set(res+'/'+mod,r);} else whole.set(r.c,r);}
const K=['nQ2','nQ3','nQ4','finals','hits','aborted','orbits','ms','nQ2rep'];
for(const [c,m0] of parts){ if(whole.has(c)) continue; const mods=[...new Set([...m0.keys()].map(k=>+k.split('/')[1]))].sort((x,y)=>y-x); let mod=0; for(const d of mods){ let all=true; for(let i=0;i<d;i++) if(!m0.has(i+'/'+d)) all=false; if(all){ mod=d; break; } } if(!mod) continue;   // the finest complete splitting is used
  const m=new Map([...m0].filter(([k])=>+k.split('/')[1]===mod));
  const first=m.get('0/'+mod); const r={c,PG:first.PG,PA:first.PA,gens:first.gens,maxBest:0,merged:mod}; for(const k of K) r[k]=0; for(const x of m.values()){ for(const k of K) r[k]+=x[k]||0; r.maxBest=Math.max(r.maxBest,x.maxBest||0); if(x.mode) r.mode=x.mode; } whole.set(c,r); }
let T={nQ2:0,nQ3:0,nQ4:0,finals:0,hits:0,aborted:0,orbits:0,ms:0},mb=0,noPh=0;const hist={};
for(const r of whole.values()){ for(const k of K) T[k]+=r[k]||0; mb=Math.max(mb,r.maxBest||0); hist[r.maxBest||0]=(hist[r.maxBest||0]||0)+1; if(!r.PG||!r.PA) noPh++; }
const missing=[];for(let c=0;c<11509;c++)if(!whole.has(c))missing.push(c);
const ranges=[];for(let i=0;i<missing.length;){let j=i;while(j+1<missing.length&&missing[j+1]===missing[j]+1)j++;ranges.push(missing[i]===missing[j]?''+missing[i]:missing[i]+'-'+missing[j]);i=j+1}
let hitLines=0; for(const f of fs.readdirSync(dir).filter(f=>f.includes('stdout'))) for(const l of fs.readFileSync(dir+'/'+f,'utf8').split('\n')) if(l.startsWith('HIT')) hitLines++;
console.log(JSON.stringify({done:whole.size,of:11509,hits:T.hits,hitLines,maxBest:mb,aborted:T.aborted,badLines:bad,noPh,orbits:T.orbits,nQ2:T.nQ2,nQ3:T.nQ3,nQ4:T.nQ4,finals:T.finals,cpu_h:+(T.ms/3.6e6).toFixed(2),hist,decClasses:[...whole.values()].filter(r=>r.mode==='dec').map(r=>r.c).sort((x,y)=>x-y),symClasses:[...whole.values()].filter(r=>r.mode==='sym10').map(r=>r.c).sort((x,y)=>x-y),nQ2rep:[...whole.values()].reduce((t,r)=>t+(r.nQ2rep||0),0),nmissing:missing.length,missing:ranges.slice(0,40)}));
if(process.argv[3]==='table') fs.writeFileSync(dir+'/table.json',JSON.stringify([...Array(11509).keys()].map(c=>{const r=whole.get(c)||{};return ['PG','PA','gens','orbits','nQ2','nQ3','nQ4','finals','maxBest','hits'].map(k=>r[k]||0)})));
if(process.argv[3]==='cmp'){ // compare with another run directory's unsplit logs
  const other=new Map(); const d2=process.argv[4]; for(const f of fs.readdirSync(d2).filter(f=>f.startsWith('log_')))for(const l of fs.readFileSync(d2+'/'+f,'utf8').split('\n')){if(!l.trim())continue;const r=JSON.parse(l); other.set(r.c,r);}
  let same=0,diff=0; for(const [c,r] of other){ const w=whole.get(c); if(!w) continue; const ok=['PG','PA','gens','orbits','nQ2','nQ3','nQ4','finals','maxBest','hits'].every(k=>(r[k]||0)===(w[k]||0)); if(ok) same++; else { diff++; if(diff<5) console.log('DIFF',JSON.stringify(r),JSON.stringify(w)); } }
  console.log(JSON.stringify({compared:same+diff,same,diff})); }
'''
JS_FILES['launch5.sh'] = r'''#!/bin/bash
# usage: launch5.sh <from> <to> <chunk> <procs>   (chunk-level locks allow several launchers at once)
cd "$(dirname "$0")"
mkdir -p runs5
seq $1 $3 $(( $2 - 1 )) | xargs -P $4 -I{} sh -c 'e=$(( {} + '$3' )); mkdir runs5/lock_{}_$e 2>/dev/null || exit 0; RUN=runs5 node chain5.js {} $e > runs5/stdout_{}.txt 2>&1'
'''


def main(argv):
    import json, sys, time
    sys.setrecursionlimit(100000)
    t0 = time.time()
    classes = load_classes()
    class_index = {",".join(map(str, k)): i for i, k in enumerate(classes)}
    check(len(classes) == 11509 and len(class_index) == 11509)
    if argv[:1] == ["--emit-js"]:
        import os
        d = argv[1]
        os.makedirs(d, exist_ok=True)
        for name, text in JS_FILES.items():
            with open(os.path.join(d, name), "w") as f:
                f.write(text)
        with open(os.path.join(d, "level1.json"), "w") as f:
            json.dump(classes, f, separators=(",", ":"))
        print("wrote", sorted(JS_FILES) + ["level1.json"], "to", d)
        return
    if argv[:1] == ["--table"]:
        for c, row in enumerate(load_results()):
            print(json.dumps(dict(zip(("c",) + RESULT_FIELDS, [c] + row))))
        return
    if argv[:1] == ["--level1"]:
        nr, ns, cl = level1()
        print("swap-classes of local types:", nr, "multisets:", ns, "classes:", len(cl))
        check(cl == classes, "level 1 differs from the embedded class list")
        print("the embedded class list is reproduced exactly")
        return
    if argv[:1] == ["--full"]:
        # the complete search in pure Python (very slow; use class ranges and many processes, or the JavaScript)
        lo = int(argv[1]) if len(argv) > 1 else 0
        hi = int(argv[2]) if len(argv) > 2 else len(classes)
        table = load_results()
        hits = 0
        for c in range(lo, hi):
            rec, found = search_class(c, classes, class_index)
            row = [rec.get(k, 0) for k in RESULT_FIELDS]
            same = row == table[c]
            if c in DEC_CLASSES:       # maxBest of the table is a lower bound there; all other columns must be equal
                i = RESULT_FIELDS.index("maxBest")
                same = row[:i] + row[i + 1:] == table[c][:i] + table[c][i + 1:] and row[i] >= table[c][i]
            if c in SYM_CLASSES:       # only the columns that do not depend on the reduction are comparable
                same = all(rec.get(k, 0) == table[c][RESULT_FIELDS.index(k)] for k in ("PG", "PA", "gens", "orbits", "nQ2", "hits"))
            print(json.dumps(rec), "matches table:", same, flush=True)
            check(same, "class %d differs from the table" % c)
            hits += len(found)
            for h in found:
                print("HIT (a 29-pair code):", json.dumps({k: [original(x) for x in v] for k, v in h.items()}))
        print("classes", lo, "to", hi - 1, "done; hits:", hits)
        return

    # ---- default: what the sandbox re-runs ----
    lemma_arithmetic()
    print("exact arithmetic of Lemmas 1, 2, 4, 5: ok")
    check(len(WITNESS) == 28 and is_gcrc_code(WITNESS))
    print("lower bound: the 28 words of PR #1015 form a GCRC(16,12,8) code")
    table = load_results()
    check(len(table) == len(classes))
    col = {k: i for i, k in enumerate(RESULT_FIELDS)}
    tot = {k: sum(r[col[k]] for r in table) for k in ("orbits", "nQ2", "nQ3", "nQ4", "finals", "hits")}
    mb = max(r[col["maxBest"]] for r in table)
    print("table of the complete run (JavaScript, not re-run here): classes", len(table), "totals", json.dumps(tot),
          "largest number of extra pairs", mb, "(13 needed)")
    check(tot["hits"] == 0 and mb == 12)
    for c in SAMPLE:
        rec, found = search_class(c, classes, class_index)
        row = [rec.get(k, 0) for k in RESULT_FIELDS]
        check(row == table[c] and not found, "class %d differs from the table" % c)
        print("class", c, "re-run in Python:", json.dumps(rec), "= table; %.0f s" % (time.time() - t0), flush=True)
    # the search rediscovers 28-pair codes: same class, stop at 12 extra pairs and check the code directly
    rec, found = search_class(DEMO, classes, class_index, need=12)
    check(found)
    h = found[0]
    reps = [original(x) for x in h["Q1"] + h["Q2"] + h["Q3"] + h["Q4"] + h["rest"]]
    check(len(reps) == 28 and is_gcrc_code(reps))
    print("class", DEMO, "with target 12: the search returns a 28-pair code, verified directly:", " ".join(reps))
    print("This run certifies 28 <= GCRC(16,12,8) <= 29: the 28 words above, and no 30 pairs (README section 0:")
    print("at most 15 words per bucket, and 60 words would force 256 > 240 agreements with reversals).")
    print("The complete search recorded in the table found no 29-pair code; it is not re-run here, so the")
    print("printed interval is not narrowed.  See README.md sections 7 and 8 for what that result rests on.")
    print(json.dumps({"interval": ["28", "29"]}))

if __name__ == "__main__":
    import sys
    main(sys.argv[1:])
