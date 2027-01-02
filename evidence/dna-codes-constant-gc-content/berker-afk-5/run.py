"""Certificate for ordinary GC(8,6,4) and rigidity at equality. See README.md."""
from collections import Counter
from itertools import combinations, product
import json
from math import comb


def check(test):
    if not test:
        raise ValueError("invalid certificate")


def distance(x, y):
    return sum(a != b for a, b in zip(x, y))


def example():
    words = """AATTCCGG TTAAGGCC CCGGAATT GGCCTTAA
ATCGTAGC TAGCATCG CGATGCTA GCTACGAT
ATGCGCAT TACGCGTA CGTATACG GCATATGC
ACTGGTCA TGACCAGT CAGTTGAC GTCAACTG
ACACTGTG TGTGACAC CACAGTGT GTGTCACA
AGGACTTC TCCTGAAG CTTCAGGA GAAGTCCT
AGCTAGCT TCGATCGA CTAGCTAG GATCGATC
""".split()
    check(len(words) == len(set(words)) == 28)
    for w in words:
        check(len(w) == 8 and set(w) <= set("ACGT"))
        check(sum(c in "CG" for c in w) == 4)
    check(Counter(distance(a, b) for a, b in combinations(words, 2))
          == {6: 336, 8: 42})
    # Independent one-point extension scan just for this example.
    extras = ["".join(t) for t in product("ACGT", repeat=8)
              if all(distance(t, w) >= 6 for w in words)]
    check(extras == [a * 8 for a in "ACGT"])
    return words


def bucket(m):
    # Enumerate every histogram; DP state: (total GC, agreeing pairs).
    hist = [(a, b, c, m-a-b-c) for a in range(m+1)
            for b in range(m-a+1) for c in range(m-a-b+1)]
    check(len(hist) == comb(m+3, 3))
    scores = {h: sum(comb(x, 2) for x in h) for h in hist}
    best = min(scores.values())
    check(best == (4 if m == 8 else 3))
    check(best * 7 == comb(m, 2))
    dp = {(0, 0)}
    for _ in range(7):
        dp = {(g + h[0] + h[1], p + cost)
              for g, p in dp for h, cost in scores.items()
              if p + cost <= comb(m, 2)}
    # By exchanging classes, suppose the shared letter is GC.
    eligible = {(g, p) for g, p in dp if g == 3*m}
    if m == 8:
        check(not eligible)
    else:
        check(eligible == {(21, 21)})
        winners = [h for h, score in scores.items() if score == best]
        check(min(h[0]+h[1] for h in winners) == 3)
        check({h for h in winners if h[0]+h[1] == 3}
              == {(1, 2, 2, 2), (2, 1, 2, 2)})


def signed_graph_certificate():
    # Local signs on a four-point support.
    def sub(k, n):
        return list(combinations(range(n), k))
    pairs4 = sub(2, 4)
    local = 0
    for bits in product((-1, 1), repeat=6):
        h = dict(zip(pairs4, bits))
        if all(sum(h[e] for e in pairs4 if i in e) == 1 for i in range(4)):
            check(all(h[i,j]*h[j,k]*h[i,k] == -1 for i,j,k in sub(3, 4)))
            local += 1
    check(local == 3)

    # Take 012 positive. Each outside vertex extends exactly one
    # of its edges positively; the missing indices are 0,0,1,1,2.
    P, T, unknown = sub(2, 8), sub(3, 8), list(combinations(range(3, 8), 2))
    signs = {(0,1): 1, (0,2): 1, (1,2): 1}
    for x in range(3, 8):
        for i in range(3):
            signs[i,x] = 1 if i == (x-3)//2 else -1
    survivors = 0
    for bits in product((-1, 1), repeat=len(unknown)):
        signs.update(zip(unknown, bits))
        check(len(signs) == 28)
        pos = [(i,j,k) for i,j,k in T
               if signs[i,j]*signs[j,k]*signs[i,k] == 1]
        q = {e: 0 for e in P}
        for t in pos:
            for e in combinations(t, 2):
                q[e] += 1
        if max(q.values()) > 3:
            continue
        if any(sum(q[e] for e in combinations(t, 2)) != 8 for t in pos):
            continue
        survivors += 1
        # q>0 selects pairs that each must occur six times.
        allowed = [s for s in sub(4, 8)
                   if not any(t in pos for t in combinations(s, 3))]
        check(allowed)
        demand = 6 * sum(q[e] > 0 for e in P)
        cap = 28 * max(sum(q[e] > 0 for e in combinations(s, 2))
                       for s in allowed)
        check((demand, cap) == (126, 112))
        check(demand > cap)
    check(len(unknown) == 10 and survivors == 1)


if __name__ == "__main__":
    words = example()
    bucket(8)
    bucket(7)
    signed_graph_certificate()
    print(json.dumps({"table": "GC", "n": 8, "d": 6, "w": 4, "words": words}))
    print(json.dumps({"interval": [str(len(words)), str(4*7)]}))
