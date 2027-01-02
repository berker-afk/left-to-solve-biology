"""GC(16,12,8) rigidity and a 64-parent exclusion for 29 RC pairs."""
from collections import Counter
from itertools import combinations, permutations, product
from math import prod
import json
from itertools import combinations_with_replacement as lists
from math import comb


def check(ok):
    if not ok:
        raise ArithmeticError("failed certificate")


def parent_obstruction():
    for m in (16, 17):
        scores = {h: sum(comb(x, 2) for x in h)
                  for h in lists(range(m + 1), 4) if sum(h) == m}
        best = min(scores.values())
        if m == 17:
            check(15 * best > 3 * comb(m, 2))
        else:
            check(15 * best == 3 * comb(m, 2))
            check([h for h in scores if scores[h] == best] == [(4, 4, 4, 4)])
    print("Each parent has two-column multiplicity four.")
    matches = [[] for _ in range(6)]
    for r in lists(range(16), 6):
        if sum(r[-2:]) > 20 or sum(r[-3:]) > 28:
            continue
        h, rem = divmod(sum(r)-16, 4)
        if rem == 0 and 0 <= h <= 5 and sum(x*x for x in r) == 256+16*h:
            matches[h].append(r)
    check(matches == [[], [], [], [], [], [(0, 0, 8, 8, 8, 12)]])
    print("Possible alternate match profiles grouped by h:", matches)
    check(all(4*(f-1) < 16 for f in (2, 4)))
    pairs = [r for r in lists(range(-8, 9), 3)
             if sum(r) == 0 and 2*sum(x*x for x in r) == 256]
    check(pairs == [(-8, 0, 8)])
    print("F=0 pair deviations:", pairs)
    fixed = [r for r in lists(range(-8, 9, 2), 6)
             if sum(r) == 0 and sum(x*x for x in r) == 256]
    check(fixed == [(-8, -8, 0, 0, 8, 8)])
    print("F=6 row deviations:", fixed)
    check(60*4 < 2*8*4*4 == 64*4)
    print("Pass: exclusion of 64-word parents, not a general upper bound.")


def mul(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        if a & 16:
            a ^= 19
        b >>= 1
    return result


def witness():
    words = ["".join("ATCG"[(mul(a, x) >> 2) ^ b] for x in range(16))
             for a in range(1, 16) for b in range(4)]
    check(len(set(words)) == 60)
    for word in words:
        check(len(word) == 16 and set(word) <= set("ACGT"))
        check(sum(x in "CG" for x in word) == 8)
    def hist(L):
        return Counter(sum(u != v for u, v in zip(w, z))
                       for w,z in combinations(L, 2))
    check(hist(words) == {12: 1680, 16: 90})
    check(hist(words+[x*16 for x in "ACGT"]) == {12: 1920, 16: 96})
    return words


def attained_restricted_bound():
    # Seed strings and affine construction: mrcoven94-160, PR #1015.
    alphabet = "ATCG"
    seed = ("GGACCGATTCCTCTAA", "GCTCTAGGATGGTCAA", "CAACTTTCGCTGGACA")
    rows = {"AAAAAAAATTTTTTTT"}
    for word in seed:
        for generator in (word, word[::-1]):
            rows |= {"".join(alphabet[alphabet.index(x) ^ alphabet.index(y)]
                             for x, y in zip(r, generator)) for r in rows}
    gc = {w for w in rows if sum(x in "CG" for x in w) == 8}
    check(len(gc) == 60 and all(len(w) == 16 for w in gc))
    check(all(sum(x != y for x, y in zip(a, b)) >= 12 for a, b in combinations(gc, 2)))
    rc = lambda w: w[::-1].translate(str.maketrans("ACGT", "TGCA"))
    check({rc(w) for w in gc} == gc)
    check(sum(w < rc(w) for w in gc) == 28)
    print("PR #1015 witness: 28 free RC pairs inside an ordinary optimum.")


def ordinary_bound():
    # Check every sorted histogram, even allowing extra non-GC words.
    for m in (15, 16):
        scores = {h: sum(comb(x, 2) for x in h)
                  for h in lists(range(m + 1), 4) if sum(h) == m}
        best = min(scores.values())
        check(15*best == 3*comb(m, 2))
        winners = [h for h in scores if scores[h] == best]
        if m == 16:
            check(winners == [(4,4,4,4)])
            check(15*8 not in (16*7, 16*8))
        else:
            check(winners == [(3,4,4,4)])
            check(15*7 == 15*min(sum(z) for z in combinations(winners[0],2)))
    # The only non-clique component sizes have enough independent masks.
    for k, parts in [(1, (8,)), (2, (8,8)), (2, (12,))]:
        min_nullities = [(b-1).bit_length() for b in parts]
        check(sum(b-4 for b in parts) == 4*k)
        check(sum(b-r-1 for b,r in zip(parts,min_nullities)) <= 4*k)


def det(M):
    return sum((-1)**sum(x > y for x,y in combinations(p,2)) *
               prod(M[i][j] for i,j in enumerate(p))
               for p in permutations(range(len(M))))


def signed_matrix(r):
    # An invertible principal submatrix with its first row switched to +1.
    edges = list(combinations(range(1,r),2))
    count = 0
    for signs in product((-1,1), repeat=len(edges)):
        K = [[1]*r for _ in range(r)]
        for (i,j),s in zip(edges,signs):
            K[i][j] = K[j][i] = s
        if det(K) == 0:
            continue
        count += 1
        check(all(v == -1 for v in signs))
        for v in product((-1,1), repeat=r):
            enlarged = [row+[z] for row,z in zip(K,v)] + [list(v)+[1]]
            if det(enlarged) == 0:
                check(any(all(u == s*w for u,w in zip(row,v))
                          for row in K for s in (-1,1)))
    check(count == 1)
    feasible = []
    for sizes in lists(range(1,17),r):
        if sum(sizes) != 16:
            continue
        q = [sum(a*b for a,b in combinations(sizes[:i]+sizes[i+1:],2))
             for i in range(r)]
        if all(t%8 == 0 for t in q):
            feasible.append((sizes, tuple(t//8 for t in q)))
    if r == 3:
        check(feasible == [((4,4,8), (4,4,2))])
    else:
        check(feasible == [((4,4,4,4), (6,6,6,6))])
    sizes, delta = feasible[0]
    # Possible defective-row signed group sums. A group sum b_j
    # forces an occupied group if nonzero; defects force empty groups.
    types = set()
    for z in product(*(range(-a,a+1) for a in sizes)):
        if sum(map(abs,z)) > 8:
            continue
        m = [2*u-sum(z) for u in z]
        if not any(m) or any(t not in (-8,0,8) for t in m):
            continue
        if any(v and w for v,w in zip(z,m)):
            continue
        types.add(tuple(i for i,t in enumerate(z) if t))
        check(sorted(abs(v) for v in z if v) == [4,4])
    check(types == set(combinations(range(r),2)))
    defect_count = sum(delta) // (r-2)
    check(defect_count == (10 if r == 3 else 12))
    check(all(defect_count-delta[i] == 6 for i in range(r) if sizes[i] == 4))
    # Counts in any two size-four groups, from single- and double-incidence.
    check(4*30 == 6*4 + 48*2)
    check(16*14 == 2*4*4 + 48*2*2)
    if r == 3:
        check(60-defect_count-48 == 2)
    print("rank",r,"group sizes",sizes,"defects per column",delta)


if __name__ == "__main__":
    ordinary_bound()
    signed_matrix(3)
    signed_matrix(4)
    parent_obstruction()
    attained_restricted_bound()
    words = witness()
    print(json.dumps({"table": "GC", "n": 16, "d": 12, "w": 8, "words": words}))
    print(json.dumps({"interval": [str(len(words)), str(4*15)]}))
