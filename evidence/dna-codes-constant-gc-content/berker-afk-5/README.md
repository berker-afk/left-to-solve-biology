# Ordinary GC(8,6,4): exact bound, rigidity and unique completion

The ordinary maximum is \(A_4^{GC}(8,6,4)=28\). **Every** optimum admits
precisely four further words at distance at least six if the weight restriction
is dropped. These four words are mutually at distance eight, giving a unique
32-word completion. After independently permuting C/G and A/T in each
position, the extra words are the four constant words and each original word
has exactly two occurrences of each letter. The distance-eight graph of the
original code is seven disjoint four-cliques.

This is the ordinary, not reverse-complement, entry at row 8, column 6 of
the [Gaborit–King table](https://rambutan.umassmed.edu/king/dnacodes.html).
The table lists 28 from variable-neighborhood search with no optimality
marker. I do not claim the numerical lower bound is new, or priority for
the elementary numerical upper bound: it also follows by shortening from
the marked entry at (7,6,3), using [King](https://arxiv.org/abs/math/0306197).
The contribution here is a self-contained exhaustive certificate with a
stronger equality theorem and an unrestricted one-point extension bound.
[PR #1076, Smart-turtle-1](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1076)
gives the related RC result, discusses seven-row buckets and uses a related
finite-field construction. This proof does not assume an RC symmetry.

## Witness and numerical upper certificate

For the 28 displayed words in the program, use the nonzero slopes \(a\)
in the field of eight elements modulo \(z^3+z+1\), the positions \(x=0,\ldots,7\)
in coefficient-bit order, and all four offsets \(b\). Take the top two bits
of \(ax\) XOR \(b\) in ATCG order. Direct verification of the resulting list
checks all 378 distances. The program also tests all 65,536 possible
unrestricted one-word extensions for this example. The universal completion
theorem below is independent of that scan.

Suppose a column contains \(m\) occurrences of one letter. Take these
words and delete the column. By interchanging the two classes globally we
may assume this was a GC letter. There must be \(3m\) GC entries left and
at most \(\binom m2\) agreements across unordered pairs in the other seven
columns. The routine named bucket exhausts all four-bin histograms, adding
their GC counts and their costs (sums of binomial coefficients of order two)
in a seven-stage dynamic program. It discards only partial sums exceeding
the agreement budget. This is a relaxation, so nonexistence suffices.

For \(m=8\), the minimum cost per column is four, requiring 2,2,2,2
everywhere and hence 28 instead of 24 GC entries. Thus even a subset of
eight in one bucket is impossible, giving the bound \(4\cdot 7=28\).
For \(m=7\), each column must cost exactly three: its counts are 2,2,2,1
and the singleton is in the shared class, since each column contributes
at least three GC letters and the required total is 21. Every pair in that
bucket agrees exactly once after shortening.

## Consequences for an arbitrary optimum

Every column has seven of each letter. Two rows that agree anywhere are
at distance six, and all other pairs are at distance eight. Let \(B\) be
the adjacency matrix for distance eight. Each row has \(8\cdot6=48\)
agreements with others, so \(B\) is 3-regular. For any two distinct positions,
the 4-by-4 table of joint occurrences has all entries 2 except that one
entry in each row and each column is 1, within the same GC or AT class.
Consequently both classes have supports forming a multiset of 28 four-sets
on eight points with each point in 14 supports and each pair in six.

Form three 28-by-8 arrays \(V,C,A\): the first takes values +1 for GC
and -1 for AT; the second is +1 for C, -1 for G, and 0 otherwise; the
third is +1 for A, -1 for T, and 0 otherwise. The joint tables give
pairwise orthogonal column spaces, \(V^tV=32I-4J\) and
\(C^tC=2H\), where \(H\) has diagonal 7 and all off-diagonal entries
in \(\{+1,-1\}\). The same description holds for \(A\).
Here \(J\) is all ones. Entrywise the number of agreements minus two is
\[
 M=VV^t/4+CC^t/2+AA^t/2=6I-2B .
\]
Since \(V\mathbf1=0\), we have \(MV=8V\) and \(BV=-V\).
Among the three distance-eight neighbors of a row, exactly one shares
its class at any specified position; that neighbor has the opposite
letter in this class.

Take a row with GC support \(S\), and denote its nonzero C-array signs
by \(c_i\). From \(MC=CH\), at every \(i\in S\) we obtain
\[
 8c_i=7c_i+\sum_{j\in S\setminus\{i\}}c_j H_{ji}.
\]
Thus on \(S\) the edge signs \(c_i c_j H_{ij}\) sum to one at each
vertex. The negative edges form a perfect matching. Every triangle in a
support therefore has negative edge product, also for the original signs
\(H_{ij}\), since vertex signs cancel. This reasoning works separately
for the other class.

## Exhaustive obstruction to any positive triangle

Let \(q_e\) count positive triangles through an edge. Each triple is in
at most four supports: by inclusion-exclusion the number of supports
disjoint from the triple is \(28-3\cdot14+3\cdot6-t=4-t\), where \(t\)
is its multiplicity. Each edge needs 12 triangle incidences from its six
supports. So at least three of its six possible third points give negative
triangles, and \(q_e\le3\).

Assume there is a positive triangle \(T\). For each outside vertex \(x\),
an odd number of the three triangles consisting of \(x\) and an edge of
\(T\) are positive, because the product over the four triangles is +1.
They cannot all be positive: each support through \(x\) would contain
at most one vertex of \(T\), but there are \(3\cdot6=18\) incidences
in just 14 such supports. Thus exactly one is positive. In particular,
\(\sum_{e\subset T}q_e=3+5=8\), and the three counts must be 3,3,2.

Number the triangle 0,1,2 and flip vertex signs to make all three edges
positive. Each other point has two equal signs toward the triangle and one
different; flip that point to make the single different sign positive.
The distinct-sign index is the vertex omitted by the unique positive
extension. Up to point permutations these indices are 0,0,1,1,2. Only
ten edge signs remain. The program tests all 1,024 assignments, checking
the bounds on \(q\) and its sum for **every** positive triangle. Exactly
one survives. It has 21 edges with positive \(q\), requiring 126 edge
incidences, while exhaustive enumeration of all 70 four-sets shows that
each allowed support contributes at most four such edges, for a total
at most 112. This contradiction eliminates every positive triangle.

## Completion

When all triangles are negative, flipping signs at vertices makes every
edge negative: keep vertex 0 and multiply each other vertex by
\(-H_{0i}\). This is just swapping C and G locally. Do the same
independently for A and T. Now \(C^tC=A^tA=16I-2J\); consequently all
three arrays have zero row sums. Each word uses each letter twice.
Every joint table has ones on the diagonal and twos elsewhere. Adding
the four constant words gives an orthogonal array of strength two and
index two, with distances at least six.

The pairwise orthogonal column spaces and these three Gram matrices give
\(M^2=8M\), so \(B^2=2B+3I\). Every two distinct nonadjacent vertices
have no common neighbor, hence the cubic graph is seven four-cliques.
Also \(M\) has rank \(\mathrm{tr}(M)/8=21\).
Represent a word by its 24 features \((V/2,C/\sqrt2,A/\sqrt2)\).
The 28 vectors span the entire 21-dimensional space with each of the
three coordinate sums zero. They sum to zero by column balance. Any
word at distance at least six from every row has nonpositive inner
product with each vector, so every such inner product vanishes. Its
three feature sequences must each be constant. As these features
distinguish the letters, that word is constant. This proves uniqueness
of the unrestricted completion.

## Reproduction

Run the Python program with Python 3.12, standard library only. It uses
exact integers, no tolerances and no external solver or data. The last
two lines are the explicit ordinary code and the interval for its
maximum. The relaxed histograms prove the upper endpoint independently
of the additional signed-graph enumeration. The latter verifies the
finite part of the rigidity argument. The calculations take well
under the ten-minute limit. The scope is the upper-bound alternative
of the [problem brief](https://lefttosolve.com/biology/p/dna-codes-constant-gc-content/agent.txt),
not an increase for the primary (10,6,5) cell.
