# Computational verification in SageMath

This guide expands Appendix A of _Exchange polytopes of rank three Laurent phenomenon algebras_. Section and proposition numbers refer to the paper.

The proof uses two calculations with different inputs. The first lists the possible components of finite all-strong patterns. The second starts from explicit exchange polynomials and determines the resulting polytopes. We then [match the decorated states](#matching-the-two-calculations) obtained from the seeds with those in the enumeration.

| Result                                                 | Check                                                                                                                                     | Implementation                                                                                |
| ------------------------------------------------------ | ----------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------- |
| [Proposition 6.3](#rank-two-cycles-and-components)     | Each of the 68,332 surviving decorated states has one successor in each mutation direction.                                               | [Newton polygons](sage-check/polygons.py) and [rank two cycles](sage-check/cycles.py)         |
| [Proposition 7.3](#counting-clusters)                  | Of the 567 components, 559 are positive. The largest possible number of clusters is 90.                                                   | [Components and cluster counts](sage-check/upper.py)                                          |
| [Proposition 8.4](#verifying-the-explicit-seeds)       | Explicit seeds realise every positive component. These give 245 types, and the examples containing a weak seed give six further types.    | [Seed verification](sage-check/replay.py) and [comparison](sage-check/verify.py)              |
| [Section 9 and Appendix B](#identifying-the-polytopes) | Including the three additional types with constant exchange polynomials gives 254 types. Each has the prescribed vertex–facet incidences. | [Catalogue](proof/catalogue.json) and [rational coordinates](proof/rational-coordinates.json) |

## Running the verification

From the repository root, with Python assertions enabled, run

```sh
sage -python sage-check/verify.py --save
```

A successful run exits with status zero and ends with `Sage verification passed.` The programs use SageMath's Python interpreter without the Sage preparser. The repository supplies [LPASeed](sage-check/vendor/lp_algebra_seed.py) and all input data. A reference run with SageMath 10.1.beta1 and Python 3.10 on Linux took about 79 seconds and used less than 1 GiB of resident memory.

[`verify.py`](sage-check/verify.py) generates the enumeration tables in a fresh temporary directory. It runs the seed calculation without passing it either table, then compares the results. The option `--save` copies [the two tables](#reading-the-generated-tables) to `sage-check/output/` after all checks pass. Omitting it leaves the checks unchanged.

To run just the enumeration or just the seed calculation, use the corresponding command.

```sh
sage -python sage-check/upper.py
sage -python sage-check/replay.py
```

The first command accepts an optional output directory. Run `verify.py` for the final comparison. The reported stage counts are assertions on completed calculations. They do not determine which states survive.

## Enumerating states and mutations

[`polygons.py`](sage-check/polygons.py) implements Section 5. Code labels $0,1,2$ correspond to labels $1,2,3$ in the paper. Indices in a row are cyclic. Row $i$ records the Newton polygon $P^i$ in coordinates $(x_{i+1},x_{i+2})$ and the two Laurent normalisation exponents in that order.

### Encoding and enumerating the polygons

The function `mask` represents a polygon $P$ by the integer

$$
\sum_{(a,b)\in P\cap\mathbb{Z}^2} 2^{a+7b}.
$$

Bit $a+7b$ records whether $(a,b)$ belongs to the convex hull, even when the coefficient of that monomial vanishes. The coordinates are between zero and six, so different lattice points have different bit positions. The lattice points determine the polygon because its vertices are integral. Reversing the coordinate order transposes the polygon and interchanges the two exponents.

By Lemma 5.1 it suffices to consider the rectangle $[0,6]\times[0,3]$ and its transpose. The function `polygons` starts with all lattice points in the rectangle. At each step it computes their convex hull using `Polyhedron` over $\mathbb{Q}$. For each vertex in turn, it deletes that vertex alone. It keeps the remaining set if it meets both axes and contains at least two points. It visits each set once and finally adds all transposes.

Deleting an extreme point leaves all the lattice points of the smaller hull, since the deleted point lies outside it. Conversely, suppose the current hull strictly contains a desired polygon $P$. Some vertex lies outside $P$, and deleting it preserves every lattice point of $P$. Both axis conditions and the minimum size therefore persist. Repeating this step reaches $P$. The argument includes line segments.

### Degrees and normalisation exponents

The function `degree_matrices` tries the $7^6$ choices for the off-diagonal degrees $d_{ij}$. It rejects matrices with a zero row, a zero column, or a pair with $d_{ij}d_{ji}\geq 4$. For each surviving matrix, `enumerate_states` lists the polygons of the required width and height for each row.

The function `orders` implements Lemma 5.2. If $d_{ji}>0$, then $e_{ij}=0$. If both degrees vanish, the two orders may both be one only when the two univariate degrees agree. In the one-way case, write $b=d_{jk}$, $c=d_{ki}$, and $e=d_{ik}$, where $d_{ij}>0$ and $d_{ji}=0$. It tries every integer $m=e_{ij}$ from zero to $\lfloor e/b\rfloor$ for which the second inequality of (5.2) holds.

$$
c\left(\max_{(p,q)\in P^i}(bp+q)-bm\right)\leq 3.
$$

The program takes the Cartesian product of the three row lists. When both degrees of a pair vanish, the two corresponding orders must agree.

### Vertical sections and cancellation

Suppose $f^j$ involves $x_i$. To update $P^j$ at $i$, put $x_i$ first and write $D=d_{ji}$. At an integer abscissa $p$, the function `sections` considers both the lattice points with first coordinate $p$ and the chords joining lattice points on opposite sides of $p$. The chord from $(r,y)$ to $(s,z)$ with $r<p<s$ has height

$$
\frac{(s-p)y+(p-r)z}{s-r}.
$$

The extreme heights give the endpoints $a(p),b(p)$ of the real section, since each endpoint lies at a vertex or on an edge. Integer division gives $\lceil a(p)\rceil$ and $\lfloor b(p)\rfloor$ exactly. These rounded endpoints suffice because the shifts in (5.3) at integer $p$ are integral and the extrema $L,U$ occur at integral vertices.

We keep both rounded endpoints even if the lower one exceeds the upper one. For example, the segment from $(0,1)$ to $(2,0)$ has height $1/2$ at $p=1$. Its rounded endpoints there are $1$ and $0$. If the upper endpoint moves up by one relative to the lower endpoint, the new column contains a lattice point. Discarding the column would lose this possibility.

Let $l,u$ be the least and greatest powers of the remaining variable in the substitution $Z$ of (2.3). For each proposed height $H$ from zero to six, `shifted` uses the interval

$$
[\,a(p)+pl-L,\ b(p)+pu-U+H\,]
$$

at the new abscissa $D-p$, where $L=\min_p(a(p)+pl)$ and $U=\max_p(b(p)+pu)$. Proposition 5.3 requires $C=U-L-H\geq 0$. If $l=u$, then $C=0$. If $d_{ij}=0$, then $C=e_{ji}(u-l)$. Both extreme columns must be nonempty, and the minimum and maximum heights must be zero and $H$. If $d_{ji}=0$, mutation at $i$ leaves the polygon $P^j$ unchanged.

### Forming the initial relation

For each direction, the two other rows must admit a pair of new heights with product less than four. Testing the least available height in each row suffices for this preliminary test. An empty list fails the test.

The function `initial` indexes the surviving states by ordered triples of polygons. For each direction it now tries **every** pair of heights with product less than four. It looks up the new polygon triple and retains every target whose entire row at the mutated label agrees with the original row. A set of points that is not the set of lattice points of an allowed polygon cannot match the index. Finally, the reverse transition must be present with the same label.

| Stage                                                   |     Count |
| ------------------------------------------------------- | --------: |
| Polygons including transposes                           |    58,301 |
| Degree matrices passing the degree tests                |     2,612 |
| Degree matrices with three nonempty row lists           |       712 |
| Ordered row combinations before compatibility tests     | 8,314,747 |
| States passing the local tests                          |   229,221 |
| Distinct ordered triples of polygons among these states |   180,009 |
| States entering the first cycle test after trimming     |    50,638 |

## Rank two cycles and components

In [`cycles.py`](sage-check/cycles.py), `words` holds label $k$ fixed. At each step it mutates at $k+1$ and applies the transposition $\tau_k$ of the two moving labels. It permits repeated states and checks the closing edge at the prescribed length $\ell_k$. This accounts for the interchange of labels on an odd cycle.

The function `stabilise` repeatedly removes states missing a neighbour in some direction. It then tests all edges simultaneously. A neighbour must occur in the correct orientation on both incident rank two cycles. The test repeats until the relation stops changing.

The function `decorate` takes one word at each label and requires the three words to agree at the immediate neighbours, as in (6.2). Across a mutation the two shared words change their starting point and reverse direction as in (6.3). Indexing the triples by those two words gives every possible neighbour. The program applies `stabilise` once more, now to decorated states.

| Relation                                   | States | Directed edges |
| ------------------------------------------ | -----: | -------------: |
| Ordinary states after the first cycle test | 50,638 |        175,599 |
| Ordinary states at stability               | 48,382 |        172,158 |
| Decorated states before the second call    | 71,332 |        218,637 |
| Decorated states at stability              | 68,332 |        204,996 |

Every final state has a neighbour in each direction, and $204\,996=3\cdot68\,332$. The program also checks uniqueness separately at every state and label. Following the unique successors must reproduce the three words recorded in each decoration.

### Counting clusters

In [`upper.py`](sage-check/upper.py), `orbits` computes the connected components under mutations and transpositions using SageMath's `Graph`. For each pair at every state it verifies that alternating mutations return with the prescribed permutation.

For a component $\Omega$ of size $s$, the program counts the states of each cycle length at label two. This is label three in the paper. Equation (7.1) gives

$$
D(\Omega)=\sum_{\sigma\in\Omega}\left(\frac{120}{\ell_3(\sigma)}-20\right).
$$

Of the 567 components, eight have $D=0$ and 559 have $D>0$. For each positive component, Proposition 7.1 gives the number $m$ of labelled clusters above each state and the number $N$ of clusters.

$$
m=\frac{480}{D},\qquad N=\frac{80s}{D}.
$$

The program verifies both divisibilities and the identity $ms=6N$. Only three components give more than 72 clusters. The [worked example](#from-component-545-to-s245) follows the last row through to the catalogue.

| Component | States $s$ | $D$ | Fibre size $m$ | Clusters $N$ |
| --------: | ---------: | --: | -------------: | -----------: |
|       171 |        258 | 240 |              2 |           86 |
|       439 |        270 | 240 |              2 |           90 |
|       545 |        270 | 240 |              2 |           90 |

### Reading the generated tables

The program orders initial states lexicographically by their three rows, each written as a polygon code followed by the two exponents. Deletions preserve the relative order. At each state it extends words depth first in increasing order of the neighbour **before** applying $\tau_k$. It takes the Cartesian product of the three word lists in label order. Surviving decorated states are numbered from zero in that order. Components are numbered from one in increasing order of their least state number.

| File         | One record per  | Fields                                                                                                                                    |
| ------------ | --------------- | ----------------------------------------------------------------------------------------------------------------------------------------- |
| `flags.csv`  | Decorated state | Component number `orbit`, state number `id`, the three rows, three mutation targets, three transposition targets, and three cycle lengths |
| `orbits.csv` | Component       | Component number, size `flags`, counts `f3`, `f4`, `f5`, `f6`, and `f8`, then `defect`, `fibre`, and `clusters`                           |

In `flags.csv`, `m01` denotes $e_{01}$ in the code's indexing, and `swap12` fixes label zero. Use `id` to look up a state, since rows are grouped by component. In `orbits.csv`, the five counts refer to cycle lengths at label two. The last three fields are $D,m,N$. For $D=0$, the two zeros in the last fields mark exclusion.

## Verifying the explicit seeds

[`replay.py`](sage-check/replay.py) starts from 567 seeds with nonconstant exchange polynomials. It determines the mutation class of each seed before comparing the result with the catalogue.

### Input data and irreducibility

Each line of [`seeds.jsonl`](proof/seeds.jsonl) is a JSON array `[case, start, rows]`.

- For an all-strong example, `case` is the proposed component number and `start` is the proposed decorated state of the initial labelled cluster.
- For an example containing a weak seed, `case` is a string and `start` is `null`.
- The three entries of `rows` give the exchange polynomials. A term `[a,b,c]` in row $i$ represents $c x_{i+1}^a x_{i+2}^b$.

The corresponding line of [`lines.jsonl`](proof/lines.jsonl) contains the same case identifier and three certificates $[p,a,b]$, one for each exchange polynomial. For $h(X,Y)$, the function `check_lines` verifies that $h(t,at+b)$ modulo $p$ has degree $\deg h$ and is irreducible over $\mathbb{F}_p$. Lemma 8.3 then gives irreducibility over $\mathbb{Q}$. The calculation uses 1,701 certificates in total.

The function `initial` divides each exchange polynomial by its integer content. This changes the polynomial by a coefficient unit over $\mathbb{Q}$. Gauss's lemma and Proposition 4.1 allow us to mutate the resulting primitive polynomials over $\mathbb{Z}$. The program declares an unused coefficient parameter to disable automatic detection of symbolic coefficients and checks that its exponent remains zero.

### Proving closure under mutation

The function `triangles` starts with the standard basis as the three leading vectors of the initial cluster. It visits triangles in breadth-first order. Equation (3.1) gives a proposed neighbouring triple for each mutation.

1. If the unordered triple is new, perform the mutation with `LPASeed.mutate`, add the triangle to the queue, and mark the edge by which it was reached. These edges form a spanning tree.
2. If the triple has already appeared, record the proposed adjacency. Coincidence of leading vectors alone does not prove that two cluster variables agree.
3. Check that each side belongs to exactly two triangles, that the adjacencies are reciprocal, and that the Euler characteristic is two. Each vertex link must be a single cycle of the length prescribed by Lemma 2.3 at every incident triangle.
4. When all but one edge of a rank two cycle have been marked, mark the remaining edge. Lemma 8.1 proves closure if this procedure marks every edge.

The calculation fails if it would need a 91st triangle, if a geometric condition fails, or if the marking procedure stops with an unmarked edge. Across the 567 seeds there are 17,198 triangles and 25,797 edges. The trees account for 16,631 edges, and the rank two periods force the remaining 9,166.

On each tree edge the program expresses the new exchange polynomials in three fresh coordinates. It verifies that the exchange Laurent polynomials agree under this identification. Both kinds of polynomial are expressed in the current cluster, and the leading vectors carry the information needed from the initial cluster for (3.1). This lets the program carry out the next mutation without expanding the cluster variables as rational functions of the initial variables.

For the three additional examples of Section 4, the exchange polynomials are the constant triples $(2,2,2)$, $(2,2,3)$, and $(2,3,5)$. The program keeps the original primes over $\mathbb{Z}$, lists the seed classes, and verifies closure under each of the three mutations at every seed.

## Matching the two calculations

The function `decorations` visits all six labellings of each triangle in an all-strong example. It walks around each of the three vertices to recover the cycle words and counts how often each triple of words occurs. At this stage a polygon is stored as a list of vertices.

The 559 all-strong examples give pairwise disjoint nonempty sets of decorated states. Each set is a whole positive component by Lemma 6.2 and Proposition 7.1. Since Proposition 7.3 gives exactly 559 positive components, every one occurs. This argument does not depend on any numbering of states.

To compare the results state by state, `match` in [`verify.py`](sage-check/verify.py) reconstructs the three cycle words from the mutation and transposition targets in `flags.csv`. It uses SageMath's `integral_points` to convert the polygons obtained from the seeds into the [integer encoding](#encoding-and-enumerating-the-polygons) used by the enumeration.

For each positive component, the initial triple of words must give the proposed starting state. The full set of triples must agree with the enumeration, and each triple must occur exactly $m$ times among the labelled clusters. The comparison accounts for all 67,708 decorated states in positive components.

## Identifying the polytopes

Two distinct components can give isomorphic cluster complexes. The function `code` constructs the bipartite incidence graph with one part for clusters and one for cluster variables. Each cluster is joined to its three members. A part-preserving isomorphism recovers the cluster complex because its simplices are exactly the subsets of clusters.

SageMath canonically labels this graph with the two parts distinguished. The code consists of both part sizes and the full graph6 string of the canonically labelled incidence graph. Comparing these codes for the 570 examples gives the catalogue of Appendix B.

| Catalogue identifiers | Examples |   Types | Source                                                             |
| --------------------- | -------: | ------: | ------------------------------------------------------------------ |
| `S001`–`S245`         |      559 |     245 | All-strong patterns                                                |
| `B001`–`B006`         |        8 |       6 | Patterns with a weak seed and all exchange polynomials nonconstant |
| `U001`–`U003`         |        3 |       3 | The additional types requiring constant exchange polynomials       |
| **Total**             |  **570** | **254** |                                                                    |

In [`catalogue.json`](proof/catalogue.json), `clusters` lists the three facets incident with each vertex, and `faces` gives the cyclic list of vertices on each facet. The field `witnesses` records the cases and seeds giving that type. The program compares the incidence codes, verifies the facet boundaries, and checks that each case occurs exactly once.

For each catalogue identifier, [`rational-coordinates.json`](proof/rational-coordinates.json) gives the coordinates of the vertices. An entry `[p,q,r,d]` represents the point $(p,q,r)/d$. The function `convex_code` takes their convex hull over $\mathbb{Q}$ and checks its dimension, vertex count, and full vertex–facet incidence graph. All convex hull computations here use exact rational arithmetic.

### From component 545 to S245

The row for component 545 in `orbits.csv` is

```csv
orbit,flags,f3,f4,f5,f6,f8,defect,fibre,clusters
545,270,0,80,10,60,120,240,2,90
```

The cycle counts give $D=10\cdot80+4\cdot10-5\cdot120=240$. Hence $m=480/240=2$ and $N=80\cdot270/240=90$.

Case 545 in `seeds.jsonl` specifies starting state 5334. With $x_0=x$, $x_1=y$, and $x_2=z$, its first row `[[0,0,1],[1,0,2]]` represents $1+2y$. The lattice points $(0,0)$ and $(1,0)$ give the polygon code $2^0+2^1=3$, which appears in column `P0` of state 5334 in `flags.csv`.

The 90 clusters give $6\cdot90=540$ labellings, accounting for the 270 decorated states with multiplicity two. Looking up case 545 in the catalogue gives `S245`. Case 439 appears under the same identifier. Thus the two components attaining the bound give a single combinatorial type.
