# The proof formalized in Lean

This is the written form of the argument checked in Lean, with the theorem that carries each step.
Compare a fine angular fan with the optimum, move the customers by an area preserving map, and transfer
the resulting loss to the sweep heuristic at every nearby depot. The argument stays with finitely many
regions and finite `k`, and derives a contradiction from one weighted sum. Parts 1 to 7 prove the target
theorem. Parts 8 and 9 are self-contained lemmas that the target theorem does not use.

The research deposit also contains a written proof of the same theorem by another route, through Poisson
samples and limiting sector densities. That proof is not part of this package and its stochastic
steps are not formalized here. No statement of this package depends on it.

Each part names its modules in brackets. Theorems are cited by their short names; the full names are in
`AngularPartitionConjectureCounterexample/Verify.lean`.

## Notation

- `opt O k S` is the least total length of closed routes from the depot `O` that serve the customers
  `S` with at most `k` customers on each route.
- The ambient square is `[-2,2]^2`. `eOpt k A` is the expected value of `opt 0 k` for the customers in
  `A` when `16 k^2` independent uniform points are drawn in the ambient square, that is, `k^2` points
  per unit area. No Poisson process is used.
- `tri H` is the triangle `0 < x < H`, `x/4 < y <= x/2`. `wedge R u` is the wedge `0 < x < R`,
  `|y| < (u/R^2) x`, which has area `u`.
- A `Fan` is a scale `H <= 1` with finitely many slopes cutting `tri H` into cones.

## 1. Deterministic cost estimates [`Cost`, `Prob`]

- For `k >= 1`, `opt` is monotone and subadditive (`opt_mono`, `opt_add_le`). There are merged plans with
  cost arbitrarily close to `opt` (`exists_merged_plan`), and a merged plan has at most `2 card/k + 1`
  routes (`Merged.length_le`).
- `exists_growth`: for a depot of norm at most 4 and customers in a fixed disc,
  `opt <= K (sqrt(card) + card/k + 1)`.
- `Ex_near` compares samples with different numbers of points in the same region.
  `restr_concentration` gives concentration of the cost of a region at scale `k`.

## 2. Limits at the critical scale [`BHH`]

- `exists_isBeta`: the expected travelling salesman length of the points in a measurable
  `A` inside the ambient square is asymptotic to `beta k vol(A)`, with `beta >= 1/5`.
- `eOpt_upper`: for every `eps > 0` and large `k`,
  `eOpt k A <= k (integral over A of (beta + 2|z|) + eps)`.
- `eOpt_lower`: for every `eps > 0` and large `k`, `eOpt k A >= k (beta vol(A) - eps)`.

## 3. A strict saving on thin wedges [`Mix`]

`wedge_saving`: there is `delta > 0` such that for every `R` in `[1/2, 1]` there is `u0 > 0` such that
for `0 < u < u0` and large `k`, `eOpt k (wedge R u) <= k u (beta + (4/3) R - delta)`. A route that goes
to the far part of the wedge serves a small share of its customers on the way out. This saves a
fixed proportion against the upper bound of part 2.

## 4. First variation of a finite plan [`Variation`, `Deform`, `Symm`, `EdgeEst`]

- `exists_deformation_edge`: a stream function `g(x) P(y/x)` gives an area preserving bijection `T` of
  `tri H`, 2-Lipschitz, whose effect on an edge in a thin wedge around the direction of slope `m`,
  averaged with the reflected edge, is bounded above by `t` times an explicit first variation plus
  `C (t^2 + t alpha)` times the edge length. Only this upper bound is proved.
- `variation`: for a finite customer set in a thin wedge and finitely many deformations at once, the
  left side sums the mean deformed optimum minus the original optimum over the deformation pairs.
  Write `D = diag(1/(1+t), 1+t)`. The upper bound has comparison term
  `A (opt(x) - opt(Dx))` with nonnegative weight `A`, plus a route-end term and explicit errors.
  Thus the transformed optimum is subtracted on the right.
  `Core/Transport.lean` integrates this over the sample (`variation_int`).

## 5. The weights [`TestFn`]

For every `delta > 0`, `exists_testFunctions` supplies `C^4` functions `w`, `Theta`, `chi` and positive
constants `eps`, `eps'`, `delta2`, `t_1` with this property. Let `0 < t < t_1`, let `M` be a positive integer
that is large enough for this `t`, and let `R_j = (sqrt(5)/2) (1+t)^(-j/M)` be the descending geometric
grid. Let `J` be so large that `R_J <= eps/2`, let `beta` be real, and suppose that for all `j < J + M`
`beta - eps' <= a_j <= beta + (4/3) R_j + eps'`, and also `a_j <= beta + (4/3) R_j - delta` if
`11/20 <= R_j <= 19/20`. Then
`sum over j < J of [w(R_j) (a_j - a_{j+M}) + 2 t Bp(R_j)] <= -delta2 M`.
In part 4 the number of routes of a merged plan enters for each deformation with the coefficient `2 t`
times the constant part `cG` of its displacement profile. For fixed `t`, `M`, `J` and all small `u > 0`,
`u` times the sum of these constants over the cells with radius index `j < J` in part 6 differs from
`(X/2) Bc(R_j)` by at most a constant times `t`, with the number `X` of part 6 (`small_sums`).
The number of routes of a merged plan for `n >= 0` customers lies between `n/k` and `2 n/k + 1`. These bounds turn `Bc` into
`Bp = max(Bc, 2 Bc)` in the main term.

## 6. A fan that loses a constant factor [`Core`]

`core`: there are a finite list of fans and `eta > 0` such that for every large `k` some fan `F` in the
list satisfies

`eta k <= (sum over the cones C of F of eOpt k (C ∩ tri H)) - eOpt k (tri H)`.

Suppose that for some large `k` every fan of a sufficiently fine list loses less than `eta k`.

1. The fan with index `h` has scale `H_h = lambda^(-h)` with `lambda = (1+t)^(1/M)`, and its cones are
   narrow cells of equal slope width. Each cell contains a rotated copy of some `wedge R_{j+2} u`. The
   part of `tri H_h` outside these copies has small area.
2. Map the sample in `tri H_h` by the deformation of part 4. The map preserves area, so the expected
   optimum of the image is `eOpt k (tri H_h)`. Subadditivity over the cells and the assumption give a
   lower bound for the total change of the cell costs over all scales (`sum_lower`).
3. For a fixed radius index `j`, part 4 applied to all cells with that index bounds the total change
   from above (`index_raw`, `index_bound`). With `a_j = eOpt k (wedge R_{j+2} u)/(k u)`, `sum_upper`
   bounds the total change over all `j` from above by `k X/2` times the sum in part 5 plus an error
   term. In `core`, `X > 0` is the integral of `chi(m) m/(1+m^2)` over `1/4 <= m <= 1/2`. The bounds
   needed for `a_j` are those of parts 2 and 3.
4. The two bounds contradict each other once the constants are chosen in the order
   smallest scale, cut-off, `t`, `M`, `u`, `eta`, `k` (`final_num`).

## 7. From the fan to the sweep heuristic [`Sweep`, `Main`]

- `sweep_lower`: for finitely many pairwise disjoint angular sets `K_i`, each a cone of directions
  with finitely many angular cuts (`IsAngular`), integers `k, M >= 1`, and depot and
  customers of norm at most 2, `sweepCost` is at least the sum of the
  optima of the customers `z` with `z - O` in `K_i`, minus an error `B (sqrt(M k) + M + 1)` that comes from the blocks crossing a boundary. `B` depends on
  the `K_i` only, so the error is `o(k)` when `M_k/k -> 0`.
- `exists_room`: for every point `p` of the unit square there are signs for the two coordinates and a
  height `1/2 <= h <= 1` with two properties. In the coordinates relative to `p`, reflected by these
  signs, every point of the square has abscissa at most `h`, and every cone with slopes between `0` and
  `1/2`, cut at the abscissa `h`, lies in the square. In particular, the reflected copy of `tri h` with
  apex `p` lies in the square. `piece_transfer` assumes only that the one cut cone it treats lies in the
  square. `mean_gain` and `local_bound` assume both properties. With the sample size
  `floor(L^2 k^2)`, `L = H/h`, the expected optima of the triangle
  and of its cones are `h/H` times the corresponding `eOpt` values of part 6, with error at most `C sqrt(k)`. Moving the depot by
  a small distance changes the costs by a small multiple of `k`. The loss therefore holds with
  probability tending to one on a ball about `p`.
- `sweep_loses_strong`: finitely many balls cover the unit square, hence also a closed neighbourhood of
  it. The scales come from a finite set and depend on the depot and `k` only.
- `sweepCost_le_of_blockwise`: every feasible blockwise output costs at least `sweepCost`.

These give the compared theorems in `Results.lean`.

## 8. The transfer lemma for finite partitions of the circle [`TransferLemma`]

**Transfer lemma.**

Let \(Q=[0,1]^2\), \(p\in Q\), \(n=\lfloor L^2k^2\rfloor\), and let \((L,P)\) range over a **finite** list of pairs, where \(L>0\) is a scale and \(P\) is a **finite** partition of the **whole circle** into half-open angular intervals of positive length (an interval may wrap past angle zero). Write \(C_q\) for the minimum total length of Euclidean closed routes from depot \(q\), with at most \(k\) customers per route. Let \(A_q\) be the sum of these minima over the sectors of \(P\) based at \(q\) (unchanged directions), and \(S_M\) the corresponding sum over consecutive blocks of \(Mk\) customers in polar order, including the final remainder. Ties use labels and the depot itself has angle zero. Suppose for each large \(k\) one list entry satisfies
\[
 \Pr[A_p(V)-C_p(V)\ge dk]\to1
\]
along the selected entries, for fixed \(d>0\) and \(n\) independent uniform customers in \(Q\). Then a fixed open ball about \(p\) works with that same selection for every depot in it, with loss at least \(dk/2\) with probability tending to one, for every sequence of integers \(M=M_k\ge1\) with \(M_k=o(k)\).

Lean: `transfer_lemma`. The sector sum is compared with the sweep cost by the block argument of part 7
(`sectorCost_le_sweep`), the loss is moved from `p` to a nearby depot by the growth bound of part 1, and the
finite list makes all constants uniform. The compared theorems use the more special `local_bound`.

## 9. Signed radial kernels [`RadialKernel`]

The two lemmas below concern an arbitrary signed radial kernel. They use no fact about vehicle routing.
The display numbers are those used in the Lean documentation.

**Kernel lemma.**

Let \(P_R\) and \(N_R\) be s-finite kernels from the real line to itself such that for almost every \(R>0\) both measures are supported on \([0,R]\), and such that for every \(A\) the masses of \(P_R\) and \(N_R\) have a common bound for almost every \(0<R\le A\). Put \(H_R=P_R-N_R\). Suppose that \(H_R(\{0\})=0\) for almost every \(R>0\), and that every point of \((0,\infty)\) lies in an open interval \(I=(a,b)\), \(a>0\), such that
\[
 \int_I\int_{[0,R]}\phi_{Rr}(R,r)\,H_R(dr)\,dR=0                    \tag{8}
\]
for every smooth \(\phi(R,r)\) with compact support in \(R\in I\) that vanishes for \(r\) below some positive number and satisfies \(\phi(R,R)=0\). Then there is one measurable function \(B\), essentially bounded on every interval \((\varepsilon,A]\) with \(\varepsilon>0\), such that
\[
 \int_0^\infty\int \partial_R h(R,r)\,H_R(dr)\,dR
 =\int_0^\infty B(R)\frac d{dR}\int_0^R h(R,r)\,dr\,dR               \tag{9}
\]
for every smooth \(h\) with compact support in \((0,\infty)^2\), and such that for almost every \(R>0\) the function \(B\) is integrable on \((0,R]\) and
\[
 H_R(dr)={\bf1}_{0<r<R}(B(R)-B(r))\,dr.                              \tag{10}
\]

Lean: `exists_radial_density`; the conditions on `P` and `N` are `IsRadialPair`, and (8) is
`VariationIdentity`. For a product `h(R, r) = g(R) q(r)`, a function `phi` whose `r`-derivative is `h`
minus a fixed bump times the integral of `h` is admissible in (8). This gives (9) for products on one
interval (`product_identity`). The local primitives are glued to one `B`. For every smooth `q` with compact
support in `(0, infinity)` and almost every `R > 0`, the kernel pairs with `q` like the density in (10)
(`exists_primitive`). The density is identified first on
intervals with rational ends and then on all Borel sets (`hasRadialDensity`). This includes the outer
endpoint `r = R`, which carries no signed atom for almost every `R`. Then (9) for general `h` follows from
(10) (`testIdentity_of_density`).
For a locally integrable `B`, (9) and (10) are equivalent (`testIdentity_iff_density`).

**Profile lemma.**

Let \(P_R\), \(N_R\) and \(H_R\) be as in the first two sentences of the kernel lemma, and suppose that (8) holds near every point of \((0,\infty)\) as there. Let \(\beta\) be a real number and let \(F\) be a function that is Lipschitz on every compact subinterval of \((0,\infty)\) and satisfies
\[
 \beta R^2/2\le F(R)\le\beta R^2/2+2R^3/3\qquad(R>0).                \tag{4}
\]
Suppose that for almost every \(R>0\)
\[
 H_R([0,R])=RF'(R)-2F(R),                                           \tag{6}
\]
and that there are a constant \(K\) and positive numbers \(s_j\to0\) such that for almost every \(R>0\) and every \(j\) with \(2s_j<R\)
\[
 R^2-4s_j^2-K(s_j+s_j^2)\le H_R([0,s_j])/s_j\le 2R^2+K(s_j+s_j^2).   \tag{7}
\]
Then \(F(R)=\beta R^2/2+2R^3/3\) for every \(R>0\).

Lean: `radial_profile_eq`; (6) is `DilationIdentity` and (7) is `NearOriginBounds`. By (7) there is no
mass at zero (`real_singleton_zero`), so the kernel lemma applies. The averages of `B` over `(0, s]`
converge as `s` decreases to zero, and after subtraction of their limit `R^2 <= B(R) <= 2R^2` for almost
every `R` (`exists_tendsto_average`). Then (6) and (10) are a differential equation for `F`, which is
integrated through absolutely continuous functions from positive lower end points that tend to zero, where
the lower bound in (4) is used (`profile_ge_of_density`). This
gives the lower bound for `F`. The upper bound is part of (4).
