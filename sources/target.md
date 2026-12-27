# A uniform loss for angular partitioning near the unit square

## Source

Zipei Nie and Hang Zhou, [arXiv:2304.11281v1, p. 3, Conjecture 2](https://arxiv.org/pdf/2304.11281v1#page=3). The conjecture uses the unit-demand model of Theorem 1 and quantifies over every \(\varepsilon>0\). Its operative assertion reads

> there exists a positive constant integer \(M\) depending on \(\varepsilon\), such that Algorithm 1 with parameter \(M\) is a polynomial-time \((1 + \varepsilon)\)-approximation asymptotically almost surely.

## Model

Put \(Q=[0,1]^2\) in the Euclidean plane. The depot \(O\) is fixed. For a finite labelled sample \(V\) of \(n\) unit-demand customers and integer capacity \(1\le k\le n\), a solution partitions the sample into lists of at most \(k\) customers each. Each list is traversed in order, starting and ending at \(O\), using straight edges. The cost is total length and \(\mathrm{OPT}(V,k)\) is its minimum, zero for the empty set.

Sort by polar angle around \(O\) in \([0,2\pi)\), taking angle zero at the depot and breaking ties by label. For integer \(M\ge1\) take blocks \(V_i\) of ranks \((i-1)Mk<j\le\min(iMk,n)\), for \(1\le i\le\lceil n/(Mk)\rceil\). Define
\[
 S_M(V,k)=\sum_i\mathrm{OPT}(V_i,k).
\]
This is the exact block optimum. The assertion below also applies with the length of any feasible blockwise output of Algorithm 1 in its place. Asymptotically almost surely means with probability tending to one. In the conjecture \(n\to\infty\), with arbitrary admissible capacity \(k=k(n)\).

## Theorem

There are absolute constants gamma>0 and rho>0 and a finite set Lambda of positive numbers with the following property. For every depot O in R^2 with dist(O,[0,1]^2)<=rho there are numbers L_k in Lambda, for all k>=k_0 with k_0 absolute, such that with n_k=floor(L_k^2 k^2) and V consisting of n_k independent uniform points of [0,1]^2, every sequence of integers M_k>=1 with M_k/k -> 0 satisfies Pr[S_{M_k}(V,k)>=(1+gamma)OPT(V,k)] -> 1. In particular Conjecture 2 is false for every depot in the closed rho-neighbourhood of the square, including depots at positive distance outside it, with one loss gamma that does not depend on the depot.

Distance to \(Q\) is the infimum of Euclidean distances to its points. The choices of scales are deterministic and precede both the sample and the choice of block parameters.
