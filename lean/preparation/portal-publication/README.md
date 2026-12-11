# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gy’s dominance bijection conjecture for complete homogeneous symmetric polynomials

## Original statement

    Let $H_m^s$ be the set of integer partitions with exactly $m$ positive parts, each at most $s$, written in nonincreasing order. Write $|\lambda|$ for the sum of the parts of $\lambda$. For an ordered triple $t=(\lambda_1,\lambda_2,\lambda_3)$ of partitions, write $\operatorname{wt}(t)=|\lambda_1|+|\lambda_2|+|\lambda_3|$ and let $\pi(t)$ be the partition obtained by collecting their parts and sorting them in nonincreasing order.
    
    Let $n,p,j$ be arbitrary positive integers. For each integer $w$ satisfying $2(n+p)\le w\le np+(2j+1)(n+p)$, define
    
    $$
    \begin{aligned}
    H^w_{n,p,j}
      &= \bigl\{t\in H_n^{p+j}\times H_p^j\times H_{n+p}^{j+1}
          \mid \operatorname{wt}(t)=w\bigr\},\\
    \widetilde H^w_{n,p,j}
      &= \bigl\{t\in H_n^{p+j+1}\times H_p^{j+1}\times H_{n+p}^{j}
          \mid \operatorname{wt}(t)=w\bigr\}.
    \end{aligned}
    $$
    
    Show that there exists a bijection $f:H^w_{n,p,j}\to\widetilde H^w_{n,p,j}$ such that $\pi(t)$ precedes $\pi(f(t))$ in dominance order for every $t\in H^w_{n,p,j}$. That is, for every integer $k\ge 1$, the sum of the $k$ largest parts of $\pi(t)$ is at most the sum of the $k$ largest parts of $\pi(f(t))$. The sum includes all parts when $k$ is at least the length of the partition.

## Source or original work

    René Gy, On Certain Products of Three Stirling Numbers, Integers 26 (2026), Paper A108. Section 4, Conjecture 4.1, complete homogeneous clause and Remark 4.1.2 on page 14. The partition and dominance definitions are on page 13. DOI 10.5281/zenodo.22082106.

## Definitions and assumptions

    The parameters $n,p,j$ are arbitrary positive integers. The weight $w$ is an integer with $2(n+p)\le w\le np+(2j+1)(n+p)$, including both endpoints.
