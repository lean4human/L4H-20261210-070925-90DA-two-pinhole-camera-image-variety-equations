# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Set-theoretic equations for the two pinhole camera image variety

## Original statement

    For two variable pinhole cameras, let $X_n$ be the Zariski closure of the image of the rational map
    $$
    \Theta_{3,(2,2),n}\colon (\mathbb P^3)^n\times(\mathbb P^{11})^2
    \dashrightarrow (\mathbb P^2\times\mathbb P^2)^n,\qquad
    (q_\bullet,A_1,A_2)\longmapsto ([A_1q_j],[A_2q_j])_{j=1}^n .
    $$
    For $p=([x_j],[y_j])_{j=1}^n$, let $M(p)$ be the $n\times9$ matrix with row $j$ equal to $(x_j\otimes y_j)^{\mathsf T}$. Index its columns by the coordinate pairs $(a,b)$ of $x_j$ and $y_j$ in lexicographic order. For each choice $I$ of eight distinct rows, let $c_I$ have entry $(-1)^k\det M_{I,\widehat{k}}$ in column $k$ (numbered from $0$), where $M_{I,\widehat{k}}$ is formed by retaining the rows in $I$ and deleting column $k$. Form the $3\times3$ matrix $F_I$ with $(F_I)_{ba}=(c_I)_{(a,b)}$.
    
    For every integer $n>8$ and every such $p$, is $p\in X_n$ equivalent to the vanishing of all $9\times9$ minors of $M(p)$ and all the eight-point determinants $\det F_I$?

## Source or original work

    Colin Alstad, Timothy Duff, and Mordechai Katzman, Segre-Determinantal Loci and the Image Variety for Three Flatland Cameras, arXiv:2606.31965v1 (30 June 2026). Example 4.6, PDF pp. 14–15, especially the question after Eq. (38) on p. 15. Definition 4.1 and Eq. (27) on p. 12 define the imaging map.

## Definitions and assumptions

    Work over $\mathbb C$. Each $A_i$ is a nonzero $3\times4$ matrix considered up to scale. The same pair of cameras is used for all $n$ world points, and the rational map is evaluated where $A_iq_j\ne0$ for every $i,j$. The vectors $x_j$ and $y_j$ are any nonzero homogeneous representatives.
