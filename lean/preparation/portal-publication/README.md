# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Song’s Question 4 on normalized transfer times of connected oriented Cayley graphs

## Original statement

    Classify the finite sets $\Lambda\subset\mathbb R/\mathbb Z$ containing $0$ and satisfying Theorem 1.1(iv) that are realized as the entire normalized perfect state transfer time set of a nonstationary periodic vertex in a connected oriented Cayley graph. Prove that for every $\Lambda\subseteq\mathbb R/\mathbb Z$, the conjunction of these input conditions and realizability is equivalent to
    $$
    \Lambda=\bigl\{\,j/h+\mathbb Z\mid j=0,1,\ldots,h-1\,\bigr\}
    \quad\text{for some }h\in\{1,2,3,4,6\}.
    $$
    Each of the five grids must occur with exactly the prescribed residues.

## Source or original work

    Xingkun Song, Perfect state transfer on mixed graphs: complete classes and transfer times, arXiv:2610.08333v1 (6 October 2026), DOI 10.48550/arXiv.2610.08333. Section 8, Question 4, second sentence, and the necessary condition immediately following it. Theorem 1.1(iv) and §2 give admissibility and the normalization conventions.

## Definitions and assumptions

    Let $\Lambda\subset\mathbb R/\mathbb Z$ be finite and contain $0$. Theorem 1.1(iv) requires $\cos(2\pi(x-y))\in\mathbb Q$ for every $x,y\in\Lambda$, evaluated on any real representatives.
    
    Take a finite group $G$ and a connection set $S\subseteq G$ with $S\cap S^{-1}=\varnothing$. There is an arc $x\to xs$ for each $s\in S$, and the underlying undirected graph must be connected. The group may be nonabelian and $S$ may fail to be invariant under conjugation. Use the actual unweighted signed adjacency and its Hermitian walk
    $$
    A_{xy}=\mathbf{1}_S(x^{-1}y)-\mathbf{1}_S(y^{-1}x),\qquad H=\mathrm i A,\qquad U(t)=\exp(-\mathrm i tH).
    $$
    
    The source $a\in G$ is nonstationary, meaning that its eigenvalue support $\{\theta:E_\theta e_a\ne 0\}$ for $H$ has at least two elements. Here $E_\theta$ is the orthogonal projection onto the $\theta$-eigenspace. The minimum vertex period $T$ is the least $t>0$ such that $U(t)e_a=\gamma e_a$ for some $\gamma\in\mathbb C$ with $|\gamma|=1$. The normalized transfer-time set includes every residue obtained from a transfer at a real time,
    $$
    \bigl\{\, t/T+\mathbb Z \ \bigm|\ t\in\mathbb R,\ \exists b\in G,\ \exists\gamma\in\mathbb C,\ |\gamma|=1,\ U(t)e_a=\gamma e_b\,\bigr\}.
    $$
    The target $b$ may equal the source.
