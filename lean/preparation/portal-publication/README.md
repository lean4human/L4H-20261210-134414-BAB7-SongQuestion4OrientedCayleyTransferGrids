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

## Source attribution

Authors: Xingkun Song

Location: arXiv:2610.08333v1, §8, Question 4, second sentence. Theorem 1.1(iv), §2 and S8.p4 fix the input, transfer convention and Cayley restriction.

Xingkun Song posed the question and proved in §8 that only cyclic grids of orders 1, 2, 3, 4 and 6 are possible, with return phase +1. The TrureTuring contributors give a complete classification in SongQuestion4.question4_cayley_classification at the cited revision, including exact connected oriented realizations of all five grids.

Previous manuscript commit: `91f0aa4d137caa4933e4a31421b061f6c6993008`

## 中文题面

分类含 $0$ 且满足定理 1.1(iv) 的有限集 $\Lambda\subset\mathbb R/\mathbb Z$ 中，哪些恰为某个连通有向 Cayley 图中非平稳周期顶点的完美态转移归一化时刻全集。证明对任意 $\Lambda\subseteq\mathbb R/\mathbb Z$，这些输入条件与可实现性同时成立，当且仅当存在 $h\in\{1,2,3,4,6\}$ 使
$$
\Lambda=\bigl\{\,j/h+\mathbb Z\mid j=0,1,\ldots,h-1\,\bigr\}
$$
五个网格都须实现，且每次实现的剩余类恰是所指定的集合。
