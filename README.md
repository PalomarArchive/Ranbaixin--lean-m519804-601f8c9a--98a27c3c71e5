# Domination, matching and minimum degree in triangle-free graphs

## Theorem

Let $G$ be a finite connected triangle-free simple graph on $n\ge3$ vertices. Write $\gamma$ for its domination number, $\nu$ for the maximum number of edges in a matching and $d$ for its minimum degree. A set dominates a vertex if it contains the vertex or one of its neighbors.

**The main inequality** is

$$
\gamma+d\le \nu+2.
$$

**Prescribing a vertex.** For every vertex $u$ there is a set $A\subseteq V(G)\setminus\{u\}$ that dominates $V(G)\setminus N[u]$ and satisfies

$$
|A|+d\le\nu+1.
$$

Here $N[u]=\{u\}\cup N(u)$ is the closed neighborhood. A point of $A$ may be a neighbor of $u$. Equivalently, $u$ belongs to some dominating set $D$ of size at most $\nu-d+2$. Indeed one can add $u$ to $A$ or remove it from $D$.

These are the main inequality and the proposed stronger reduction in [Sylvain Le Coassin's question on MathOverflow](https://mathoverflow.net/questions/519804). The formal targets are [MO519804.domination_matching](Solution.lean#L1865) and [MO519804.prescribed_vertex](Solution.lean#L1844). The first also supplies a minimum dominating set. The set containing a prescribed vertex need only satisfy the stated size bound.

Both constants are sharp. For $K_{d,d}$ with $d\ge2$, a perfect matching has $d$ edges and a pair consisting of one vertex from each side dominates. A single vertex misses the rest of its own side, so $\gamma=2$ and one additional vertex is necessary after prescribing $u$. The sharpness example is informal. The formal targets contain no radius term or equality classification.

## Proof

Fix the prescribed vertex $u$. We construct a dominating set $D$ containing $u$ with $|D|+d\le\nu+2$. Use $N(x)$ for the open neighborhood of $x$. A set dominating part of the graph may include vertices outside that part.

### 1. Two covering estimates

A graph with no isolated vertices has a dominating set of size at most half its order. Take a maximal independent set. It dominates by maximality, and its complement dominates since each vertex of the independent set has a neighbor. Use the smaller set.

Let $R,U$ be disjoint. Suppose each isolated vertex of $G[R]$ has at least $b>0$ neighbors in $U$. We can dominate $R$ with a set $A\subseteq R\cup U$ satisfying

$$
2|A|\le |R|+\lfloor |U|/b\rfloor. \tag{1}
$$

Pair isolated vertices sharing a neighbor in $U$ and take a common neighbor for each pair. Continue until the remaining isolates have pairwise disjoint neighborhoods in $U$. There are at most $\lfloor |U|/b\rfloor$ of them. Use one neighbor per remaining isolate and the half-order bound on the nonisolated vertices. This also works with an empty part.

Suppose $d\ge2$ and a chosen set already dominates a nonempty proper subset $B$ of a block $C$. Suppose every vertex of $C\setminus B$ has at least $d$ neighbors inside $C$. We can finish dominating $C$ with a further set $A\subseteq C$ such that

$$
2|A|+d\le |C|+1. \tag{2}
$$

If $C\setminus B$ is independent, apply (1) with $U=B$, which has size at least $d$. Otherwise fix $z\in B$. Some endpoint $x$ of an edge in $C\setminus B$ is nonadjacent to $z$ by triangle-freeness. Take $x$ and put $U=B\cup (N(x)\cap C)$. Now $|U|\ge d+1$, and the isolates of $C\setminus(U\cup\{x\})$ have at least $d$ neighbors in $U$. Apply (1) and add the cost of $x$. Both calculations use that $t-\lfloor t/d\rfloor$ is nondecreasing and takes the values $d-1,d$ at $t=d,d+1$.

### 2. When a maximum matching misses at least two vertices

Let $r=n-2\nu-2\ge0$. Add $r$ universal vertices forming a clique. A perfect matching of the augmented graph would match at least $n-r=2\nu+2$ original vertices to other original vertices. Hence there is no perfect matching. By Tutte's theorem a set $Z$ can be deleted leaving more than $|Z|$ odd components. The augmented order is even, so there are at least $|Z|+2$ such components. Every added vertex belongs to $Z$, since otherwise the remainder would be connected.

Let $S$ be the original vertices of $Z$, $s=|S|$, and $k$ the number of odd components of $G-S$. Writing $C$ for an arbitrary component, we obtain

$$
k\ge s+r+2,\qquad s+\sum_C\lfloor |C|/2\rfloor=(n+s-k)/2\le\nu. \tag{3}
$$

Taking $S$ and using the half-order bound for each nonsingleton component costs at most $\nu$. Every singleton sees $S$. When $d=1$ this leaves room to add $u$. Assume $d\ge2$.

**Including $u$ inside one nonsingleton component.** We will keep a set of chosen vertices that dominates $S$ and all singletons. We show how to include $u$ in a component $C$ of order at least two at cost at most $\lfloor |C|/2\rfloor$, provided we can request that one specified vertex of $S$ be retained if needed.

Take $u$ and set $U=N(u)\cap C$, $t=|U|\ge1$ and $R=C\setminus(U\cup\{u\})$. Isolates in $G[R]$ have all their neighbors in $C$ inside $U$. If all have at least two there, (1) bounds twice our cost, including $u$, by

$$
2+|R|+\lfloor t/2\rfloor\le |C|.
$$

Otherwise an isolate $z$ with at most one neighbor in $U$ sees a vertex of $S$, since $d\ge2$. Ask to retain one such neighbor. Deleting $z$ creates no new isolates in $R$. All remaining isolates have at least one neighbor in $U$, since $C$ is a nonsingleton component. Apply (1) to $R\setminus\{z\}$ with $b=1$. Twice the cost is at most $2+|R|-1+t=|C|$. The Lean proof also allows blocks with internal isolates by assigning those to the chosen vertices outside the block.

**Singletons and degree two.** If $u\in S$, request that $u$ itself be retained. If $u$ is a singleton, choose it as the singleton $w$ in the next step. There is never more than one retention request. When a singleton $w$ is available, replace $d-1$ of its neighbors in $S$ by $w$, avoiding any requested vertex. The omitted neighbors see $w$ and every singleton retains a neighbor in $S$. The saving is $d-2$. For $d=2$ with no singleton we keep all of $S$. Use the preceding construction if $u$ lies inside a nonsingleton component and the half-order bound on the other nonsingleton components. In all these cases (3) pays for the result.

**No singletons and $d\ge3$.** Keep $S$. There are at least two components, so connectedness gives $s\ge1$ and hence $k\ge3$. In each odd component $C$ the set $B$ of vertices seeing $S$ is nonempty. If $B\ne C$, (2) saves at least $\lfloor(d-1)/2\rfloor$ against $\lfloor |C|/2\rfloor$. If $B=C$, the additional cost is zero, saving at least one. When $s<d$, the two disjoint open neighborhoods of the ends of an edge inside $C$ give $|C|+s\ge2d$, so the latter saving is also at least $\lfloor(d-1)/2\rfloor$. For $s\ge d$ the saving of one per odd component gives at least $d-1$. For $s<d$ we use $3\lfloor(d-1)/2\rfloor\ge d-1$. Even components retain their half-order bound. We can now add $u$ while saving at least $d-2$ in total.

### 3. When a maximum matching misses at most one vertex

Here $\nu=\lfloor n/2\rfloor$. If $d=1$, take a dominating set at the half-order bound and add $u$. If $d=2$, use the preceding construction for including $u$ inside $C=V(G)$ with $S=\varnothing$. Every isolate remaining after deleting $N[u]$ has at least two neighbors in $N(u)$. For $d\ge3$, choose any neighbor $v$ of $u$ and put

$$
U=(N(u)\cup N(v))\setminus\{u,v\},\qquad
Y=V(G)\setminus(U\cup\{u,v\}).
$$

Set $k=|U|$. The open neighborhoods are disjoint, so $k+2\ge2d$. Write $I$ for the isolates of $G[Y]$ and $W=Y\setminus I$. All neighbors of $I$ lie in $U$. Take $u,v$, use at most $\lfloor |W|/2\rfloor$ vertices for $W$ and at most $\lfloor(|I|+q)/2\rfloor$ for $I$, where $q=\lfloor k/d\rfloor$ by (1).

This suffices whenever $k+2\ge2d+q$. For $q\ge2$ this follows from $k\ge qd$. For $q=1$ it holds unless $k=2d-2$. In that case either $|I|$ even or $|W|$ odd still gives the required rounding. We are left with

$$
k=2d-2,\qquad |I|\text{ odd},\qquad |W|\text{ even}.
$$

We need a dominating set containing $u$ of size at most $2+(|I|+|W|-1)/2$. Any two isolates share a neighbor in $U$. Fix $x\in I$ and pair the others whenever needed.

### 4. The nonisolated vertices must come in pairs

Suppose the required dominating set does not exist. Then $W$ cannot be dominated by fewer than $|W|/2$ vertices, since that would pay for $x$. Moreover, if $w\in W$ shares a neighbor with $x$, deleting $w$ from $W$ must create an isolate. Otherwise that common neighbor covers $x,w$ and the remaining $|W|-1$ vertices cost at most $|W|/2-1$.

Every leaf in $G[W]$ has at least $d-1$ neighbors in $U$ and therefore shares a neighbor with $x$. Deleting the leaf must isolate its only neighbor, so these two form a component of order two. Consequently any vertex with at least two neighbors in $W$ shares no neighbor with $x$.

No $w\in W$ has $t\ge3$ neighbors in $W$. Indeed, take $w$ and apply (1) with $b=2$ to the remainder after removing its closed neighborhood in $W$, using its $t$ neighbors as the outside set. Every new isolate has at least two such neighbors, since original leaves belong to isolated edges. Twice the cost is at most $|W|+1-t+\lfloor t/2\rfloor<|W|$.

If an edge $ab$ outside the isolated edges remains, both ends have degree two in $W$. The three open neighborhoods of $a,b,x$ are pairwise disjoint. They require at least $3d$ vertices, but fit in $U$ and at most four more vertices. This gives $3d\le2d+2$, impossible. Thus $G[W]$ consists of disjoint edges.

### 5. Finish the exceptional case

For each edge in $W$, its endpoints partition $U$ by adjacency into two sets of size $d-1$. Indeed these sets are disjoint and each has size at least $d-1$.

* **Two or more edges.** Choose $p\in N(x)$. On each of two edges it sees exactly one endpoint. The two other endpoints have $d-1$ neighbors each in $U\setminus\{p\}$, a set of size $2d-3$. Choose a common neighbor $q$. The pair $p,q$ covers both edges and $x$. Use one vertex per remaining edge and pair the other isolates.
* **One edge and at least three isolates.** Pair the isolates other than $x$ and choose a common neighbor per pair. One chosen neighbor covers an endpoint of the edge. The other endpoint shares a neighbor with $x$. Taking this additional vertex suffices.
* **No edges and at least three isolates.** No vertex of $U$ sees three isolates since it could cover three together while the rest are paired. Let $T$ be the vertices of $U$ seeing two isolates. Counting incidences gives $d|I|\le |U|+|T|\le4d-4$. Thus $|I|=3$ and $|T|\ge d+2$. Any two members of $T$ share an isolate, so $T$ is independent. Each member sees at most one of $u,v$, two isolates and at most $|U|-|T|\le d-4$ other neighbors. This contradicts minimum degree $d$.

It remains that $I=\{x\}$ and $W$ is empty or consists of one edge. Put $B=N(v)\setminus\{u\}$, $X=N(x)$ and $T=B\setminus X$. Since $|B|\ge d-1$ and $|X|\ge d$, there is a $p\in B\cap X$. Triangle-freeness prevents $p$ from seeing any point of $X\cup T$. It sees at most one of $u,v$, at most $|W|/2$ points of $W$ and only $x$ in $I$. Hence

$$
d\le |U|-|X|-|T|+2+|W|/2,\qquad |T|\le |W|/2.
$$

Choose $u,x$. If one edge remains, choose its endpoint adjacent to the unique point of $T$ when $T$ is nonempty, and either endpoint otherwise. This dominates all vertices at the required cost. Every construction has retained $u$. Removing it leaves a set dominating $V(G)\setminus N[u]$ of size at most $\nu-d+1$, as claimed.

## Lean implementation

[Challenge.lean](Challenge.lean) defines closed-neighborhood domination directly. A matching is a Mathlib subgraph satisfying `IsMatching`, and the matching size is the cardinality of its edge set. The additive inequalities avoid truncated subtraction. The proof applies directly to graphs with bridges and never deletes an edge to invoke minimality.

| Step | Declarations in [Solution.lean](Solution.lean) |
| --- | --- |
| Matching size and Tutte obstruction | [matchingCard](Solution.lean#L27), [pullbackMatching](Solution.lean#L59), [padBarrier](Solution.lean#L89), [matchingCut](Solution.lean#L139) |
| Local domination | [half](Solution.lean#L295), [extendAcrossBoundary](Solution.lean#L314), [pairCover](Solution.lean#L667), [coverR](Solution.lean#L735) |
| Deficiency and extremal witnesses | [saveBlock](Solution.lean#L578), [deficientAt](Solution.lean#L1746), [extrema](Solution.lean#L643) |
| Including a specified vertex | [reserveOne](Solution.lean#L822), [cutSeedAt](Solution.lean#L926), [seedAssembly](Solution.lean#L972), [dominateAt](Solution.lean#L1811) |
| The choice of an edge | [highDegreeEdge](Solution.lean#L1113), [Frame.paired](Solution.lean#L1237) |
| Remaining cases | [Frame.atMostOneEdge](Solution.lean#L1425), [Frame.edgeMany](Solution.lean#L1473), [Frame.noEdgesMany](Solution.lean#L1568), [Frame.tiny](Solution.lean#L1657), [Frame.solve](Solution.lean#L1730) |

The project pins Lean 4.35.0 and [Mathlib at 56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). Each of the two Challenge statements has one deliberate placeholder. Solution contains none. The proof imports Mathlib directly and uses propositional extensionality, classical choice and quotient soundness. With a compatible Comparator installed, run

~~~sh
lake build Challenge Solution
lake comparator --config=comparator.json --paranoid
~~~

## Sources and contributions

Le Coassin attributes the conjecture to his automated conjecture generator at Laboratoire Holopsia and credits Claude with assistance in testing and formulating the proposed reduction. This is separate from the proof here. The separator argument uses [Mathlib's formalization of Tutte's theorem](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SimpleGraph/Tutte.lean). For the bipartite covering estimate behind (1), see Wai Chee Shiu, Xue-gang Chen and Wai Hong Chan, [*Some results on matching and total domination in graphs*](https://doi.org/10.2298/AADM100219017S), Lemma 2.1. That lemma is itself attributed to reference [6] in their paper. We prove the estimate directly and make no priority claim.

Ranbaixin directed the project and is the responsible maintainer. OpenAI Codex agents developed the mathematical argument and the Lean proofs. Earlier unpublished work in the same project supplied the matching-deficiency strategy, the pairing proof and the local boundary estimate. A separate agent suggested how to prove Le Coassin’s prescribed-vertex assertion. The complete formalization derives the separator from Tutte's theorem, reserves at most one separator vertex to keep the prescribed point, and uses the exchange in Section 4 and the capacity bound in Section 5 to finish at any edge incident to it. [formalization.yaml](formalization.yaml) records the automation and scope. This project uses the [Apache 2.0 license](LICENSE).
