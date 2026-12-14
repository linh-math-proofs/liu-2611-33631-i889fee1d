# Constant-Factor Extension-Complexity Savings in Cartesian Squares of Polytopes

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/liu-2611-33631-i889fee1d>
- **Source problem:** arXiv:2611.33631
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25040939>
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

Minhao Liu's question in Section~7.3 of *Unbounded savings in the extension complexity of Cartesian products* asks whether identical factors can have a constant relative saving, not merely an unbounded absolute saving. We answer yes. For every integer $n\ge1$ we construct a positive-dimensional rational polytope $R_n$ with
\[
322n\le \xc(R_n)\le (323+2^{3211})n,\qquad
\delta(R_n,R_n)\ge n/300,
\]
where $\delta(U,V)=\xc(U)+\xc(V)-\xc(U\times V)$. Thus the ratios $\delta(R_n,R_n)/(2\xc(R_n))$ stay bounded below by the positive constant $1/(600(323+2^{3211}))$. The proof uses a fixed incidence block with a rational modulus that separates coordinates, a stability argument for nonnegative factorizations, and a facet-wedge transfer from partial slack matrices.

## The question and the result

The additivity question for linear extension complexity arose at the 2013 Dagstuhl seminar, and was formulated as Problem~3 in Stefan Weltge's dissertation and Conjecture~1.2 of Francisco Grande, Arnau Padrol, and Raman Sanyal. Grande--Padrol--Sanyal proved additivity for a simplex factor; Tiwary, Weltge, and Zenklusen extended this to a pyramid factor \cite{dagstuhl,weltge,gps,twz}. Yaroslav Shitov first exhibited strict subadditivity, with a $59$-dimensional polytope $H$ satisfying $\xc(H)=92$ and $\xc(H\times H)\le183$ \cite[Section~6.1]{shitov}. Minhao Liu's *Unbounded savings in the extension complexity of Cartesian products*, arXiv:2611.33631 (2026), independently established unbounded absolute savings for identical squares and a constant relative saving for distinct factors; Section~7.3 asks whether identical factors can have a positive relative saving \cite{liu}.

Two apparent routes leave a gap. Repeating one fixed saving example fails because copies within a single factor can already share generators. Separating $n$ blocks by growing a combinatorial alphabet raises each block's complexity and destroys a constant relative saving. We encode block identity instead by distinct rational moduli $\theta_i=i/(n+1)$ inside one fixed-size block.

We use $\xc(P)$ for the least number of inequalities in a linear extended formulation, with equations free, and write $\delta(U,V)=\xc(U)+\xc(V)-\xc(U\times V)$; take $n\ge1$ (equivalently, shift Liu's sequence index by one).

**Theorem (Answer to Liu's Section~7.3 question).** 
For Minhao Liu's question in *Unbounded savings in the extension complexity of Cartesian products*, Section~7.3, the answer is yes: for every integer $n\ge1$ there is a positive-dimensional rational polytope $R_n$ with
\[
322n\le \xc(R_n)\le Kn,\qquad
\delta(R_n,R_n)\ge\frac n{300},\qquad K=323+2^{3211}.
\]
Thus $R^{(i)}=R_{i+1}$ has $\xc(R^{(i)})\to\infty$ and
\[
\frac{\delta(R^{(i)},R^{(i)})}{2\xc(R^{(i)})}\ge\frac1{600K}>0
\quad(i\ge0).
\]

\smallskip
\noindent*Roadmap.*
We first use Yannakakis's factorization theorem to reduce the problem to nonnegative rank. We then use large probes to lock a fixed block; distinct moduli force rigidity between blocks, and a balanced measure charges the remaining generators. Coordinate facets retain the matrix bounds, while equal wedge costs cancel in the deficit. Lean independently verifies the quantitative theorem for every $n\ge1$ using standard axioms.

## Nonnegative rank and facet wedges

For a nonnegative matrix $M$, $\rk(M)$ denotes the least number of nonnegative vectors whose conic hull contains every column of $M$. If $M$ and $N$ have columns $M_c$ and $N_{c'}$, respectively, their $1$-product $M\ot N$ has columns $(M_c,N_{c'})$, with the two vectors stacked. This is the slack-matrix product convention used for Cartesian products; see Aprile, Conforti, Fiorini, Faenza, Huynh, and Macchia \cite{aprile}. Yannakakis's factorization theorem gives
\[
\xc(Q)=\rk(S_Q),\qquad S_{Q\times Q'}=S_Q\ot S_{Q'},
\]
for positive-dimensional polytopes, where $S_Q$ is the facet--vertex slack matrix \cite[Section~4]{yannakakis}.

We first record the splitting fact behind the wedge transfer. Let $M$ have columns $M_c$, and let $\sigma=(\sigma_c)$ be a nonzero nonnegative row. Form $M^\sigma$ by replacing each column with the two columns $(M_c,\sigma_c e_1)$ and $(M_c,\sigma_c e_2)$, where the $e_t$ are the standard basis vectors of $\R^2$.

**Lemma.** 
Suppose that for every nonzero row $F$ of $M$ there is a column $c$ with $M_{F,c}=0<\sigma_c$. Then
\[
\rk(M^\sigma)=\rk(M)+2.
\]

**Proof.** 
We append $(0,e_1)$ and $(0,e_2)$ to a minimum generating family to prove the upper bound. For the reverse bound, we consider a factorization of $M^\sigma$ and discard unused generators. Let $G_t$ be the generators positive in bottom coordinate $t$. Both sets are nonempty and disjoint: a column has positive support in only one bottom coordinate, and every retained generator is used by some column. Columns of the first type show that generators outside $G_2$ generate $M$ on its original rows, so $r-|G_2|\ge\rk(M)$; similarly $r-|G_1|\ge\rk(M)$. If $r\le\rk(M)+1$, these inequalities force $|G_1|=|G_2|=1$. The unique generator in $G_t$ must vanish in every nonzero top row: we use the column $c$ supplied by the hypothesis, whose $F$-entry is zero but whose $t$-th bottom entry is positive. It also vanishes on zero rows because it is used. Removing these two generators leaves at most $\rk(M)-1$ generators for $M$, a contradiction.

Liu proves the facet-wedge transfer as Theorem~3 and the splitting lemma as Lemma~5; Shitov gives an independent splitting argument in manuscript~6.1, Lemma~6 \cite[Theorem~3 and Lemma~5]{liu} \cite[manuscript~6.1, Lemma~6]{shitov}.

**Proposition.** 
Let $Q=\conv(V)$ be a positive-dimensional rational polytope, where $V$ is a finite rational generating set. Suppose its coordinate inequalities $x_F\ge0$ describe the retained facets, and let $M=(v_F)_{F\in\mathcal F,\,v\in V}$ be their slack matrix. Suppose the remaining $k$ facet inequalities are $\sigma_j(x)\ge0$. Assume each coordinate row has a zero among $V$, each $\sigma_j$ is positive at some point of $V$, and for every pair $(F,j)$ some $v\in V$ has $v_F=0<\sigma_j(v)$. Set
\[
\widehat Q=\{(x,z):x\in Q,\ 0\le z_j\le\sigma_j(x)\ (1\le j\le k)\}.
\]
Then
\[
\xc(\widehat Q)=\rk(M)+2k,\qquad
\xc(\widehat Q\times\widehat Q)\le\rk(M\ot M)+4k.
\]
In particular,
\[
\delta(\widehat Q,\widehat Q)\ge2\rk(M)-\rk(M\ot M).
\]

**Proof.** 
Write a size-$\rk(M)$ factorization as $M=G\Lambda_0$ with $G,\Lambda_0\ge0$. The upper formulation imposes the free linear equations $x\in\operatorname{aff}(Q)$ and $x=Gu$, the inequalities $u\ge0$, and the two inequalities $z_j\ge0$, $\sigma_j(x)-z_j\ge0$ for each wedge. Since $G\ge0$, the equation $x=Gu$ implies all retained coordinate inequalities; the affine-hull equations and wedge inequalities then give exactly $\widehat Q$. For the product, we apply the same construction to $Q\times Q$ and its $2k$ wedge functionals, giving the stated upper bound.

For the lower bound on $\widehat Q$, we evaluate its $|\mathcal F|+2k$ facet slacks at the lifted points $(v,b\odot\sigma(v))$, where $b\in\{0,1\}^k$ and
\[
b\odot\sigma(v):=(b_1\sigma_1(v),\ldots,b_k\sigma_k(v)).
\]
Every vertex of $Q$ belongs to $V$, while each extra point of $V$ is a convex combination of vertices; because the slacks are affine, adding those columns does not change nonnegative rank. The same holds for the lifted points, so this matrix has the slack nonnegative rank of $\widehat Q$. For each new wedge, the two rows appended to the preceding slack matrix are exactly the split operation of Lemma~(lem:split); the cross-nonvanishing assumption supplies its zero witnesses, including for previously added wedge rows by choosing the corresponding endpoint. Iterating gives slack nonnegative rank at least $\rk(M)+2k$. Yannakakis's theorem completes the equality. Subtracting the product upper bound from twice this equality proves the deficit inequality.

## A fixed block with a moving modulus

We need bounded block size without allowing two distinct coordinates to share the same five generators. Increasing the label alphabet restores separation but makes the cost per saved generator grow. We instead fix one block and vary a rational modulus inside it.

Let
\[
\B=\binom{\{0,1,2,3,4\}}3\setminus\{\{0,1,2\}\},\qquad
P_1=\{0,1,2\},\quad P_2=\{3,4\}.
\]
Thus $|\B|=9$, every two members of $\B$ intersect, and every $T\in\B$ meets both $P_1$ and $P_2$. Define a simple bipartite graph $\Gamma$ with left nodes $0,\ldots,4$, right nodes $\B\cup\{P_1,P_2\}$, and an edge $(s,R)$ when $s\in R$. It has $16$ nodes, $32$ edges, maximum degree $D=7$, and minimum degree $2$. Put $N=10$ copies on each edge, and write $p=32N=320$.

For each node $f$ let $I(f)$ be its incident edges. A row is a pair $(f,\eta)$, with $\eta:I(f)\to[N]$. For every copied edge $(e,c)$ define its star vector $g_{e,c}$ to be $1$ in row $(f,\eta)$ exactly when $e\in I(f)$ and $\eta(e)=c$, and $0$ otherwise. There are $23{,}010{,}100$ rows in one block. A coarse vector on the $16$ nodes is lifted by repeating its value in every row over that node. This $N$-copy choice-lifted incidence construction adapts the framework of Liu's Section~6 to a fixed-size block \cite[Section~6]{liu}.

For $T\in\B$, we let $v_T$ be the lift of the vector equal to $1$ on the left nodes in $T$, equal to $2$ at right node $T$, and zero elsewhere. For rational $\theta\in(0,1)$, we let $v_{P(\theta)}$ be the lift equal to $1$ at every left node, $3-\theta$ at $P_1$, $1+\theta$ at $P_2$, and zero at the nine triple nodes. The parameter records the slice $x_0+x_1+x_2=\theta$ of the simplex $\Delta_4$.

The design constraint is that ordinary triple targets must all have a common left label, whereas the modulus target must remember the mass assigned to $P_1$. With this in mind, define $W(\theta,\Lambda)$ to have the $10(1+p)=3210$ columns
\[
v_u,\quad v_u+\Lambda g_{e,c}
\quad(u\in\B\cup\{P(\theta)\},\ e\in E(\Gamma),\ c\in[N]).
\]
For $n\ge1$, set
\[
\theta_i=\frac{i}{n+1},\qquad H=323n,\qquad
\Lambda=\bigl(1000H^2(n+1)\bigr)^2,\qquad
M_n=W(\theta_1,\Lambda)\ot\cdots\ot W(\theta_n,\Lambda).
\]
These choices pin the modulus spacing, the factorization-size upper bound, and the probe error scale.

**Lemma.** 
\[
\rk(M_n)\le(p+3)n=323n,\qquad
\rk(M_n\ot M_n)\le(2p+5)n=645n.
\]

**Proof.** 
For $x\in\Delta_4$ supported on $T\in\B$,
\[
v_T=\sum_{s\in T}x_sb_s+
\sum_{s\in T}(1-x_s)\sum_{c=1}^N g_{(s,T),c},
\]
where $b_s$ is the lift of the left-node indicator. If $x_0+x_1+x_2=\theta$, then
\[
v_{P(\theta)}=\sum_{s=0}^4x_sb_s+
\sum_{s=0}^2(1-x_s)\sum_cg_{(s,P_1),c}
+\sum_{s=3}^4(1-x_s)\sum_cg_{(s,P_2),c}.
\]
In block $i$, we use the $p$ stars and the three vectors $b_3,b_4,\theta_i b_0+(1-\theta_i)b_3$ to generate every target; star-shifted columns add one star coefficient. For the square, we use the $2p$ one-sided stars and five shared vectors $(b_s,b_s)$ per pair of blocks. Two triple targets share some $s\in T\cap T'$. A triple target and a modulus target share the vector $\theta_i b_a+(1-\theta_i)b_b$ for $a\in T\cap P_1$, $b\in T\cap P_2$. Two modulus targets use $s=0,3$. These representations give the two bounds.

## Locking stars and the local obstruction

We now prove the lower bound for $\rk(M_n)$. The large-scale star probes, deficient-star count, and good-block reduction adapt Liu's Section~6 locking framework to the rationally marked blocks \cite[Section~6]{liu}. We consider a nonnegative factorization with $r\le H$ generators; the case $r>H$ already exceeds the required lower bound. We normalize each used generator $w$ by $\|w\|_\infty=1$. In a representation of a column $x$, its coefficient is at most $\|x\|_\infty$.

For each star $g$, take the column with $v_{T_0}+\Lambda g$ in its block and $v_{T_0}$ elsewhere, where $T_0=\{0,1,3\}$, and divide a factorization of that column by $\Lambda$. The resulting probe $y_g$ satisfies $\|y_g-g\|_\infty\le2/\Lambda$. Put
\[
\tau=\frac1{1000H^2(n+1)},\quad \beta=2\tau,\quad
\epsilon=\frac2\Lambda+H\tau,\quad
\delta=\frac1{20(n+1)}.
\]
Call $w$ assigned to $g$ if its coefficient in $y_g$ is at least $\tau$. The parameter choice gives
\[
H(2\beta+\tau)<1,\qquad
\beta\le\frac{\epsilon}{1-\epsilon},\qquad
\frac{48H\epsilon}{1-\epsilon}<\delta. \tag{1}
\]
Outside the support of an assigned star, $w\le\beta<1$. A row where $w=1$ must therefore lie in every star to which $w$ is assigned. All such stars meet at one node of one block and use distinct incident edges; hence a generator is assigned to at most $D=7$ stars and never to two copies of one edge.

Call a star deficient if it has no generator assigned to it alone. Let $b$ be the number of deficient stars, $a$ the number of remaining assigned generators after reserving one exclusive generator for every other star, and $u$ the number of unassigned generators. Then
\[
r\ge pn-b+a+u. \tag{2}
\]
Each deficient star must have at least $N=10$ generators assigned to it. Indeed, at an endpoint, each other assigned star covers at most a $1/N$ fraction of the $N^{\deg(f)-1}$ rows selecting its copy. Fewer than $N$ such stars leave a row uncovered; there the assigned terms contribute at most $2\beta$ each and the unassigned terms at most $\tau$ each, so the probe value is at most $H(2\beta+\tau)<1$. But on this row the probe itself is at least $1$, a contradiction. Since each of the $a$ generators covers at most seven stars, $10b\le7a$. Mark every star to which one of those $a$ generators is assigned. A block is good if every coarse edge still has an unmarked copy. A block that is not good uses ten distinct marked generators on one edge, so the number $n_g$ of good blocks satisfies
\[
b\le\frac7{10}a,\qquad n_g\ge n-\frac a{10}. \tag{3}
\]

In each good block choose one unmarked copy of every coarse edge and the resulting selected row $r_{i,f}$ for each of the $16$ nodes $f$. Define
\[
\Phi_{i,0}(z)=\sum_{s=0}^4z_{r_{i,s}}-\sum_{R\in\B\cup\{P_1,P_2\}}z_{r_{i,R}},
\qquad
\Phi_{i,P}(z)=z_{r_{i,0}}+z_{r_{i,1}}+z_{r_{i,2}}-z_{r_{i,P_1}}.
\]
Every target has $\Phi_{i,0}=1$, and the modulus target has $\Phi_{i,P}=\theta_i$. The first functional annihilates every star. The second also annihilates every star except selected edges from a left node in $P_1$ to a triple node; a generator reserved for one of those stars has coefficient zero on a modulus target, because that target vanishes at the triple node. An unmarked star is non-deficient and has no other assigned generator besides its reserved one, since any additional assigned generator would mark it. Thus for a reserved generator of an unmarked star $g$, its probe coefficient $c$ satisfies $\|cw-g\|_\infty\le\epsilon$ and $c\ge1-\epsilon$. Since both functionals annihilate $g$ except in the stated zero-coefficient case, their values on $w$ are bounded by $16\epsilon/(1-\epsilon)$. Every assigned generator not reserved for an unmarked star—including a reserved generator belonging to a marked star—is assigned to a marked star, so its entries on the $16$ selected rows are at most $\beta$; the two functional norms there are at most $16$ and $4$. Each small-target coefficient is at most $3$, and there are at most $H$ generators. Thus the total assigned contribution is at most $48H\epsilon/(1-\epsilon)<\delta$, by (1). On any small target (one unshifted target in each block), the unassigned generators therefore supply $\Phi_{i,0}$ to within $\delta$ of $1$, and supply $\Phi_{i,P}$ to within $\delta$ of $\theta_i$ when the target in block $i$ is $P(\theta_i)$:
\begin{equation}\tag{4}
\left|\sum_{w\ {\rm unassigned}}\lambda_{w,x}\Phi_{i,0}(w)-1\right|\le\delta,\qquad
\left|\sum_{w\ {\rm unassigned}}\lambda_{w,x}\Phi_{i,P}(w)-\theta_i\right|\le\delta.
\end{equation}

Restrict attention to unassigned generators allowed at $T_0$ in every bad block and positive on some selected row of a good block; call this set $\mathcal U$. For $w\in\mathcal U$, let $J_w$ be the good blocks on whose selected rows it is positive and put $d_w=|J_w|$. A generator is allowed at target $T$ if it vanishes wherever that target vanishes, as nonnegativity forces its coefficient to be zero otherwise.

We give the six triples with $|T\cap P_1|=2$ mass $2/15$ each and the three triples with $|T\cap P_1|=1$ mass $1/15$ each; call this probability measure $\mu$. Every left node belongs to a random $T\sim\mu$ with probability $3/5$. If $w$ is positive on a selected right row, its chance of being allowed is at most $2/15$; if it is positive only on left rows, its allowed triples must contain its nonempty left support. For any two distinct left nodes $a,b$, some triple in $\B$ contains $a$ and avoids $b$, so equality in the marginal bound occurs only for a singleton left support. Consequently
\[
\Pr_{T\sim\mu}(w\text{ is allowed at }T\text{ in block }i)\le\frac35
\quad(i\in J_w). \tag{5}
\]
Equality is possible only when $w$ vanishes on all selected right rows and has support on exactly one selected left row.

**Lemma.** 
Fix a good block $i$ and arbitrary targets in all other good blocks. At least three members of $\mathcal U$ active in block $i$ are allowed at those targets.

**Proof.** 
If at most two survive the targets outside $i$, (4) says that for every $T\in\B$ at least one surviving generator is allowed at $T$ in block $i$. Averaging over $\mu$ and using (5) forces exactly two survivors, each with allowed probability at least $2/5>2/15$. Hence both vanish on all selected right rows. If their nonempty left supports contain $a$ and $b$, respectively, then when $a\ne b$ and $\{a,b\}\ne\{3,4\}$ the triple $[5]\setminus\{a,b\}$ lies in $\B$ and avoids both; when $a=b$, we choose a triple in $\B$ avoiding $a$. Either case contradicts coverage. Thus their supports must be the two singleton sets $\{3\}$ and $\{4\}$, so both have $\Phi_{i,P}=0$. But (4) at $P(\theta_i)$ requires a positive total within $\delta$ of $\theta_i\ge1/(n+1)>\delta$. This contradiction proves the claim.

**Lemma.** 
Let $i\ne j$ be good blocks. Fix targets in every other good block. If every unassigned generator that survives those fixed targets and is active in either $i$ or $j$ is active in both, then at least six such generators survive.

**Proof.** 
Suppose there are $s\le5$. Let $N_i(T)$ count these surviving generators allowed at $T$ in block $i$. For each $T\in\B$ on block $i$, we apply Lemma~(lem:three) to block $j$ to get $N_i(T)\ge3$. Averaging and (5) yields
\[
3\le\mathbb E_\mu N_i(T)\le\frac35s\le3.
\]
Equality forces $s=5$, all five generators to have allowed probability $3/5$, and $N_i(T)=3$ for every $T\in\B$. By the equality case of (5), they are pure left singletons on block $i$. If $c_t$ counts those supported at $t$, then $\sum_{t\in T}c_t=3$ for all $T\in\B$; taking complements of pairs other than $\{3,4\}$ gives $c_0=\cdots=c_4=1$. The same argument on block $j$ labels the five generators by a permutation $\pi$ of the left nodes, with positive values $a_k,b_k$ on the corresponding selected rows.

The permutation preserves $P_1$. Otherwise $\pi(P_1)\in\B$; at targets $P(\theta_i)$ and $\pi(P_1)$ only the three generators labelled $0,1,2$ can contribute. On these, $\Phi_{i,0}$ and $\Phi_{i,P}$ agree, contradicting (4), since $1-\theta_i\ge1/(n+1)>2\delta$. Next, for each $k$ choose triples $T_i,T'_j\in\B$ meeting only at $k$. Such pairs are, for $k=0,\ldots,4$, respectively
\[
(\{0,1,3\},\{0,2,4\}),\
(\{0,1,3\},\{1,2,4\}),\
(\{0,2,3\},\{1,2,4\}),\
(\{0,1,3\},\{2,3,4\}),\
(\{0,1,4\},\{2,3,4\}).
\]
At targets $T_i,\pi(T'_j)$ only generator $k$ is allowed. Equation (4) gives
\[
|\lambda a_k-1|\le\delta,\quad|\lambda b_k-1|\le\delta,
\quad\left|\frac{b_k}{a_k}-1\right|\le\frac{2\delta}{1-\delta}.
\]
At the pair $P(\theta_i),P(\theta_j)$, only $k=0,1,2$ contribute to $\Phi_P$. Therefore
\[
|\theta_i-\theta_j|
\le2\delta+\frac{2\delta}{1-\delta}(\theta_i+\delta)
<6\delta<\frac1{n+1},
\]
whereas distinct moduli differ by at least $1/(n+1)$. The contradiction proves the lemma.

## Global charging

Partition $\mathcal U$ by $d_w$. Write $u_d=|\{w:d_w=d\}|$, $U=|\mathcal U|\le u$, and let $u_1(i)$ count the generators active only at $i$. The $d_w=2$ generators form a multigraph $G_2$ on the good blocks; let $D(i)$ be its degree. Set
\[
E_3(i)=\sum_{\substack{w:\ i\in J_w\\d_w\ge3}}
\left(\frac35\right)^{d_w-1},\qquad
S_3=\sum_iE_3(i)=\sum_{d\ge3}d\left(\frac35\right)^{d-1}u_d.
\]
Choose targets independently from $\mu$ in all good blocks except $i$. Lemma~(lem:three) and (5) give
\[
3\le u_1(i)+\frac35D(i)+E_3(i).
\]
Summing and using that $d(3/5)^{d-1}\le27/25$ for $d\ge3$ gives
\[
u_2\le U-u_1-\frac{25}{27}S_3,\qquad
\frac65U-3n_g\ge\frac15u_1+\frac19S_3. \tag{6}
\]
Call $i$ dirty if $u_1(i)>0$ or $E_3(i)\ge27/125$. Markov's inequality gives
\[
n_{\rm dirty}\le u_1+\frac{125}{27}S_3. \tag{7}
\]
Every clean block has degree at least $5$, since
$3\le(3/5)D(i)+E_3(i)<(3/5)D(i)+27/125$.

**Proposition.** 
\[
u\ge\frac{3505}{1401}\,n_g.
\]

**Proof.** 
Let $C_5$ be the clean degree-$5$ vertices and $C_{\ge6}$ the other clean vertices. A degree-$5$ clean vertex cannot have two distinct neighbours in $G_2$. To see this, choose targets on at most three of its neighbours so that at least three of its five incident multiedges are forbidden: if one multiplicity is at least three, use that neighbour and one other; otherwise use three neighbours. Each such target exists by averaging in (5), since among $m$ parallel edges one can forbid at least $m-\lfloor3m/5\rfloor$. A generator of degree $d\ge3$ active at $i$ has at least $\max(0,d-4)$ other active blocks not fixed in this choice. Its chance of surviving random targets there is at most
\[
\left(\frac35\right)^{\max(0,d-4)}
\le\frac{125}{27}\left(\frac35\right)^{d-1}.
\]
Thus the expected number of these surviving generators is at most $(125/27)E_3(i)<1$, so some choice kills all of them. With $u_1(i)=0$ and at most two of the five degree-two edges left, at most two generators remain, contradicting Lemma~(lem:three).

Two vertices of $C_5$ cannot share all five incident edges. A generator of degree $d\ge3$ meeting just one vertex of the pair survives the random targets away from the pair with probability at most $(3/5)^{d-1}$; one meeting both survives with probability at most $(3/5)^{d-2}<2(3/5)^{d-1}$. Hence the expected number of surviving generators of degree at least three is less than $E_3(i)+E_3(j)<54/125<1$, and we can choose targets killing all of them. If all five degree-two edges joined the pair, at most five generators would then survive and all would be active on both blocks, contradicting Lemma~(lem:rigidity). The preceding paragraph now shows $C_5$ is independent in $G_2$, so
\[
5|C_5|\le u_2,\qquad 5|C_5|+6|C_{\ge6}|\le2u_2.
\]
Adding these inequalities with coefficients $1$ and $5$ gives
$30(n_g-n_{\rm dirty})\le11u_2$. Combining this with (6) and (7),
\[
\begin{aligned}
30n_g
&\le11\left(U-u_1-\frac{25}{27}S_3\right)
 +30\left(u_1+\frac{125}{27}S_3\right)\\
&=11U+19u_1+\frac{3475}{27}S_3\\
&\le11U+\frac{3475}{3}\left(\frac15u_1+\frac19S_3\right)\\
&\le1401U-3475n_g.
\end{aligned}
\]
Thus $3505n_g\le1401U\le1401u$, as required.

Now (2), (3), and Proposition~(prop:charge) imply
\[
r\ge pn-\frac7{10}a+a+\frac{3505}{1401}\left(n-\frac a{10}\right)
=\left(p+\frac{3505}{1401}\right)n+\frac{349}{7005}a.
\]
In particular,
\[
\rk(M_n)\ge\left(320+\frac{3505}{1401}\right)n. \tag{8}
\]

## From the matrix to rational polytopes

For one block let $C(\theta,\Lambda)$ be the convex hull of the $3210$ columns of $W(\theta,\Lambda)$. The affine hull is the translate of the span of its stars: every target has left-node sum minus right-node sum equal to $1$, each star is a scaled difference of two generating columns, and the connected bipartite incidence matrix spans the signed-balanced node subspace. Each coordinate row has both a zero target and a positive target: for a left node use a triple avoiding it and any modulus target; at a triple node use the modulus target and that triple; at $P_1$ or $P_2$ use $v_{T_0}$ and the modulus target. Thus each coordinate inequality $x_F\ge0$ is proper. To verify the dimension of its zero face, we show that a linear combination of stars vanishing in row $F=(f,\eta)$ can be rewritten using only stars vanishing there. For a right node $f=R$, two incident edges $(s_1,R),(s_2,R)$ have another common right neighbour $R'$; this follows by checking that every pair of left nodes has at least one common right neighbour besides any fixed common neighbour. The alternating $4$-cycle
\[
e_{s_1R}-e_{s_1R'}+e_{s_2R'}-e_{s_2R}
\]
has zero incidence at every node and changes the coefficients at the two selected edges of $R$ by $+1,-1$. For a left node $f=s$, take two incident right nodes $R_1,R_2$, choose $a_i\in R_i\setminus\{s\}$, and choose $T'\in\B$ containing $a_1,a_2$ but not $s$. The alternating $6$-cycle
\[
e_{sR_1}-e_{a_1R_1}+e_{a_1T'}-e_{a_2T'}+e_{a_2R_2}-e_{sR_2}
\]
does the same; when $a_1=a_2$ it reduces to a $4$-cycle. For $R_1\ne R_2$, at least two triples in $[5]\setminus\{s\}$ contain $a_1,a_2$, and at most one is excluded from $\B$, so $T'$ exists. In these relations each coarse edge vector means the sum of its $N$ copied stars. Subtracting suitable multiples eliminates all selected-edge coefficients at $F$ whenever their sum is zero. Choose a target $v_{u_0}$ with $(v_{u_0})_F=0$. Every star vanishing at $F$ is a direction between $v_{u_0}$ and $v_{u_0}+\Lambda g_{e,c}$, both of which lie in the zero face. Thus that face contains all star directions in the kernel of row $F$, and the cycle reduction shows it has codimension one in the affine hull. The coordinate facets are distinct because their restrictions to the star directions are distinct nonzero incidence rows.

There are at most $2^{3210}$ other facets in one block: a facet is determined by the subset of the $3210$ generating points on which its slack vanishes. The rational generating points give rational facet inequalities. We first form the $n$-fold product
\[
Q_n=\prod_{i=1}^n C(\theta_i,\Lambda).
\]
Its retained coordinate rows form $M_n$. Pull back each non-coordinate facet of each block to $Q_n$; the total number $k_n$ of omitted facets satisfies $k_n\le2^{3210}n$. Cross-nonvanishing holds for a coordinate row and any such omitted facet: if both belong to the same block, facet incomparability gives a generating point with coordinate slack zero and omitted slack positive; if they belong to different blocks, choose these two witnesses independently in their respective factors and arbitrary generating points in the others. Thus Proposition~(prop:wedge) applies to $Q_n$. Wedging its $k_n$ omitted facets constructs the rational polytope $R_n=\widehat{Q_n}$, with
\[
\xc(R_n)=\rk(M_n)+2k_n,\qquad
\xc(R_n\times R_n)\le\rk(M_n\ot M_n)+4k_n.
\]
The wedge terms cancel in the deficit. By Lemma~(lem:upper) and (8),
\[
\begin{aligned}
\xc(R_n)&\ge\left(320+\frac{3505}{1401}\right)n>322n,\\
\xc(R_n)&\le323n+2\cdot2^{3210}n=Kn,\\
\delta(R_n,R_n)&\ge
2\left(320+\frac{3505}{1401}\right)n-645n
=\frac5{1401}n>\frac n{300}.
\end{aligned}
\]
These inequalities prove Theorem~(thm:main). The sequence uses $R_{i+1}$, so the lower bound on extension complexity tends to infinity, and the ratio bound follows from $\xc(R_n)\le Kn$.

## Proof and verification boundary

The lower bound above is a hand proof for arbitrary real nonnegative factorizations; its estimates are symbolic and hold for every $n\ge1$. The displayed triple pairs give explicit singleton-intersection witnesses, and the alternating $4$- and $6$-cycles give the finite facet check. The exported Lean theorem proves Liu's quantified question using $322n\le\xc(R_n)\le Kn$ and $\delta(R_n,R_n)\ge n/300$, hence the positive relative-saving conclusion, for all $n\ge1$ and using standard axioms. The hand proof establishes rationality of $R_n$ and the sharper estimate $\delta(R_n,R_n)\ge(5/1401)n$; neither is included in the Lean statement.

The companion exact-arithmetic check verifies the reduced incidence graph at $N=2$, the corresponding target decompositions, all $15{,}504=\binom{20}{5}$ multisets of five support types, and the rational error inequalities at $n\in\{1,2,10,100,10^6\}$. These finite and sampled checks are supplementary: they do not establish the universal quantifier, which is supplied by the hand proof and the Lean verification. No external classification assumption enters the argument.

## Verification and Acknowledgments

The language model GPT-6 Luna did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.25040939>.

## References

- **[dagstuhl]** L. B. Beasley, H. Klauck, T. Lee, and D. O. Theis,
*Communication complexity, linear optimization, and lower bounds for the nonnegative rank of matrices (Dagstuhl Seminar 13082)*,
Dagstuhl Reports **3**(2) (2013), 127--143.
[doi:10.4230/DagRep.3.2.127](https://doi.org/10.4230/DagRep.3.2.127).

- **[aprile]** M. Aprile, M. Conforti, S. Fiorini, Y. Faenza, T. Huynh, and M. Macchia,
*Slack matrices, $k$-products, and 2-level polytopes*,
Discrete Applied Mathematics **354** (2024), 199--213.
[doi:10.1016/j.dam.2022.07.028](https://doi.org/10.1016/j.dam.2022.07.028).

- **[gps]** F. Grande, A. Padrol, and R. Sanyal,
*Extension complexity and realization spaces of hypersimplices*,
Discrete \& Computational Geometry **59** (2018), 621--642.
[doi:10.1007/s00454-017-9925-4](https://doi.org/10.1007/s00454-017-9925-4).

- **[shitov]** Y. Shitov,
*Illusions of stolen science. II. Mathematicians*,
ResearchGate preprint, publication no.~417554755 (5 November 2026), Section~6.1;
manuscript~6.1, *Extension complexity can be strictly subadditive under Cartesian products*,
Theorem~1 (2 November 2026).
[Source](https://www.researchgate.net/publication/417554755).

- **[twz]** H. R. Tiwary, S. Weltge, and R. Zenklusen,
*Extension complexities of Cartesian products involving a pyramid*,
Information Processing Letters **128** (2017), 11--13.
[doi:10.1016/j.ipl.2017.07.011](https://doi.org/10.1016/j.ipl.2017.07.011).

- **[liu]** M. Liu,
*Unbounded savings in the extension complexity of Cartesian products*,
arXiv:2611.33631 (2026), Theorem~1 and Section~7.3.
[arXiv:2611.33631](https://arxiv.org/abs/2611.33631).

- **[weltge]** S. Weltge,
*Sizes of Linear Descriptions in Combinatorial Optimization*,
doctoral dissertation, Otto-von-Guericke-Universit\"at Magdeburg (2015), Problem~3.
[doi:10.25673/4350](https://doi.org/10.25673/4350).

- **[yannakakis]** M. Yannakakis,
*Expressing combinatorial optimization problems by linear programs*,
Journal of Computer and System Sciences **43** (1991), 441--466, Section~4.
[doi:10.1016/0022-0000(91)90024-Y](https://doi.org/10.1016/0022-0000(91)90024-Y).
