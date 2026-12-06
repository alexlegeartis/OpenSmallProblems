# The rank-four Hasse principle over algebraically closed threefold fields

**Alexey Kravatskiy · December 2026**

We prove the rank-four local–global principle for isotropy at the prime divisors of a fixed normal projective threefold over an algebraically closed field of characteristic not two, other than the algebraic closure of a finite field. This answers the question in Cassady's Example 3.5 (2022 preprint, 2023 publication) over its entire stated range. The proof detects the discriminant-cover quaternion by specialization to a suitable ample divisor.

## Theorem 1
Let $k$ be algebraically closed and not the algebraic closure of a finite field. Let $X$ be a normal integral projective threefold over $k$, with function field $K$. For a prime divisor $D$ on $X$, write $K_D$ for the completion at its discrete valuation.

**(1)** If $m$ is invertible in $k$, the map

$$
\operatorname{Br}(K)[m]\longrightarrow \prod_{D\in X^{(1)}}\operatorname{Br}(K_D)[m]
$$

is injective.


**(2)** If $\operatorname{char} k\ne2$, every nonsingular quadratic form of rank four over $K$ that is isotropic over each $K_D$ is isotropic over $K$.

[Cassady, Example 3.5](https://arxiv.org/pdf/2204.06368v2#page=9) records the case $X=\mathbf P^3_k$ with nonsquare determinant as open, in contrast to the square-determinant case and the counterexamples in ranks five through eight. Our argument uses the Noether–Lefschetz theorem of [Ji](https://arxiv.org/pdf/2107.12962v2), including its specialization step over countable fields. We use the standard residue and purity theorems for the prime-to-characteristic Brauer group [Colliot-Thélène–Skorobogatov, Chapter 3](https://www.imo.universite-paris-saclay.fr/~jean-louis.colliot-thelene/BGgroup_book.pdf).

## Lemma 2
Suppose $k$ is as in Theorem 1, and let $Y$ be a smooth integral projective threefold over $k$. Fix a very ample line bundle $A$ and an integer $m$ invertible in $k$. Given finitely many nonzero classes in $\operatorname{Br}(k(Y))[m]$, there is a smooth integral $S\in|A^8|$, satisfying any prescribed nonempty open condition on this linear system, at whose generic point all the classes are unramified and specialize to nonzero classes in $\operatorname{Br}(k(S))[m]$.

**Proof.**
First consider classes unramified everywhere on $Y$. By purity they belong to $\operatorname{Br}(Y)[m]$. For any smooth $S\in|A^8|$, weak Lefschetz gives an isomorphism on $H^1(-,\mu_{\ell})$ and an injection on $H^2(-,\mu_{\ell})$ for every prime $\ell\ne\operatorname{char} k$. These statements follow, for example, by applying Artin vanishing and Poincaré duality to the smooth affine complement. They imply that $\operatorname{Pic}(S)/\operatorname{Pic}(Y)|_S$ has no $\ell$-torsion. Indeed, if $M^\ell=L|_S$, the Kummer image of $L$ vanishes upon restriction, hence vanishes on $Y$. Thus $L=N^\ell$ on $Y$, and $M/N|_S$ lifts by the isomorphism on $H^1(-,\mu_{\ell})$ and the Kummer sequence, since $k^\times$ is divisible.

Ji's Proposition 4.13(1), applied with its line bundle $A^4$, gives a section for which the Picard cokernel is torsion. Its proof first gives equality of Picard rank on the geometric generic fiber. Ji's Theorem 4.11 can then be applied to the smooth family over *any* nonempty open of the parameter space; this gives equality of ranks for a $k$-point in that open, with the same torsion-cokernel conclusion as in Proposition 4.13. This is important for countable $k$. By the preceding paragraph, the torsion that remains is characteristic-primary, so $\operatorname{Pic}(Y)/m\to\operatorname{Pic}(S)/m$ is surjective. The Kummer sequences and the injection on $H^2(-,\mu_m)$ now give an injection $\operatorname{Br}(Y)[m]\to\operatorname{Br}(S)[m]$. Regularity gives an injection from $\operatorname{Br}(S)$ to $\operatorname{Br}(k(S))$.

Now let $\alpha$ be ramified along a prime divisor $E\subset Y$. Its residue, of some order $e>1$ dividing $m$, defines a cyclic degree-$e$ extension of $k(E)$. Let $E'\to E$ be the finite normalization in this extension. By geometric Bertini irreducibility [Jouanolou](https://stacks.math.columbia.edu/tag/0G4F), a general $S$ meets $E$ transversely along a generically smooth integral curve $C$, and the preimage of $C$ in $E'$ is geometrically irreducible. Indeed, the pullback hyperplane system on $E'$ is basepoint-free and its image has dimension two. Choose $S$ so that the generic point of $C$ is in the finite étale locus of the cover and off every other ramification divisor of $\alpha$. The residue character then specializes to a character of order $e$ on $k(C)$.

For the local computation let $R=\mathcal O_{Y,\eta_C}$ and choose regular parameters $t,s$ cutting out $E,S$. Since $k$ contains the $m$th roots of unity, represent the residue character at $E$ by a unit of $R/(t)$ and lift it to $u\in R^\times$. With the appropriate residue sign, subtract the symbol $(u,t)_m$ from $\alpha$. Its residue at $(t)$ now vanishes; the difference has no other height-one residue on $R$. By purity this difference belongs to $\operatorname{Br}(R)[m]$. Specializing at $S$ leaves the symbol $(\bar u,\bar t)_m$ plus a class unramified at $C$. Its residue at $C$ is the nonzero specialized character, so the specialization of $\alpha$ is nonzero. The finitely many Bertini conditions for all ramified classes can be imposed before the Picard-rank choice for the unramified classes. In particular all the choices meet the prescribed open condition.

**Proof.**
We record the transfer to the specified model. If $L/K$ is finite, normalize $X$ in $L$ and take a smooth projective resolution $Y$. This exists by resolution in characteristic zero and by Cossart–Piltant [Cossart–Piltant](https://doi.org/10.1016/j.jalgebra.2008.11.030) for threefolds in positive characteristic. Apply Lemma 2, insisting that $S$ meet the locus where $Y\to X$ is quasi-finite. Then $D=f(S)$ is a prime divisor of $X$ and $w_S|_K$ is a positive integral multiple of the valuation at $D$: the local homomorphism from the base DVR to the upstairs DVR takes units to units and a uniformizer to the maximal ideal. Hence $K_D$ embeds in $L_{w_S}$. An unramified class with nonzero specialization at $S$ is nonzero in $\operatorname{Br}(L_{w_S})$, because the Brauer group of the complete DVR identifies with that of its residue field and embeds into that of its fraction field. Taking $L=K$ proves (1).

For (2), up to similarity write $q=\langle1,-a,-b,abd\rangle$, where $d$ represents its determinant. Over $L=K(\sqrt d)$, with $L=K$ for square $d$, this is the norm form of the quaternion $(a,b)_L$. Local isotropy of $q$ implies that this quaternion splits over every $L_w$ with $w$ over a prime divisor of $X$. The transfer and Lemma 2 imply that its global Brauer class is zero. Thus $q_L$ is isotropic. Here is the elementary rank-four descent (compare [Auel–Suresh, Propositions 4.1–4.2](https://arxiv.org/abs/1709.03707)): if $d$ is nonsquare and $q$ were anisotropic, an isotropic vector $x+\sqrt d\,y$ would give $B_q(x,y)=0$ and $q(x)=-d q(y)\ne0$. The vectors $x,y$ span a binary form of determinant $-d$ modulo squares, so its binary orthogonal complement has determinant $-1$ modulo squares and is already isotropic over $K$. This contradiction proves the claim.

## Scope.

Theorem 1 answers Cassady's whole rank-four case, not the analogous statements with fewer valuations or with the excluded constant fields. The Brauer lemma is related to the dimension-four-and-higher result of Krashen–Lieblich–Shin [Krashen–Lieblich–Shin, Theorem 1.9](https://arxiv.org/abs/2305.06464); it does not assert their full Question 3.11 over general perfect constants. No publication-priority claim is made.


## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

- [Cassady](https://arxiv.org/pdf/2204.06368v2#page=9). C. Cassady, Hasse principles for quadratic forms over function fields, *J. Algebra* **628** (2023), 613–633; 2022 preprint Example 3.6, 2023 revision Example 3.5.
- [Ji](https://arxiv.org/pdf/2107.12962v2). L. Ji, The Noether–Lefschetz theorem in arbitrary characteristic, *J. Algebraic Geom.* **33** (2024), 567–600.
- [Colliot-Thélène–Skorobogatov](https://www.imo.universite-paris-saclay.fr/~jean-louis.colliot-thelene/BGgroup_book.pdf). J.-L. Colliot-Thélène and A. N. Skorobogatov, *The Brauer–Grothendieck Group*, Springer, 2021.
- [Jouanolou](https://stacks.math.columbia.edu/tag/0G4F). J.-P. Jouanolou, *Théorèmes de Bertini et applications*, Birkhäuser, 1983, Theorem 6.3(4); Stacks Project, Tag 0G4F.
- [Cossart–Piltant](https://doi.org/10.1016/j.jalgebra.2008.11.030). V. Cossart and O. Piltant, Resolution of singularities of threefolds in positive characteristic I–II, *J. Algebra* **320** (2008), 1051–1082 and **321** (2009), 1836–1976.
- [Auel–Suresh](https://arxiv.org/abs/1709.03707). A. Auel and V. Suresh, Failure of the local-global principle for isotropy of quadratic forms over function fields, *Algebra Number Theory* **18** (2024), preprint 2017.
- [Krashen–Lieblich–Shin](https://arxiv.org/abs/2305.06464). D. Krashen, M. Lieblich, and M. Shin, *Brauertsch fields*, 2023.
