# Hoàng's stronger degree condition at toughness three
Alexey Kravatskiy, 8 December 2026.

**Theorem.** Let t∈{2,3}, G be t-tough of order n≥3, p=⌊(n−1)/2⌋ and d_1≤⋯≤d_n. Assume every i∈[1,p] with d_i≤i and d_{n−i+t}<n−i satisfies d_j+d_{n−j+t}≥n for every i<j≤p. If t=3, or if t=2 and n is odd, G is Hamiltonian. An out-of-range partner n−i+t is never needed: a noncomplete t-tough graph has minimum degree ≥2t, because deleting the neighbors of a nonuniversal vertex leaves it isolated along with another vertex.

This is the exact hypothesis of Conjecture 3 of Shan–Tanyel's final 2026 article, which interprets Hoàng's 1995 Conjecture 4 in light of his Conjecture 5 (the 1995 text prints n−j+1 instead of n−j+t). The corresponding t=2,3 cases of the literal older sum hypothesis also follow by ordered degrees. Hoàng’s Theorem 6 at t=1 uses the larger range j≤⌈n/2⌉, as noted by Shan and Tanyel and in Tanyel’s thesis. Shan–Tanyel's Theorem 4 already gives all t≥4. This note leaves t=1 and even-order t=2 open. Neither the original unconditioned Chvátal toughness conjecture nor a new 2-tough (n−2)-closure result is claimed.

## Proof

Take an edge-maximal non-Hamiltonian counterexample; adding edges preserves toughness and the stated degree property because sorted degrees are coordinatewise nondecreasing. (Equally, take its (n−q)-closure.) Write the sorted vertices v_1,…,v_n; any two distinct vertices with degree sum ≥n−q are adjacent, where q=t−1. For t=2 this is Hoàng–Robin (2024) Lemma 2.1, and for t=3 it is their Lemma 2.2 with ε=1. Let Ω be the set of universal vertices. Set k=min{i≤p:d_i≤i} and let h≤p be a genuine failure (d_h≤h, d_{n−h+t}<n−h) of the original P(t). Such an h exists by Hoàng (1995), Theorem 3. There is exactly one such h, because a later failure would have degree sum <n and contradict the hypothesis at the earlier one. In particular k≤h and d_k=k by minimality since k≥2t≥4.

For α≤p let U^α={v:d(v)≥n−α}. We need two elementary facts.

1. If for every j, either d_j≥α−q or d_j≥j−q+1, then U^α⊆Ω. Otherwise take u∈U^α and its greatest-index distinct nonneighbor v_j. Closure gives d_j<α−q, so d_j≥j−q+1. By maximality u has degree ≥n−j−1, counting all higher-index vertices other than itself. The pair's degree sum is at least n−q, a contradiction.
2. |Ω|≤k−2. Otherwise |Ω|≤k (since d_k=k). If it is k, removing Ω isolates the first k vertices, incompatible with 2-toughness. If it is k−1, the first k vertices have nonuniversal degree at most one. If their induced matching has e edges, delete Ω and all their exterior neighbors; at most (k−1)+(k−2e)=2(k−e)−1 vertices are deleted and at least k−e≥2 components remain. This contradicts 2-toughness.

For i>h up to p the hypothesis gives d_i+d_{n−i+t}≥n. Closure makes v_i adjacent to all vertices of index at least n−i+t, so d_i≥i−q. Each of those high vertices is also adjacent to every vertex of index at least i (except itself), so |U^i|≥i−q. For i<h with d_i≤i, protection means |U^i|≥i−t+1.

For j≤k+q−1, d_j≥j−q+1 (d_j>j before k, and d_j≥k for k≤j≤k+q−1). If there is an index α in [k+q,h] with d_α≤α, choose the first such α. Then d_j≥j−q+1 for j<α, and d_α≥α−q since d_k=k if α=k+q, while d_{α−1}≥α if α>k+q. Fact 1 applies. If α<h this contradicts Fact 2 because |U^α|≥α−t+1≥k. If α=h<p and d_{h−1}≤h−1, protection at h−1 gives |U^h|≥h−t≥k−1, again a contradiction. If α=h<p and d_{h−1}>h−1, then d_{h−1}≥h and the top h+2−t vertices have degree ≥n−h−1 by the i=h+1 argument. Closure makes them adjacent to all vertices of index at least h−1 except themselves, so they have degree ≥n−h+1. This likewise gives |U^h|≥k−1.

If h<p, therefore, h<k+q and d_j≥j−q+1 for all j≤h. If any j>h up to p has d_j=j−q, choose the first such j. Before j all d_i≥i−q+1 and from j onward d_i≥j−q. Fact 1 makes U^j universal, though |U^j|≥j−q≥k−1. Thus all d_j≥j−q+1 through p. Fact 1 at α=p now yields |Ω|≥|U^p|≥p−q≥k−1, contradiction. Hence h=p.

The first-α argument for α<h still applies, proving d_j≥j−q+1 for all j<p. For now assume either t=3 or n odd, so 2p≥n−q. If k=p then d_p=p. If p≥k+q+1 then d_{p−1}>p−1, since there is no such low α in [k+q,p−1], and again d_p=p. But whenever d_p=p, v_p is adjacent to every vertex of index ≥p other than itself (sum≥2p≥n−q); if v_j is the largest-index distinct nonneighbor, then j<p and d_p+d_j≥(n−j−1)+(j−q+1)=n−q. This is impossible, and a universal v_p is impossible as well since p<n−1. Thus k<p≤k+q.

At α=k Fact 1 applies by definition of k. As k<h, protection gives |Ω|≥k−t+1. For t=2 this exceeds Fact 2. For t=3 it gives δ≥|Ω|≥p−4≥n/2−5. Bauer–Broersma–van den Heuvel–Veldman (1995) prove δ>n/(t+1)−1 suffices for Hamiltonicity in t-tough graphs. A non-Hamiltonian 3-tough graph then has 6≤δ≤n/4−1, so n≥28. But n/2−5>n/4−1 for n≥28, the final contradiction.


## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. C. T. Hoàng, [Hamiltonian degree conditions for tough graphs](https://doi.org/10.1016/0012-365X(93)E0214-O), *Discrete Mathematics* **142** (1995), 121–139. Theorem 3, Theorem 6, Conjectures 4–5.
2. S. Shan and A. Tanyel, [A strengthening of a degree sequence condition for Hamiltonicity in tough graphs](https://doi.org/10.1016/j.disc.2026.115134), *Discrete Mathematics* **349** (2026), 115134. Conjecture 3, Theorems 4 and 9.
3. A. Tanyel, [Some Conditions for Hamiltonicity in Tough Graphs](https://auetd.auburn.edu/handle/10415/10237), Ph.D. thesis, Auburn University, 2026. Conjecture 1.2.12 and Theorem 1.2.13.
4. C. T. Hoàng and C. Robin, [A closure lemma for tough graphs and Hamiltonian degree conditions](https://doi.org/10.1016/j.disc.2024.113872), *Discrete Mathematics* **347** (2024), 113872. Lemmas 2.1 and 2.2.
5. D. Bauer, H. J. Broersma, J. van den Heuvel, and H. J. Veldman, [Long cycles in graphs with prescribed toughness and minimum degree](https://doi.org/10.1016/0012-365X(93)E0204-H), *Discrete Mathematics* **141** (1995), 1–10.

