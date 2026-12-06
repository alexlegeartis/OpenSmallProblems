# Exponential growth of binary Ulam words at every sufficiently large length

**Alexey Kravatskiy · December 6, 2026**

## Abstract

Let \(u(n)\) be the number of binary Ulam words of length \(n\). We prove \(u(n)\ge \rho^{n-103}\) for every \(n\ge95\), where \(\rho>1\) is the root of \(\rho^{-4}+\rho^{-12}=1\) (approximately \(1.1002762355\)). This answers the eventual exponential-growth question posed by Adutwum et al. (2025). The proof uses six explicitly certified states in a restricted binary language; a short finite checker evaluates the certificates directly from the definition. The separate density conjecture is not settled.

## 1. Definition and statement

The letters \(0,1\) are Ulam words. A longer binary word is Ulam if exactly one cut splits it into two **distinct** nonempty Ulam words. The order of the two factors in the word is respected. Bade, Cui, Labelle and Li introduced binary Ulam words in 2020 [1]. Adutwum et al. asked on page 2 of their 2025 paper whether \(u(n)\) grows exponentially and reported a subsequential exponential lower bound [2, Theorem 2]. We establish an eventual lower bound with no restriction on length.

**Theorem.** Let \(\rho>1\) satisfy \(\rho^{-4}+\rho^{-12}=1\). Then \(u(n)\ge\rho^{n-103}\) for all \(n\ge95\). In particular, \(\liminf_{n\to\infty}u(n)^{1/n}\ge\rho>1\).

## 2. Bounded memory

A word has a **safe tail** if deleting its first letter leaves no Ulam factor of length 11 through 20. Here a factor is a contiguous substring. A safe tail has no Ulam factor of any length at least 11: the defining exclusions start the induction, and every cut of a factor of length at least 21 has a part of length at least 11. By induction that part cannot be Ulam.

For a word \(w\) of length \(m\ge20\) with a safe tail, record the last 19 letters and the Ulam indicators of its prefixes of lengths \(m-9,\ldots,m\), in that order. This is its **state**. When one letter is appended, all new factors of lengths 11 through 20 are suffixes, and their status depends only on the last 19 letters and the appended letter. For a safe append, any proper suffix of the new word lies in the tail, so only suffix lengths \(j\in\{1,\ldots,10\}\) can contribute a valid cut. In each such cut the parts have different lengths, since the new length is at least 21. If \(b_k\) is the prefix's Ulam indicator, the new word is Ulam precisely when
\[
 \sum_{j=1}^{10} b_{m+1-j}\,
   {\bf 1}_{\mathcal U}(\text{length-}j\text{ suffix})=1 .
\]
The sum uses only recorded data. Thus safety and the next state depend only on the state and the appended letter. In particular, a certified multi-letter append transfers to any safe word of length at least 20 with the same starting state.

## 3. Certificate

Set
~~~text
S = 110110010110100110010
A = 110100110010
B = 11010010110100110010110100110010
~~~
The seed \(S\) is safe and Ulam. Both \(SA\) and \(SB\) are safe and have the state of \(S\). The representative of state \(i\) is \(Sp_i\); all six representatives are safe. The return \(q_i\) takes state \(i\) to the state of \(S\). Each arrow gives the destination on appending the indicated binary block.

| \(i\) | Representative suffix \(p_i\) | Return \(q_i\) | Four-letter branch | Twelve-letter branch |
|---:|---|---|---|---|
| 0 | `1101001` | `10010` | `0110` → 3 | `100101101001` → 0 |
| 1 | `110100101101001` | `10010110100110010` | `0110` → 4 | `100101101001` → 0 |
| 2 | `110100101100110100101101001` | `10010110100110010` | `0110` → 4 | `100101101001` → 0 |
| 3 | `11010010110` | `100110010110100110010` | `1001` → 1 | `011010010110` → 5 |
| 4 | `1101001011010010110` | `100110010110100110010` | `1001` → 1 | `011010010110` → 5 |
| 5 | `11010010110011010010110` | `100110010110100110010` | `1001` → 2 | `011010010110` → 5 |

After \(q_i\), append \(A^4,A^3,A^3,B,B,B\) for \(i=0,1,2,3,4,5\), respectively; \(A^k\) denotes \(k\) concatenated copies. Each combined return has length 53. From the state of \(S\) there are safe accepting endings \(T_d\), indexed by their length modulo 4:
~~~text
T_0 = empty
T_1 = 1
T_2 = 11010011000101
T_3 = 11010011000
~~~
The companion [Python 3 checker](verify.py) verifies each statement above. For a given word, it supplies a Boolean value to each nonempty substring, in order of increasing length. A singleton is true; for longer substrings the value is true exactly when one split has two true and unequal parts. Safety is checked on every tail window of each required length, and the state is computed from the full word. Thus the finite checks use the original recursive definition independently of the bounded-memory claim. They require no search, external data or dependencies.

## 4. Counting every sufficiently large length

Begin with \(Sp_0\), of length \(28\). At each of the six states the outgoing labels have lengths 4 and 12 and distinct first letters. Given any fixed total length, two different paths from this starting state spell different binary strings: at the first differing branch they disagree at its first letter, and one path cannot be a proper prefix of the other's branch sequence with equal total length.

Let \(c_t\) count paths of length \(4t\) in bits, from any of the six states. By induction on \(t\) this count is independent of the state, with \(c_0=1\), \(c_t=0\) for negative indices, and \(c_t=c_{t-1}+c_{t-3}\) for \(t\ge1\). Put \(\lambda=\rho^4\). Then \(c_t\ge \lambda^{t-2}\) for all \(t\ge0\): the first three terms are 1, and the induction uses \(\lambda^{-1}+\lambda^{-3}=1\).

From a path's last state use its specified 53-letter return. This restores the state of \(S\) at length \(81+4t\), regardless of the path. For \(n\ge95\), choose \(d\equiv n-81\pmod4\) with \(0\le d<4\), and set \(t=(n-81-|T_d|)/4\). This is a nonnegative integer since \(|T_d|\le14\). Appending \(T_d\) then gives an Ulam word of length \(n\). The \(c_t\) words are distinct, as their middle paths disagree before the equal-length returns. Hence
\[
 u(n)\ \ge\ c_t\ \ge\ \rho^{\,n-89-|T_d|}
      \ \ge\ \rho^{\,n-103}.
\]
This does not determine an exact exponential growth rate or settle the density conjecture \(u(n)/2^n=\Theta(n^{-3/10})\) [2, Conjecture 1].


## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. T. Bade, K. Cui, A. Labelle and D. Li, [*Ulam Sets in New Settings*](https://math.colgate.edu/~integers/u102/u102.pdf), **INTEGERS** 20 (2020), A102, §3.
2. P. Adutwum, H. Clark, R. Emerson, A. Sheydvasser, A. Sheydvasser and A. Tougouma, [*Distributions of Ulam Words up to Length 30*](https://math.colgate.edu/~integers/z102/z102.pdf#page=2), **INTEGERS** 25 (2025), A102, p. 2 and §3. The explicit growth question also appears in [arXiv:2410.01217v2](https://arxiv.org/pdf/2410.01217v2#page=1), July 2025.
