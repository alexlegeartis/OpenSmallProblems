# Translating prescribed strips to cover a disk

**Question.** How much total width guarantees that strips with prescribed orientations can be independently translated to cover a disk?

**Answer.** For a disk of radius \(R\), total width at least \(RC_*\) suffices, where
\[
 C_*=\frac{\pi}{\cos\psi}=4.644204107\ldots,\qquad
 \sin\psi=1-\frac{\psi}{\pi},\quad 0<\psi<\frac{\pi}{2}.
\]
The strips are closed. Neither their individual widths nor their orientations are changed. They can be ordered so that the part of the disk not yet covered is convex after every step. The upper bound is not asserted to be sharp.

## Background

Groemer (1981) and Makai–Pach (1983) asked the converse of the classical plank problem: for each dimension, does sufficiently large total width guarantee a translative cover of a unit ball? The plane case was established by Makai–Pach and independently by Erdős–Straus (unpublished, as credited by Groemer). Groemer's 1984 Theorem 1(2), applied to the unit-radius disk, gives \(C_2\le4\sqrt 2\). Smurov and Spivak (1998) gave the stronger \(C_2\le\pi+2\) by a disk-specific application of angular shaving, proved \(C_2\ge\pi\), and asked whether \(\pi\) suffices. Doledenok and Doledenok (2019, §6) give the same interval. We keep the angular ordering but replace its perimeter bookkeeping with a rotating one-cap comparison averaged over all choices of starting direction. The general existence question in dimensions \(d\ge3\) remains open in the primary account of Kupavskii–Pach (2026, §1); the results below concern the disk only.

## Proof

Normalize the radius to \(1\) and center the disk \(B\) at the origin. Write \(n(\theta)=(\cos\theta,\sin\theta)\) and \(g(c)=\sqrt{1-c^2}\) for \(-1\le c\le1\). Orientations are angles modulo \(\pi\), because choosing a sign for a normal does not rotate the strip.

**Cap support.** Suppose the current uncovered set lies in \(B\cap\{x:n(\theta)\cdot x<c\}\), with \(-1<c\le1\). For \(0\le h\le\pi\), its support in direction \(n(\theta+h)\) is at most
\[
 \Phi_h(c)=\cos\bigl(\max\{\arccos c-h,0\}\bigr).
\]
Indeed, use the containing closed cap. If \(\cos h\le c\), the point \(n(\theta+h)\) belongs to it. If \(\cos h>c\), put \(x=z n(\theta)+y n(\theta+\pi/2)\). The objective is at most \(z\cos h+\sqrt{1-z^2}\sin h\); its maximum for \(-1\le z\le c\) is at \(z=c\), giving \(\cos(\arccos c-h)\). This also applies to the full-disk bound at \(c=1\). For fixed \(c\), the flow \(h\mapsto\Phi_h(c)\) solves \(dc/dh=g(c)\) until \(1\), and then stays constant. In particular it handles gaps large enough to saturate at \(1\).

**Sweep.** Choose a phase \(s\) uniformly in \(\mathbb R/\pi\mathbb Z\), avoiding the finitely many normals. Lift the given angles to \((s,s+\pi)\) and process the strips in angle order, with ties arbitrary. Start the scalar state at \(1\). Between strip angles use the flow \(\Phi\). At a strip of width \(w\) and lifted angle \(\theta\), let \(u\) be the state just before the strip and translate that strip to
\[
 \{x:u-w\le n(\theta)\cdot x\le u\}.
\]
The current uncovered set is already contained in \(n(\theta)\cdot x\le u\), so after the strip it lies below the strict cut \(n(\theta)\cdot x<u-w\). Set the new state to \(u-w\). If it is at most \(-1\), the disk has been covered, including its boundary. The uncovered sets are convex: each is the preceding residual intersected with a strict half-plane.

**Average over phases.** For contradiction assume no phase succeeds at the scalar stopping test. Write \(c_s(t)\) for the right-continuous state at angle \(s+t\), \(0\le t\le\pi\). It is strictly above \(-1\). Let \(W=\sum_i w_i\) and \(a=W/\pi>1\). The positive variation between strip angles is given exactly by \(g(c_s(t))\,dt\). Each strip is in the first \(t\) radians with probability \(t/\pi\), including repeated directions by linearity. Averaging the integrated flow-and-jump equation therefore gives the absolutely continuous function
\[
 m(t)=\mathbb E_s c_s(t)=1-at+\int_0^t\mathbb E_s g(c_s(v))\,dv.
\]
All states are bounded and are piecewise continuous functions of the phase and elapsed angle, so the averaging and Fubini step are valid. The function \(g\) is concave on \([-1,1]\), hence \(m'(t)\le g(m(t))-a\) almost everywhere. Since \(m(0)=1\), \(m(\pi)>-1\), and \(a-g>0\), the chain rule applied to \(x\mapsto\int_x^1 (a-g(y))^{-1}dy\) gives
\[
 \pi\le\int_{m(\pi)}^1\frac{dc}{a-\sqrt{1-c^2}}
 <\int_{-1}^1\frac{dc}{a-\sqrt{1-c^2}}.
\]
For \(a=\sec\psi>1\) the last integral is
\[
 a\,\frac{4}{\sqrt{a^2-1}}\arctan\sqrt{\frac{a+1}{a-1}}-\pi
 =\frac{2(\pi-\psi)}{\sin\psi}-\pi.
\]
For example, put \(c=\cos\theta\), then use \(z=\tan((\theta-\pi/2)/2)\). The integral is strictly decreasing in \(a>1\); it equals \(\pi\) at the unique \(\psi\in(0,\pi/2)\) specified above. Thus the displayed strict inequality is impossible when \(W\ge C_*\). This proves the theorem, including its finite equality endpoint. The sweep order changes only when the starting direction passes through an input direction. Thus a finite search over the cyclic orders finds a successful choice; after the final strip the unused flow only increases the state.

A countable family of total width strictly larger than \(RC_*\) has a sufficient finite subfamily. For an exact comparison, at \(a=1+2/\pi\) the full integral is strictly less than \(2/(a-1)=\pi\), so \(C_*<\pi+2<4\sqrt2\). The known lower bound \(\pi\) can be seen directly. A regular centered \(2n\)-gon inscribed in \(B\) is the zonogon \(\sum_{i=1}^n[-v_i,v_i]\), where \(2v_i\) are the directed edges in one half of its boundary. Indeed the support vertex of this sum changes by precisely \(2v_i\) or \(-2v_i\) each time a rotating support normal passes a perpendicular to \(v_i\), giving exactly the polygon's edges. Take strips normal to \(v_i\), with widths \(w_i<2\|v_i\|\). For arbitrary translated centers \(b_i\) along the unit normals \(u_i=v_i/\|v_i\|\), maximize
\[
 \left\|\sum_i\sigma_i v_i\right\|^2-2\sum_i\sigma_i\|v_i\|b_i
 \quad\text{over }\sigma_i\in\{-1,1\}.
\]
Flipping \(\sigma_i\) shows that \(x=\sum_i\sigma_i v_i\) satisfies \(\sigma_i(u_i\cdot x-b_i)\ge\|v_i\|>w_i/2\) for every \(i\). Thus \(x\) remains uncovered. Since the sum \(2\sum_i\|v_i\|\) is half the polygon perimeter and tends to \(\pi\), we have \(\pi\le C_2\le C_*\). In particular the \(C_2=\pi\) question remains open here.

## References

1. H. Groemer, [On coverings of convex sets by translates of slabs](https://doi.org/10.1090/S0002-9939-1981-0609663-7), *Proc. Amer. Math. Soc.* **82** (1981), 261–266.
2. E. Makai Jr. and J. Pach, [Controlling function classes and covering Euclidean space](https://www.renyi.hu/~pach/publications/1_25.html), *Studia Sci. Math. Hungar.* **18** (1983), 435–459.
3. H. Groemer, [Some remarks on translative coverings of convex domains by strips](https://doi.org/10.4153/CMB-1984-033-9), *Canad. Math. Bull.* **27** (1984), 233–237.
4. M. V. Smurov and A. V. Spivak, [Coverings by strips](https://kvant.mccme.ru/pdf/1998/04/17.pdf) (in Russian), *Kvant* (1998), no. 4, 17–22; no. 5, 6–12.
5. A. V. Doledenok and A. N. Doledenok, [Covering by strips](https://old.mccme.ru/free-books/matpros/pdf/mp-24.pdf#page=96) (in Russian), *Mat. Prosveshchenie*, Ser. 3, **24** (2019), 75–100, §6.
6. A. Kupavskii and J. Pach, [Non-dissective coverings by planks](https://doi.org/10.4230/LIPIcs.SoCG.2026.67), *SoCG 2026*, LIPIcs **367**, 67:1–67:11.

## AI Usage

This note is part of OpenSmallProblems. OpenAI's Dot developed the cap-flow and phase-averaging argument and helped check and draft the proof. Alexey Kravatskiy directs and curates the project.
