# Two shortest routes prevent a collapse

A proof of the following statement. **Status: a proof on paper, not refereed by a person. Lemmas 1, 4, 5, 6 and Propositions 3 and 7 are proved
in Lean. Lemma 2 and the end of the proof are not.**

Lean combines the propositions in `similar_or_focus` (`Geometry/Focus.lean`), for all closed $X$ and $Y$ and without curvature: if
$\mathcal F(X)\subseteq\mathcal F(Y)$ and the spaces are not similar, then on some open set $U\ne\varnothing$ of places of $X$ either $|M(x)|\le1$ for all
$x\in U$, or Proposition 7 holds for the short geodesics in $U$. What remains is a statement about $X$ alone.

**Theorem.** Let $X,Y$ be closed connected Riemannian manifolds of the same dimension $D\ge2$, and let
$\mathcal F(X)\subseteq\mathcal F(Y)$. Then $X$ and $Y$ are similar, or $X$ is a round sphere.

This is Theorem 1.2 of the geometry paper, which proves it in Section 10 with its Lemma 7.2 in place of most of the proof of Lemma 6 below. There is no assumption on the curvature of $Y$. Theorem 1.1 follows in dimension at least two: if $\mathcal F(X)=\mathcal F(Y)$ and
the spaces are not similar, both are round spheres, and these are similar. The proof starts from
[Proposition 9.1](CURVATURE.md) of the paper, which is proved in Lean: we may assume that $X$ has constant curvature $k\in\{-1,0,1\}$. It uses
no covering of the space of events, no quadric and no group $O(2,d+1)$.

For $x,w\in X$ let $D(x,w)$ be the set of initial directions at $x$ of the shortest paths to $w$, and $M(x)=\{w:|D(x,w)|\ge2\}$.

## 1. Cut points in constant curvature

**Lemma 1.** If $|M(x)|\le1$, then $M(x)=\{w\}$ for some $w$, and all geodesics from $x$ are shortest paths up to the
length $d(x,w)$, where they end at $w$. This is proved in Lean (`exists_antipode` in `Geometry/Cut.lean`), in the form
$d(x,y)+d(y,w)=d(x,w)$ for all $y$.

*Proof.* The map from $y\in X\setminus M(x)$ to the initial vector of the shortest path, of length $d(x,y)$, is continuous and
injective, and $M(x)$ is closed because it has at most one point, so the image is open, by the invariance of domain. If $M(x)=\varnothing$, the image is also
compact, which is impossible. So $M(x)=\{w\}$. As the image is open, each shortest path from $x$ to a point other
than $w$ can be extended. The extensions have a largest length, by compactness, and there they end at $w$. $\square$

If also the curvature is constant, then $X$ is a round sphere. The end point at the length $L=d(x,w)$ does not depend on the
direction, so its derivative $S_k(L)$ in the direction vanishes, where $S_k=\sin,\mathrm{id},\sinh$ for $k=1,0,-1$. So $k=1$ and
$L$ is a multiple of $\pi$. A shortest path is not longer than $\pi$, so $L=\pi$, and the metric in polar coordinates at $x$ is that of the sphere.

**Lemma 2.** Let $X$ have constant curvature and not be a round sphere. For a unit vector $\sigma$ at $x$ let $r(\sigma)$ be the largest
length up to which the geodesic is a shortest path. Its end point is in $M(x)$, and $r(\sigma)\le\pi/2$ if $k=1$.

*Proof.* Let $k=1$, so $X=S^D/\Gamma$ with $\Gamma\ne1$ finite and acting freely. The sum of an orbit is a fixed vector, so it is
$0$. So for $a,b\in S^D$ some $\gamma b$ has $\langle a,\gamma b\rangle\ge0$, and all distances in $X$ are at most $\pi/2$. For every $k$, then, the end point is not
conjugate to $x$. If there was only one shortest path to it, the shortest paths to points a little further on the geodesic would
converge to it, and they would be continuations of it because the exponential map is injective near $r(\sigma)\sigma$. $\square$

## 2. A collapse and its probes

Suppose that $X$ and $Y$ are not similar. Take a countable dense set of samples, no two of them lightlike related, and maps
$\phi_n:\mathbb R\times X\to\mathbb R\times Y$ that preserve the strict and spacelike relations of any two samples for large $n$. Over every open set of places
there are, after passing to a subsequence and translating the time in $Y$, an open connected set $O$ of events and an open
embedding $\Psi$ of $O$ into a plane wave $W$ that preserves and reflects the strict order, and so also the causal order and light, such that $\phi_n(e)=\chi_n(P_n)$ with $P_n\to\Psi(e)$ for samples
$e\in O$. This is proved in Lean (`similar_or_collapses`), with limits along an ultrafilter; a diagonal sequence gives
ordinary limits. One set $O$ is enough for the proof. Here $\chi_n(u,v,\zeta)$ has the time $\frac12(\mu_nu+\nu_nv)$, and the place has the
coordinates $\frac12(\nu_nv-\mu_nu)$ along a geodesic $\gamma_n$ of $Y$ and $a_n\zeta$ across, where $\gamma_n\to\gamma$, with $a_n^2=\mu_n\nu_n$, $\mu_n\le\nu_n$, $\mu_n\to0$ and $\nu_n\to\nu_0\ge0$.
So $\chi_n(P)\to\hat\gamma(v)=(\frac12\nu_0v,\gamma(\frac12\nu_0v))$, an event on one light ray, or one fixed event $c$ if $\nu_0=0$. Nothing is assumed about $\mu_n/\nu_n$.

Let $y$ be any event of $\mathbb R\times X$. Let $q_1,q_2,\ldots$ be the samples in $O$, and let $p_j\to y$ be samples such that $p_j$ has the strict and spacelike relations of $y$ to
$q_1,\ldots,q_j$. Let $y_n=\phi_n(p_j)$, where $j$ grows so slowly with $n$ that $\phi_n$ preserves these relations. Then for each $e\in O$, but not uniformly in $e$ (`exists_images` in Lean),
$$e\prec y\ \Rightarrow\ \chi_n(\Psi(e))\prec y_n\ \text{for large }n,\qquad e,y\text{ spacelike}\ \Rightarrow\ \chi_n(\Psi(e)),y_n\text{ spacelike for large }n.\tag{1}$$
For the first statement put a sample strictly between $e$ and $y$, for the second put $e$ between two samples that are spacelike
to $y$. The same holds for events after $y$. So $y$ need not be a sample. Some events of $O$ are spacelike to $y$ in all cases below, so $y_n$ is bounded, and $y_n\to y_*$ along an ultrafilter.

## 3. Collapse to a ray

Let $\nu_0>0$, $z=(t,x)\in O$ and $v_0=v(\Psi(z))$. Let $\sigma_0$ be the direction at $x$ of the light ray that $\Psi$ maps to the line through
$\Psi(z)$ on which only $u$ changes.

**Proposition 3.** $\sigma_0\in D(x,w)$ for all $w\in M(x)$. Hence $|M(x)|\le1$.

*Proof of the second statement.* If $w,w'\in M(x)$ and $d(x,w)<d(x,w')$, then $w$ is an interior point of a shortest path from $x$, so $w\notin M(x)$. If the
distances are equal, then $w=w'$.

*Proof of the first statement.* Let $y=(t+d(x,w),w)$. By (1), $\hat\gamma(v(\Psi(e)))\le y_*$ if $e\le y$, and $\hat\gamma(v(\Psi(e)))\prec y_*$ does not hold if $e$ is a limit of events
that are spacelike to $y$. So $\hat\gamma(v_0)$ and $y_*$ are lightlike related or equal.

*Case B: $\hat\gamma(v)\prec y_*$ for all $v<v_0$.* Then every $e\in O$ near $z$ with $v(\Psi(e))<v_0$ satisfies $e\le y$. By closure this
holds for the events on the ray in the direction $\sigma_0$. If $(t+s,x_s)$ is one of them, then $s=d(x,x_s)$ and
$d(x_s,w)\le d(x,w)-s$. So this ray is on a shortest path to $w$.

*Case A: $\hat\gamma(v_-)$ and $y_*$ are lightlike related for some $v_-<v_0$.* Suppose $\sigma_0\notin D(x,w)$, and let
$\sigma_1\neq\sigma_2$ be in $D(x,w)$. The events $r_i(s)=(t+s,\sigma_i(s))$ satisfy $r_i(s)\le y$ and are limits of events spacelike to $y$. The points
$P_i=\Psi(r_i(s))$ have $v(P_i)>v_0$, since they are not on the line of $\sigma_0$. In
$\hat\gamma(v_-)\le\hat\gamma(v_0)\le\hat\gamma(v(P_i))\le y_*$ the first and the last event are lightlike related, so all are on one light ray. So the place $x_0$ of $\hat\gamma(v_0)$ is an interior point of a shortest path from
the place of $\hat\gamma(v_-)$ along $\gamma$ to the place $w_*$ of $y_*$, and $w_*\ne x_0$. By Lemma 4 below, $L_n=d_Y(\cdot,w_n)$ is $C^2$ near $x_0$ with uniform bounds, where $w_n\to w_*$ is the place of $y_n$. Its
derivative along the axis tends to $-1$.

Let $\psi_i(\zeta)$ be the largest $u$ for which $(u,v_0,\zeta)\le P_i$. Then $\psi_i(\zeta_0)=u_0$ at $\Psi(z)=(u_0,v_0,\zeta_0)$, and the
derivatives of $\psi_1$ and $\psi_2$ at $\zeta_0$ differ, since they determine the directions of the light rays from $\Psi(z)$ to $P_1$ and $P_2$. Choose $H$ with $(d\psi_1-d\psi_2)(H)=c>0$, and for small $\rho>0$ let $h=\rho H$, $\delta=\rho^2$. By (1), for large $n$ the events
$\chi_n(\psi_1(\zeta_0+h)-\delta,v_0,\zeta_0+h)$ and $\chi_n(\psi_2(\zeta_0-h)-\delta,v_0,\zeta_0-h)$ are before $y_n$, and $\chi_n(u_0+\delta,v_0,\zeta_0)$ is not, since
its preimage under $\Psi$ is on the ray in the direction $\sigma_0$, so it is spacelike to $y$. Let $B=\psi_1(\zeta_0+h)+\psi_2(\zeta_0-h)-2u_0-4\delta$. The second difference of the time is $\frac12\mu_nB$, that of the coordinate along the axis is
$-\frac12\mu_nB$, and that of the coordinate across is $0$. The three comparisons and Taylor's formula for $L_n$ give
$$\tfrac12(1-\partial_sL_n)\,\mu_nB\le C\bigl(a_n^2\rho^2+\mu_n^2\rho^2\bigr).$$
We divide by $\mu_n$ and let $n\to\infty$. Then $c\rho-O(\rho^2)\le C\nu_0\rho^2$, which is false for small $\rho$. $\square$

**Lemma 4.** Let $x$ be an interior point of a shortest path in $Y$ from $a$ to $w$. Then $d^2$ is $C^2$ near $(x,w)$.
This is proved in Lean (`smoothDist_of_between` in `Geometry/Noncut.lean`), by the following argument.

*Proof.* This is true if $x,w$ are close (`Geometry/Distance.lean`), and then the mixed second
derivative of $d^2$ is not degenerate. We may take $a$ close to $x$. Let $y$ be the point that divides the path from $x$ to $w$ in the ratio $\sigma:1-\sigma$, let $x,y$ be close, and
let $d^2$ be $C^2$ near $(y,w)$. Near $(x,w)$
$$d(x',w')^2=\min_\eta\Bigl(\tfrac1\sigma d(x',\eta)^2+\tfrac1{1-\sigma}d(\eta,w')^2\Bigr),$$
and the minimum is attained near $y$, because the shortest path from $x$ to $w$ is unique. The second derivative in $\eta$ is
$\ge0$ at $y$. Let $\dot\eta$ be in its kernel. We add $a$: the sum $\frac1\alpha d(a,x')^2+\frac1\beta d(x',\eta)^2+\frac1\gamma d(\eta,w)^2$, with weights in the ratio of the
lengths, is minimal at $(x,y)$. Its second derivative is $\ge0$ and vanishes at $(0,\dot\eta)$. So $(0,\dot\eta)$ is in the kernel, and the
mixed second derivative of $d^2$ at $(x,y)$ vanishes on $\dot\eta$. Hence $\dot\eta=0$. By the implicit function theorem the minimum is attained at a
$C^1$ function $\eta(x',w')$, and the derivative of the minimum is $C^1$. Induction along the path. $\square$

## 4. Collapse to a point

Let $\nu_0=0$. Then $W$ is Minkowski space, with the coordinates $(u,v,\zeta)\in\mathbb R\times\mathbb R\times\mathbb R^{D-1}$ and the interval $uv-|\zeta|^2$.

**Lemma 5.** Let $z=(t,x)\in O$, $w\in M(x)$ and $y=(t+d(x,w),w)$. Then no subsequence of $y_n$ has bounded coordinates.

*Proof.* Otherwise let $Q\in W$ be a limit. Let $r_1,r_2\in O$ be events at a small time $t+s$ on two shortest paths from $x$ to $w$. By (1)
and closure $\Psi(z)\le\Psi(r_i)\le Q$, and $\Psi(z)\prec Q$ does not hold. So $\Psi(r_1),\Psi(r_2)$ are on the light ray from $\Psi(z)$ to $Q$, and they are causally
related. But $r_1$ and $r_2$ are spacelike. $\square$

**Lemma 6.** Let $y$ be as in Lemma 5, and let $m\ne z$ be an event of $O$ on a shortest light ray from $z$ to $y$, before $y$. Let $n=\Psi(m)-\Psi(z)$, a null vector.
If $e\in O$ and $\Psi(e)$ is strictly on the past side of the null hyperplane through $\Psi(m)$ that contains $n$, then $e\le y$.

Lemmas 5 and 6 are proved in Lean (`Probe.not_tendsto` and `Probe.exists_halfSpace` in `Geometry/Probe.lean`).

*Proof.* Choose $P_n\to\Psi(m)$ with $\chi_n(P_n)\le y_n$, by (1) for events before $m$. On a causal path from $\chi_n(P_n)$ to $y_n$ let $b_n$ be the event after the time $\sqrt{\nu_n}$, or
$y_n$ if this comes earlier. Then $b_n$ converges to the event to which $O$ collapses, and so it has coordinates $(U_n,V_n,\omega_n)$. They are unbounded along every subsequence,
because bounded coordinates give time differences $O(\nu_n)$, and by Lemma 5. As $\chi_n(P_n)\le b_n$, we have $|\omega_n|^2\le C(1+|U_n|)(1+|V_n|)$. So $L_n=1+|U_n|+|V_n|\to\infty$, and
$\nu_n|\omega_n|^2/L_n\le C\nu_n(1+|V_n|)\to0$.

Let $S_n(A)$ be the squared time difference between $\chi_n(A)$ and $b_n$ minus the squared distance, divided by $a_n^2$. By these estimates the
derivative of $S_n/L_n$ is $(-V_n,-U_n,2\omega_n)/L_n+o(1)$, uniformly on bounded sets. For a subsequence it converges to a constant linear function $f$, and $f\ne0$ because
$(|U_n|+|V_n|)/L_n\to1$. So $S_n(A)/L_n-S_n(A')/L_n\to f(A-A')$, uniformly on bounded sets.

There is also a sequence $R_n\to\Psi(m)$ such that $\chi_n(R_n)$ is not before $y_n$, and so not before $b_n$, because $m$ is a limit of events that are spacelike to $y$. Further, no fixed
$\chi_n(A)$ is after $b_n$ for infinitely many $n$, since then $b_n$ would be between events with bounded coordinates. So $S_n(P_n)\ge0$ and $S_n(R_n)<0$, and we get
$$f(A-\Psi(m))>0\ \Rightarrow\ \chi_n(A)\le b_n\ \text{for large }n,\qquad f(A-\Psi(m))<0\ \Rightarrow\ \chi_n(A)\not\le b_n\ \text{for large }n.$$
If $A\prec\Psi(m)$, then $\chi_n(A)\prec\chi_n(P_n)\le b_n$, so $f(A-\Psi(m))\ge0$. So $f\ge0$ on past vectors, and $f(n)\le0$. If $f(n)<0$, then $f(\Psi(z')-\Psi(m))>0$ for some $z'$ near $z$ that is spacelike
to $y$, so $\chi_n(\Psi(z'))\le b_n\le y_n$, which contradicts (1). So $f(n)=0$. A linear function $f\ne0$ that is $\ge0$
on past vectors and vanishes at the null vector $n$ has as its kernel the null hyperplane that contains $n$. If $f(\Psi(e)-\Psi(m))>0$, then $\chi_n(\Psi(e))\le y_n$ for large $n$, so $e$ is not
spacelike to $y$. If $y\le e$, then $m\le e$, which contradicts the sign of $f$. So $e\le y$. $\square$

The same is true with past and future exchanged.

**Proposition 7.** Let $G$ be a geodesic of $X$ with unit speed, $a,b>0$ and $\epsilon>0$ such that the null segment from $z=(t,G(0))$ to $z_2=(t+\epsilon,G(\epsilon))$ is in
$O$. Let $G$ be a shortest path on $[0,a]$ and on $[-b,\epsilon]$, let $w=G(a)\in M(G(0))$ and $w'=G(-b)\in M(G(\epsilon))$. Then for $0<r<\epsilon$ the function $d(\cdot,w)+d(\cdot,w')$ has a local maximum
at $G(r)$. This is proved in Lean (`eventually_dist_add_le` in `Geometry/LocalMax.lean`).

*Proof.* We have $\epsilon<a$: if $a<\epsilon$, then $G(a)$ is an interior point of the shortest path from $G(0)$ to $G(\epsilon)$, and if $a=\epsilon$, then $G(0)$ is an
interior point of the one from $G(-b)$ to $G(\epsilon)$. In both cases $G(a)\notin M(G(0))$. Let $y=(t+a,w)$, $y'=(t-b,w')$ and $m=(t+r,G(r))$. We apply Lemma 6 to $z,m,y$, and its reverse to $z_2,m,y'$. The points
$\Psi(z),\Psi(m),\Psi(z_2)$ are lightlike related in pairs, so they are on one null line, and both statements are about the same hyperplane. So $e\le y$ or
$e\ge y'$ for a dense set of $e\in O$, and hence for all $e\in O$. If $d(p,w)+d(p,w')>a+b$ for some $p$ close to $G(r)$, there is a time $t'$ close to $t+r$ with
$t+a-d(p,w)<t'<t-b+d(p,w')$, and the event $(t',p)$ is neither before $y$ nor after $y'$. $\square$

*End of the proof.* Suppose that $X$ is not a round sphere. Then by Lemma 1 and Proposition 3 $\nu_0=0$. Take any $z\in O$, any geodesic $G$ through its place and an $\epsilon>0$ that is so small that the
light ray from $z$ of length $\epsilon$ is in $O$ and all geodesics of length $\epsilon$ are shortest paths. Let $a$ be the largest length up to which $G$ is a shortest path from $G(0)$, and $b+\epsilon$ the same from
$G(\epsilon)$ in the opposite direction. By Lemma 2 these are as in Proposition 7, and if $k=1$, then $a\le\pi/2$ and $b+\epsilon\le\pi/2$. By Lemma 4 both distances are $C^2$ near $G(r)$. For $p$ at the distance $h$ from $G(r)$ in a direction across $G$
$$d(p,w)+d(p,w')=a+b+\tfrac{h^2}2\bigl(\mathrm{ct}_k(a-r)+\mathrm{ct}_k(b+r)\bigr)+o(h^2),$$
where $\mathrm{ct}_k(s)=\cot s,1/s,\coth s$ for $k=1,0,-1$. If $k\le0$, the coefficient is positive. If $k=1$, it is positive because $a+b<\pi$. This contradicts Proposition 7. $\square$

For the round sphere $a+b=2\pi-\epsilon$, and the coefficient is negative, as it must be, since a round sphere does collapse.

## 5. A metric proof of the rest

What remains is a statement about $X$ alone. Let $X$ have constant curvature $k$, and suppose that one of the two alternatives of `similar_or_focus` holds:
$|M(x)|\le1$ for some $x$, or Proposition 7 holds for the short geodesics in an open set $U\ne\varnothing$. Then $X$ is a round sphere. **Status: a proof on paper, checked by one AI referee and meant for Lean. All steps up to the last one, the isometry with the sphere, are proved in Lean (`Geometry/Cosines.lean`, `TwoRays.lean`, `Distant.lean`, `Polar.lean`, `Meet.lean`, `Poles.lean`).** It
uses the curvature only for the law of cosines in small balls. It needs no covering, no Lemma 2, and no second derivative of a long distance.

Let $S''=-kS$, $S(0)=0$, $S'(0)=1$, $C=S'$ and $m(t)=\int_0^tS$. So $C=1-km$ and $S^2=2m-km^2$. Write $\varpi=\pi/\sqrt k$ if $k>0$. A *ray* is a path of unit
speed that is a shortest path, and a *geodesic* is a path that is a ray on short intervals.

**(L) The law of cosines.** There is $r_0>0$ such that for each ball $B$ of radius $r_0$, each $w\in B$ and each ray $\gamma$ in $B$ there are $\alpha,\beta$ with
$m(d(w,\gamma(t)))=\alpha C(t)+\beta S(t)+m(t)$.

*Proof.* Let $\rho=d(w,\cdot)$ and $f=m(\rho)$, so $|\nabla f|^2=2f-kf^2$. Let $B=\operatorname{Hess}f-(1-kf)g$. Two derivatives of the equation give, along a ray $T$ from $w$,
$S\,\nabla_TB=-C\,B-B^2$, so $A=S\,B$ satisfies $\nabla_TA=-(B/S)\,A$. Since $f$ is smooth at $w$, where $\operatorname{Hess}f=g$, the factor $B/S$ is bounded, and $A\to0$ at $w$. So $A=0$ by Gronwall's inequality. So $\operatorname{Hess}f=(1-kf)g$, and $f\circ\gamma$ satisfies $h''=1-kh$. $\square$

**(A) Two geodesics from one point.** Let $G,G'$ start at $x$ and let $d(G(s),G'(s))<r_0/4$ for $s\le T$. Then for $s,t\ge0$ with $\min(s,t)\le T$ and $|s-t|\le r_0/4$ and with $\delta=\langle\dot G(0),\dot G'(0)\rangle$
$$m(d(G(s),G'(t)))=m(s)+m(t)-k\,m(s)m(t)-\delta\,S(s)S(t).$$
*Proof.* By (L) the difference of both sides satisfies $h''=-kh$ in $s$ and in $t$, close to the diagonal. It vanishes for $s=0$ and for $t=0$, so on a small square it is a multiple of $S(s)S(t)$, and it is zero for the right $\delta$.
It is then zero on a chain of overlapping squares along the diagonal. The derivative at $t=0$ for a small $s$ shows that $\delta$ is the scalar product. $\square$

For $s=t$ the right side is $(1-\delta)S(t)^2$. So if $\delta$ is close to $1$, the geodesics stay close, up to any fixed $T$.

**(L\*) The law for distant points.** Let $w\ne p$, and let some ray from $w$ to $p$ extend beyond $p$. Then (L) holds for $w$ and all rays $\gamma$ in a neighborhood of $p$.
*Proof.* Let $G$ be the extended ray. The rays $G_i$ from $w$ to $\gamma(t_i)$, $i=1,2,3$, are close to $G$, because the shortest path from $w$ to $p$ is unique. By (A) $m(d(G(s),\gamma(t_i)))=m(s)+C(s)\,m(d(w,\gamma(t_i)))-\delta_i'S(s)$ for $s$ close to $d(w,p)$. By (L)
the left sides for the three $i$ satisfy a linear relation for each $s$. The coefficient of $C(s)$ gives the same relation for $m(d(w,\gamma(t_i)))$. $\square$

**(M) Sums of two distances.** Let $G$ be a geodesic through $p=G(0)$ that is a ray on $[0,A]$, on $[-B,0]$ and on slightly longer intervals on the other side of $p$. If $d(\cdot,G(A))+d(\cdot,G(-B))$ has a local maximum at $p$, and $S(A),S(B)>0$, then $k>0$ and $A+B\ge\varpi$.
*Proof.* Let $\gamma$ be a ray through $p=\gamma(0)$, not along $G$, and let $d_1,d_2$ be the two distances of $\gamma(t)$. By (L\*) $m(d_1)=m(A)C(t)-\delta S(A)S(t)+m(t)$ and $m(d_2)=m(B)C(t)+\delta S(B)S(t)+m(t)$ with $\delta=\langle\dot\gamma(0),\dot G(0)\rangle$, so $|\delta|<1$: for a small $c>0$
$d_1(t)\le A-c+d(\gamma(t),G(c))$ with equality for $t=0$, both sides are differentiable, and the right side is given by (A). The same is true for $d_2$ with $G(-c)$. Let $d_1=A+x$,
so $d_2\le B-x$. With the addition formulas $S(B)m(d_1)+S(A)m(d_2)$ gives $S(A+B)\,m(t)\le S(A+B)\,m(x)$. If $S(A+B)>0$, then $|t|\le|x|\le|t|$, which is false for $|\delta|<1$. $\square$

**(P) Let $k>0$.** All geodesics from $x$ are at one point at the time $\varpi$. By (A) with $\delta$ close to $1$ this is true for two geodesics with close directions, since $S(\varpi)=0$, and the directions are connected. So no ray is longer than $\varpi$: there would be two shortest paths to an interior point.

**(C) Cut points.** If $a$ is the largest length up to which $G$ is a ray from $x$, then $G(a)\in M(x)$. Otherwise the rays from $x$ to $G(a+\tau)$, of length $\ell<a+\tau$, are close to $G$ for small $\tau$, and (A) gives
$0=m(a+\tau-\ell)+(1-\delta)S(a+\tau)S(\ell)>0$ if $a<\varpi$. If $a=\varpi$, use (P).

**The first alternative.** Let $|M(x)|\le1$. By Lemma 1 there is $w$ with $d(x,y)+d(y,w)=L$ for all $y$. By (M) for a point halfway between $x$ and $w$ $k>0$ and $L\ge\varpi$, so $L=\varpi$.

**The second alternative.** Let $G$ be a ray from $x_0\in U$, let $a$ be the largest length from $G(0)$, and $b+\epsilon$ the largest length backwards from $G(\epsilon)$, where $\epsilon$ is so small that $G$ is a ray on $[-2\epsilon,2\epsilon]$. By (C) Proposition 7 applies, and by (M) $k>0$ and $a+b\ge\varpi$. Suppose that $a<\varpi$. There is another ray $G'$ from $x_0$ to $w=G(a)$. By (P) for $w$
the geodesics $G$ and $G'$ meet at $q=G(a-\varpi)=G'(a-\varpi)$. As $\varpi-a\le b$, $G$ is a ray from $q$ to $G(\epsilon)$. But there are two shortest paths from $q$ to $x_0$, along $G$ and along $G'$, so no ray from $q$ extends beyond $x_0$. This is a contradiction, so $a=\varpi$ for all rays from $x_0$, and
$d(x_0,y)+d(y,w)=\varpi$ for all $y$, with one point $w$ by (P).

**The sphere.** In both cases $k>0$ and all geodesics from some $x$ are rays up to the length $\varpi$, where they meet in one point $w$. Let $k=1$, and let $\Phi:X\to S^D$ send the point at the distance $s$ in the direction $\sigma$ to the point with polar coordinates $s,\sigma$. It is a homeomorphism. By (A) it preserves the distance
of points that are close to each other and to a point $y\ne x,w$, and it preserves the distances from $x$ and from $w$. So $\Phi$ and $\Phi^{-1}$ preserve the lengths of paths, and $\Phi$ is an isometry.
