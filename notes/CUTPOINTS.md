# Two shortest routes prevent a collapse

A plan for a second proof of Theorem 3.2 of the geometry paper (two spaces of constant curvature), without covering
spaces, the quadric or the group $O(2,d+1)$. **Status: a proof sketch. It has not been reviewed, and nothing in it is
proved in Lean unless stated.** Together with [Theorem 1.2](CURVATURE.md), which is proved in Lean, it would give Theorem 1.1.

Let $X,Y$ be closed Riemannian manifolds of the same dimension $D\ge2$. For $x,w\in X$ let $D(x,w)$ be the set of
initial directions at $x$ of the shortest paths to $w$, and $M(x)=\{w:|D(x,w)|\ge2\}$.

## 1. What has to be shown

**Lemma 1.** If $|M(x)|\le1$, then $M(x)=\{w\}$ for some $w$, and all geodesics from $x$ are shortest paths up to the
length $d(x,w)$, where they end at $w$.

*Proof.* The map $y\mapsto$ (direction at $x$, distance) from $X\setminus M(x)$ to $T_xX$ is continuous and injective, so
its image is open, by the invariance of domain. If $M(x)=\varnothing$, the image is also compact, which is impossible. So
$M(x)=\{w\}$. As the image is open, each shortest path from $x$ to a point other than $w$ can be extended. $\square$

If also the curvature of $X$ is constant, then $X$ is a round sphere: on $X\setminus\{w\}$ the metric in polar
coordinates at $x$ is that of the model space. If the curvature is not positive, a
geodesic through $w$ gives a contradiction. The function $\cosh d(x,\cdot)$, or $d(x,\cdot)^2$, is convex on nearby geodesics
that avoid $w$, but has a concave corner at $w$.

So for Theorem 3.2 it is enough to find one $x$ with $|M(x)|\le1$, if the spaces are not similar.

## 2. The samples

The set $R=\{(x,w):w\in M(x)\}$ has a countable dense subset $\{(x_i,w_i)\}$. We put into the
countable dense set $E$ of samples, for each $i$, the events $(t,w_i)$ for a dense set of times $t$. The times can be chosen so
that no two samples are lightlike related. Suppose that $X$ and $Y$ are not similar. Then in every open
set of events there is an open set $O$ with an embedding $\Psi$ into a plane wave $W$, and for samples $e\in O$ we have
$\phi_n(e)=\chi_n(P_n)$ with $P_n\to\Psi(e)$. This is proved in Lean (`exists_embedding`), so far for a set $E$ that is
chosen in the proof. Here $\chi_n(u,v,\zeta)$ has the time $\frac12(\mu_nu+\nu_nv)$, and the place has the coordinates
$\frac12(\nu_nv-\mu_nu)$ along a geodesic $\gamma$ of $Y$ and $a_n\zeta$ across, with $a_n^2=\mu_n\nu_n$, $\mu_n\le\nu_n$, $\mu_n\to0$ and
$\nu_n\to\nu_0\ge0$. So $\chi_n(P)\to\hat\gamma(v)$, an event on one light ray, or a fixed event if $\nu_0=0$.

Let $z=(t,x)\in O$, $w\in M(x)$ and $y=(t+d(x,w),w)$, and let $y$ be a sample. Some samples of $O$ are spacelike to $y$, so
$\phi_n(y)$ is bounded, and $\phi_n(y)\to y_*$ along an ultrafilter. For $e\in O$:

* if $e\le y$, then $\hat\gamma(v(\Psi(e)))\le y_*$,
* if $e$ is a limit of events that are spacelike to $y$, then $\hat\gamma(v(\Psi(e)))\prec y_*$ does not hold.

Both follow by moving $e$ to a sample.

## 3. Collapse to a ray

Let $\nu_0>0$ and $v_0=v(\Psi(z))$. Let $\sigma_0$ be the direction at $x$ of the light ray that $\Psi$ maps to the line through
$\Psi(z)$ on which only $u$ changes.

**Proposition 2.** $\sigma_0\in D(x,w)$. This holds for every $Y$.

*Proof.* By Section 2 the events $\hat\gamma(v_0)$ and $y_*$ are lightlike related or equal.

*Case B: $\hat\gamma(v)\prec y_*$ for all $v<v_0$.* Then every $e\in O$ near $z$ with $v(\Psi(e))<v_0$ satisfies $e\le y$. By closure this
holds for the events on the ray in the direction $\sigma_0$. If $(t+s,x_s)$ is one of them, then $s=d(x,x_s)$ and
$d(x_s,w)\le d(x,w)-s$. So this ray is on a shortest path to $w$.

*Case A (if $w_*$ is close to $\gamma(v_0)$, this is also `exists_direction`): $\hat\gamma(v_1)$ and $y_*$ are lightlike related for some $v_1<v_0$.* Suppose $\sigma_0\notin D(x,w)$, and let
$\sigma_1\neq\sigma_2$ be in $D(x,w)$. The events $r_i(s)=(t+s,\sigma_i(s))$ are limits of events spacelike to $y$, and $r_i(s)\le y$. The points
$P_i=\Psi(r_i(s))$ have $v(P_i)>v_0$, since they are not on the line of $\sigma_0$. So $\gamma(v_0)$ is an interior point of a shortest path from
$\gamma(v_1)$ to the place $w_*$ of $y_*$. By Lemma 3 below, $d_Y^2$ is $C^2$ near $(\gamma(v_0),w_*)$. Hence, for places near $\gamma(v_0)$ and
$w_n$ near $w_*$,
$$d(x_+,w_n)+d(x_-,w_n)-2d(x_0,w_n)\ge\text{(first order term in }x_++x_--2x_0)-K\,(\text{size})^2 .$$
Let $\psi_i(\zeta)$ be the largest $u$ for which $(u,v_0,\zeta)\le P_i$. Then $\psi_i(\zeta_0)=u_0$ at $\Psi(z)=(u_0,v_0,\zeta_0)$, and the
gradients of $\psi_1$ and $\psi_2$ at $\zeta_0$ differ. Choose $h$ with $(d\psi_1-d\psi_2)(h)>0$. For $\delta>0$ and large $n$ the events
$\chi_n(\psi_1(\zeta_0+h)-\delta,v_0,\zeta_0+h)$ and $\chi_n(\psi_2(\zeta_0-h)-\delta,v_0,\zeta_0-h)$ are before $\phi_n(y)$, and $\chi_n(u_0+\delta,v_0,\zeta_0)$ is
not. The inequality for $d$ gives
$$\mu_n\bigl(\psi_1(\zeta_0+h)+\psi_2(\zeta_0-h)-2u_0-4\delta\bigr)(1-o(1))\le K'a_n^2|h|^2 ,$$
and $a_n^2=\mu_n\nu_n$. The left side is at least $\mu_n(c|h|-O(|h|^2)-4\delta)$ with $c>0$. This is false for small $h$ and $\delta$. $\square$

**Corollary.** If $\nu_0>0$ for some region, then $|M(x)|\le1$ for the places $x$ of its events. Indeed $\sigma_0$ depends continuously on $z$, and
$D$ has a closed graph, so $\sigma_0\in D(x,w)$ holds for every $w\in M(x)$, also if $(t+d(x,w),w)$ is not a sample. If $w,w'\in M(x)$ and
$d(x,w)<d(x,w')$, then $w$ is an interior point of a shortest path from $x$, so $w\notin M(x)$. If the distances are
equal, then $w=w'$.

**Lemma 3.** Let $x$ be an interior point of a shortest path in $Y$ from $a$ to $w$. Then $d^2$ is $C^2$ near $(x,w)$.
This is proved in Lean (`smoothDist_of_between` in `Geometry/Noncut.lean`), by the following argument.

*Proof.* This is true if $x,w$ are close (`Geometry/Distance.lean`), and then the mixed second
derivative of $d^2$ is not degenerate. Let $y$ be the point that divides the path from $x$ to $w$ in the ratio $\sigma:1-\sigma$, let $x,y$ be close, and
let $d^2$ be $C^2$ near $(y,w)$. Near $(x,w)$
$$d(x',w')^2=\min_\eta\Bigl(\tfrac1\sigma d(x',\eta)^2+\tfrac1{1-\sigma}d(\eta,w')^2\Bigr),$$
and the minimum is attained near $y$, because the shortest path from $x$ to $w$ is unique. The second derivative in $\eta$ is
$\ge0$ at $y$. Let $\dot\eta$ be in its kernel. We add $a$: the sum $\frac1\alpha d(a,x')^2+\frac1\beta d(x',\eta)^2+\frac1\gamma d(\eta,w)^2$, with weights in the ratio of the
lengths, is minimal at $(x,y)$. Its second derivative is $\ge0$ and vanishes at $(0,\dot\eta)$. So $(0,\dot\eta)$ is in the kernel, and the
mixed second derivative of $d^2$ at $(x,y)$ vanishes on $\dot\eta$. Hence $\dot\eta=0$. By the implicit function theorem the minimum is attained at a
$C^1$ function $\eta(x',w')$, and the derivative of the minimum is $C^1$. Induction along the path. $\square$

## 4. Collapse to a point

Let $\nu_0=0$ for all regions. Then $W$ is the Minkowski space, and $\Psi(O)$ is near a single event $c$ of $\mathbb R\times Y$ for large $n$. Let $f(e)=\lim\phi_n(e)$.
Suppose that $Y$ has constant curvature.

*(a) If $f(y)=c$*, then $D_n=d(\phi_n(y),c)\to0$, so $\phi_n(y)$ is in the chart near $c$. The limit of its past cones then has one
tangent hyperplane at $\Psi(z)$. This is proved in Lean (`exists_direction` in `Geometry/Direction.lean`), and contradicts the two directions, as in Case A.

*(b) If $Y$ is a round sphere*, then $d(\cdot,w)=\pi-d(\cdot,-w)$. So if $f(y)\neq c$ the past cone of $\phi_n(y)$ is close to $c$ a future cone. Its limit has
only one generator through each point except at a vertex, where all directions occur. So $D(x,w)$ contains all directions. This is so for all
$w\in M(x)$, and $|M(x)|\le1$.

*(c) If $Y$ is not a round sphere*, then $D(c,c')$ is finite for all $c'$, and near $c$ the function $d(\cdot,c'_n)$ is a minimum of finitely many $C^2$ functions. Let $e'$
be after $e\in O$ on a ray, and let $e''$ be further on the same ray, with only one shortest path from $e$ to each.
Suppose $f(e')\ne c$, so also $f(e'')\ne c$. In the limit, the past cones of $e'$ and $e''$ in $\Psi(O)$ are bounded by finitely many null hyperplanes. They are smooth at
$\Psi(e)$, so each is one null hyperplane that contains the image of the ray. There is only one such hyperplane, but the two cones are
different. So $f(e')=c$. This holds on the rays from $z$ up to $y$. For small $\epsilon>0$ the event
$(t+d(x,w)-\epsilon,w)$ is before an event of such a ray and after $(t-\epsilon,x)\in O$, so its image under $f$ is $c$. Now (a) applies to this event and
$(t-\epsilon,x)$.

## 5. Open

For $\nu_0=0$ and general $Y$ the argument is not complete. If it can be completed, then
$\mathcal F(X)\subseteq\mathcal F(Y)$ implies that $X$ and $Y$ are similar unless $X$ is a round sphere, for all closed $X,Y$ of the same dimension
$D\ge2$. The paper asks this for constant curvature in Section 12. What is missing is the case in which $c$ and $f(y)$ are
joined by infinitely many shortest paths in $Y$.
