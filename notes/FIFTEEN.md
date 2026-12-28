# Fifteen operations separate a circle from all Euclidean spaces

**Theorem.** With free placement and everything at rest, the
[15 operations in MINIMAL](MINIMAL.md#fifteen-operations-with-landing-orders)
have their indicated read values and final values on a circle and on a round
sphere of any radius. They cannot have those values in any Euclidean space.

There are nine orders of the landings consistent with the local register
comparisons and the three last values. All require the same three strict
inequalities. MINIMAL gives the circle placement, the three loops and a
reduction from any Euclidean dimension to the plane. It also shows that
**any two** inequalities are possible in the plane.

The idea is to add all three with weights that depend on the register
triangle and just one number from thread A. After that each thread can be
bounded separately. Two ranges have short analytic proofs. For the
remaining bounded region a [checker](../checks/fifteen.cpp) subdivides it
and proves an inequality on each entire box. This is a computer-assisted
proof. The case of the hyperbolic plane remains open.

## Normalize the register triangle

Normalize the plane as $\mathbb C$ with $y=0$, $z=1$ and $x=ue$,
$e=c+ih=\exp(i\theta)$, $0\le\theta\le\pi$. Write $s=\sin(\theta/2)$,
$q=\cos(\theta/2)$ and $v=|x-1|$. Coincident registers are impossible.
For $x=y$ use loop 2, and for $x=z$ use loop 1. For $y=z$ use loop 3
together with $By-Bz=0$, $Ax-Ay\le xy$ and $Dz-Dx\le 2Dy-xy$.
Indeed if $y=z$, one needs $2Az<0$.

Set $a=Ax-Ay$, $g=Dz-Dx$, $p=Az$, $d=Dy$, $\alpha=a/u$, so
$-1\le\alpha\le1$. The three strict inequalities are
$$
a+g>Cy+Cz,\qquad a+By-Bx>2(Cx+d),\qquad
a+g+By-Bz>2(p+d).
$$
In particular
$$
g-2d>-v \tag{1}
$$
by $a-2p\le v-1$ and $By-Bz\le1$.

## Combining the inequalities

Use weights $\lambda,\mu,\nu\ge0$ summing to one, in the displayed order.
Write $M=1-\mu>0$. Group the terms by thread, shifting the four
constant terms to avoid cancellation as $u$ approaches zero.
$$
\begin{aligned}
A_0&=(a-2\nu p+2\nu)/u,\\
B_0&=(\mu(By-Bx)+\nu(By-Bz)-\nu)/u,\\
C_0&=(\lambda(Cy+Cz-1)+2\mu Cx)/u,\\
D_0&=(M(g-1)-2(\mu+\nu)d)/u.
\end{aligned}
$$
We have $A_0+B_0+D_0-C_0>0$. It suffices to bound this sum above by
zero. The weights may depend on $u,\theta,\alpha$.

## Bounds at A

Write $\gamma=\nu/u$. If $\nu=0$ we have $A_0=\alpha$. For a unit
vector $N$ with $N\cdot(x-A)=Ax$, every complex $w$ with
$|w|\le2\nu$ and $|1-w|\le1$ gives
$$
a-2\nu p\le N\cdot(x-w). \tag{2}
$$
Indeed $w-A=w(1-A)-(1-w)A$. This works even if $x=A$.

* If $\nu\le c$ and $v+1-u\le2-2\nu$, then $A_0\le1$. For $u\ge2\nu$
  use $w=2\nu e$ in (2). For $u<2\nu$ the disk of radius $2\nu-u$ about
  $x$ lies in both disks for $w$. Use $w=x+(2\nu-u)N$.
* Use $w=2\nu(\nu+i\sqrt{1-\nu^2})$ in (2). Then
  $A_0\le2\gamma+\sqrt{1+4\gamma(\gamma-P)}$
  where $P=\nu c+h\sqrt{1-\nu^2}$.
* We can improve on interpolation between $A=y$ and $A=z$ by also
  keeping $\alpha$. Suppose $\alpha>0$ and take $0\le\phi\le\pi/2$
  with $\sin\phi\le\alpha$. Write $N'=\exp(i(\theta-\phi))$.
  Squaring $Ax=Ay+u\alpha$ gives
  $e\cdot A+\alpha|A|=u(1-\alpha^2)/2$.
  With $b=\cos\phi+\sqrt{\alpha^2-\sin^2\phi}$ we have
  $|bN'-e|=\alpha$. Hence $bN'\cdot A\le u(1-\alpha^2)/2$.
  For $b>0$ divide by $b$ and rationalize. When $b=0$ we have
  $\alpha=1$ and $A$ lies on the ray opposite $e$, giving the same
  bound. Since $p\ge\cos(\theta-\phi)-N'\cdot A$, we get
  $$
  A_0\le\alpha+\nu\left(\cos\phi-\sqrt{\alpha^2-\sin^2\phi}\right)
      +2\gamma(1-\cos(\theta-\phi)). \tag{3}
  $$
  This is convex as a function of $\alpha$ on $[\sin\phi,1]$ by
  concavity of the square root of $\alpha^2-\sin^2\phi$ there.

## Bounds at B and C

Projection onto the direction $(B-y)/By$ gives
$$
 B_0\le |\mu e+\gamma|-\gamma.
$$
If $B=y$ any unit vector gives the same bound. At C the triangle
inequality gives both $Cy+Cz\ge1$ and $Cy+Cz+2Cx\ge u+v$, so
$$
 C_0\ge\min(\lambda,\mu)(u+v-1)/u.
$$
We may decrease $\lambda$ in $C_0$ to any $\ell\in[0,\lambda]$. If
$\ell\ge\mu$ and $\ell>0$, set $j=-\mu+i\sqrt{\ell^2-\mu^2}$. Since
$|j|=|2\mu+j|=\ell$, writing
$2\mu x+j=2\mu(x-C)+j(1-C)+(2\mu+j)C$ gives a second bound
$$
 C_0\ge (|2\mu x+j|-\ell)/u
      =\frac{4\mu f}{\ell+\sqrt{\ell^2+4\mu u f}},\qquad
 f=\mu u+h\sqrt{\ell^2-\mu^2}-\mu c.
$$

## Bounds at D

Choose any $0\le m\le(\mu+\nu)/M$. For a unit complex number $w$
with $|e-w|\le 2m$ we have
$$
 |D-uw|\le Dx+2md,
$$
by writing $D-uw=(w/e)(D-ue)+(1-w/e)D$. Rotate $e$ toward 1 by
angle $2\arcsin\min(m,s)$ to get such a $w$. Thus
$$
 D_0\le M\frac{|1-uw|-1}u
       = M\frac{u-2P}{1+\sqrt{1+u(u-2P)}},
 \quad P=\cos(\theta-2\arcsin\min(m,s)).
$$

For the stronger bound $D_0\le -M$ it suffices to show
$g-2md\le1-u$. This holds for $m\ge1$ by the triangle inequality.
For $s\le m<1$, there are two sufficient tests.

1. If $(u+v-1)/u\le2m$, use $w=1$ above when $u\le1$. For $u\ge1$
   use $u\,Dz\le Dx+vd$ by Ptolemy or the triangle inequality
   applied to $x(D-1)=(D-x)+(x-1)D$. Subtract $u\,Dx$ and use
   $Dx\ge u-d$.
2. Put $\eta=v+1-u$. A second sufficient condition is
   $$
   8(m-s)(1-m)\ \ge\ (1+s^2-2ms)\eta. \tag{4}
   $$
   Here we use (1). Take a unit $n$ with $n\cdot(1-D)=Dz$.
   Write $b=|n-1|/2$ and $H=|e-n|/2$. Since $Dx\ge u-e\cdot D$,
   $$
   g\le1-u-2b^2+2Hd,\qquad 2b^2+2(1-H)d<\eta.
   $$
   In particular $\eta>0$. The angle addition formula gives
   $H\le s\sqrt{1-b^2}+qb\le s+qb-sb^2/2$. Under (4),
   $$
   (m-s)-qb+\left(\frac s2+\frac{2(1-m)}\eta\right)b^2\ge0
   $$
   by the discriminant, since $q^2=1-s^2$. Thus
   $(H-m)\eta\le2(1-m)b^2$. If $H>m$, multiply the strict estimate
   on $\eta$ by $H-m$ and cancel $1-H$ to get $(H-m)d\le b^2$.
   Here $H=1$ is excluded by $2b^2<\eta$ and $m<1$. The same bound
   is immediate for $H\le m$. Substituting gives $g-2md\le1-u$.

## Outside the compact box

First take $q\le1/5$. Set $\nu=u/(4(1+u))$,
$\lambda=\mu=(1-\nu)/2$. Then $m=1$ works at D. At A take
$w=1+(x-1)/v$ in (2). Indeed $v\ge4(1+u)/5$ follows from
$v^2=(1+u)^2-4uq^2$. Also
$$
 \frac{|w|^2}{4}=\frac{uq^2(u+v-1)}{v(1+u+v)}
 \le\frac{u^2}{20(1+u)^2}\le\nu^2
$$
using $(u+v-1)/(1+u+v)\le u/(1+u)$ from $v\le1+u$.
Since $c\le0$ gives $v\ge1$, the bound on $a-2\nu p$ is $v-1$.
Put $\delta=1+u-v$. The bound at B gives
$$
 |\mu x+\nu|^2-(\mu u-\nu)^2
   = \mu\nu\delta(1+u+v)
   \le\mu u\delta/2\le 2M(\mu u-\nu)\delta.
$$
The last step uses $M\ge1/2$ and $\nu\le\mu u/2$.
Consequently $|\mu x+\nu|\le\mu u-\nu+M\delta$. The combined upper bound
on $u(A_0+B_0+D_0-C_0)$ is
$$
 (v-1)+|\mu x+\nu|+M(1-u)-\mu(u+v)
  =|\mu x+\nu|-(\mu u-\nu)-M\delta\le0.
$$

Next take $u\ge256$. If $s\le1/3$ choose $\mu=0$, $\nu=1/2$.
Since $c\ge7/9$ and $\eta\le2s$ by the triangle through $e$, the first
bound at A gives $A_0\le1$ and (4) gives $D_0\le-1$.
Also $B_0\le0$ and $C_0\ge0$.

For $u\ge256$, $s\ge1/3$ we have $q\le24/25$. Choose $\nu=q$ and
$\lambda=\mu=(1-q)/2$, so $m=1$. Use $w=1+e$ in (2).
The required bound is
$$
 |(u-1)e-1|+|\mu x+q|\le u+\mu v-M.
$$
Both vectors have positive components along $e$. By
$\sqrt{L^2+H^2}\le L+H^2/(2L)$ for $L>0$, the left side is at most
$$
 u-1-c+\mu u+qc
  +\frac{h^2}2\left(\frac1{u-2}+\frac{q^2}{\mu u-q}\right).
$$
The parenthesis is at most $1/254+25/103<1/4$ because
$\mu u\ge128/25$. Thus the correction is at most
$h^2/8\le(1-q)q^2=\mu(1+c)$, which proves the bound using $v\ge u-c$.

## Checking the compact box

The remaining parameters are covered by
$$
 0<u\le256,\qquad 0\le t=\tan(\theta/2)\le5,\qquad -1\le\alpha\le1.
$$
Indeed $t>5$ gives $q<1/5$. The checker includes the face $u=0$
by evaluating continuous limits of bounds there. Use
$c=(1-t^2)/(1+t^2)$, $h=2t/(1+t^2)$ and $s=t/\sqrt{1+t^2}$.
On a subbox write $u_-,u_+$ for the two endpoints, similarly for the
other quantities. The minimum of $h$ is at an endpoint. The checker
chooses constant $\mu$ and either constant $\nu$ or constant
$\gamma=\nu/u$. It sets $\ell=1-\mu-\nu_+>0$ and
$m=(\mu+\nu_-)/(1-\mu)$.

Here is the correspondence between the estimates and the function
`slack_bound` in the checker. For a convex function $F$, the secant
$(F(u)-F(0))/u$ is nondecreasing in $u>0$. In particular this applies
to the norm of an affine vector. Also $\eta$ decreases in $u$ by
triangle inequality and increases with $\theta$.

* **A.** If $\nu=0$ use $\alpha_+$. In the first bound use $\nu_+$,
  $c_-$ and $\eta_+$. The second bound increases with $\gamma$ by
  triangle inequality. Use $\gamma_+$ and the smaller endpoint value
  of $\nu c_-+h_-\sqrt{1-\nu^2}$, a concave function of $\nu$.
  Skip this bound if $\gamma_+$ is unavailable or too large.
  For (3), use the larger value at the two endpoints of $\alpha$,
  with $\nu_+$ and either $\phi=\theta$ or a fixed $\phi$.
  The coefficient of $\nu$ increases in $\phi\in[0,\arcsin\alpha]$
  by rationalizing it as
  $(1-\alpha^2)/(\cos\phi+\sqrt{\alpha^2-\sin^2\phi})$ when
  $\alpha<1$, and it vanishes at $\alpha=1$. For $\phi=\theta$
  evaluate at $\theta_+$ with zero last term. For fixed
  $p'=\tan(\phi/2)$, the last term is at most the larger endpoint
  value of $4\gamma_+(t-p')^2/((1+t^2)(1+p'^2))$, since the greatest
  absolute angle difference is at an endpoint.
* **B.** The bound increases in $c$ and decreases in $\gamma$ by
  triangle inequality. Take $c_+$, and for constant $\nu$ take $u_+$.
* **D.** For $s_+\le m<1$, test (4) with $s_+$ on the left and $s_-$,
  $\eta_+$ on the right, since $1+s^2-2ms$ decreases for $s\le m$.
  In the first test take $u_+,c_-$ using the secant rule above.
  For the rotation bound use $u_+$ by the same rule. The minimum of
  $P=\cos(\max(0,\theta-2\arcsin m))$ for $m\le1$ occurs at
  $\theta_+$. The expression in the checker uses the angle addition
  formula at that endpoint.
* **C.** In the triangle bound use $\ell$, $u_-$ and $c_+$.
  In the complex bound use $u_-$ by the secant rule applied to
  $|2\mu ue+j|$. Then minimize $f$ conservatively by taking
  $h_-,c_+$. The rationalized bound increases in $f$. Even after the
  replacement, the radicand is at least
  $\ell^2-\mu^2+\mu^2(2u-1)^2\ge0$.

## Reproduction

Run `./check.sh minimal` to check the orders, the circle placement and the
interval argument. To run just the geometric part, compile
[fifteen.cpp](../checks/fifteen.cpp) as C++17 with signed 128-bit integers
and assertions enabled, then run it without arguments.

The floating search only proposes weights and subdivisions. The box
endpoints and weight parameters are dyadic, and the checker verifies
exact conversion to multiples of $2^{-40}$. All accepted leaves pass
the same tests using interval endpoints on that grid, with integer
arithmetic and outward rounding. Integer square roots are verified
by squaring both the floor and its successor. Endpoints have magnitude
below $2^{61}$ in grid units, so the signed 128-bit products suffice.
Child boxes share their dividing endpoint. The initial blocks cover
the stated box, and the run stops with failure on any uncovered leaf.
A reference run visited 9,467 boxes, with 5,178 verified leaves and maximum
depth 18. Different weight proposals can give a different subdivision.
The geometric inequalities above and their implementation have not been
formalized in Lean.
