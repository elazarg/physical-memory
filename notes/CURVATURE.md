# From a plane wave to constant curvature

A second proof of the last step of Theorem 8.1 of the geometry paper: if a region of
$\mathbb R\times X$ is conformal to a region of a plane wave, then $X$ has constant curvature
there. The proof in the paper uses the Weyl tensor, and the Cotton tensor if $d=2$. The proof
here uses only the symmetries of the plane wave and light along geodesics of $X$.

Status in Lean: proved, as Proposition 9.1 and Theorem 8.1 (`prop_variable` and `thm_collapse` in `PaperGeometry.lean`). The
files are `Curvature`, `Conformal`, `Average`, `Enough`, `Christoffel`, `LightField`, `Jacobi`, `WaveFlow`, `WaveClock`,
`WaveRegular`, `WaveFields`, `Compare` and `ConstantCurvature` in `PhysicalMemory/Geometry/`. Lean assumes less than
this note: $\Psi$ is only continuous and injective, and preserves and reflects the strict order. Section 5
says why it is then $C^2$ with a $C^2$ inverse, and why the curvatures in two charts agree.

Let $h$ be the metric of $X$, $d=\dim X\ge2$, let $O\subseteq\mathbb R\times X$ be open and
connected, and $\Psi$ a diffeomorphism from $O$ onto an open subset of the plane wave $W$ that takes null
vectors of $-dt^2+h$ to null vectors of $W$.

## 1. The fields

In the coordinates $(u,v,\zeta)$ the plane wave has the function
$S(P,P')=(u'-u)(v'-v)-m_{v,v'}[\zeta,\zeta']$, and $P,P'$ are lightlike related if and only if $S=0$ and $P\neq P'$. Let
$\beta$ be a solution of the Jacobi equation of the wave. The field
$H_\beta=(2\langle\beta'(v),\zeta\rangle,0,\beta(v))$ preserves $S$: the derivative of $S$ along
$(H_\beta(P),H_\beta(P'))$ is zero. Equivalently, for all $\zeta,\zeta'$, with the bilinear form of $m$,

$$m_{v,v'}[(\beta(v),\beta(v')),(\zeta,\zeta')]=(v'-v)\bigl(\langle\beta'(v'),\zeta'\rangle-\langle\beta'(v),\zeta\rangle\bigr).$$

This is the first variation of the energy, and follows from the derivative of $d_Y^2$ at the ends of
geodesics close to the axis.

Let $K=(a,b)=\Psi^*H_\beta$, where $a$ is a function on $O$ and $b(t,\cdot)$ a vector field on $X$. If two
events of $O$ are lightlike related, the derivative of $(t'-t)^2-d_X(x,x')^2$ along $K$ at both
events is zero, because it vanishes on the same pairs as $S\circ(\Psi\times\Psi)$ and both have nonzero
differentials there. So for a geodesic $\sigma$ of unit speed and
$A(t,s)=a(t,\sigma(s))$, $B(t,s)=h(b(t,\sigma(s)),\dot\sigma(s))$,

$$A-B\text{ is a function of }t-s,\qquad A+B\text{ is a function of }t+s. \tag{1}$$

So $A$ is a sum of a function of $t-s$ and one of $t+s$, and $A_{ss}=A_{tt}$. As $\sigma$ is any geodesic,

$$\operatorname{Hess}a(t,\cdot)=a_{tt}(t,\cdot)\,h. \tag{2}$$

*Regularity.* If $\Psi$ is only $C^2$, then $K$ is only $C^1$. Replace $K$ by its average over the times
between $t$ and $t+\epsilon$, several times. The averages satisfy (1), and each step gives one
more derivative in $t$.

## 2. The gradients

Fix $z=(t,x)\in O$, let $v_0$ be the coordinate of $\Psi(z)$ and $L=d\Psi(z)$. For every
$e\in\mathbb R^{d-1}$ there is $\beta$ with $\beta(v_0)=0$, $\beta'(v_0)=e$. After adding a constant multiple of $\partial_u$ and
a field of the same kind we may take the field to vanish at $\Psi(z)$. Its derivative there takes
$(\delta u,\delta v,\delta\zeta)$ to $(2\langle e,\delta\zeta\rangle,0,e\,\delta v)$. Let
$\omega=dt\circ L^{-1}$. For $w\in T_xX$ the derivative of $a$ in the direction $w$ is

$$2\omega_u\langle e,(Lw)_\zeta\rangle+(Lw)_v\,\omega(0,0,e).$$

Here $\omega_u=dt(L^{-1}\partial_u)\neq0$, since $L^{-1}\partial_u$ is null and not zero. If the derivative is zero for all $e$, then
$(Lw)_\zeta$ is determined by $(Lw)_v$, and $(Lw)_u$ by $\omega(Lw)=0$. So these $w$ form a space of dimension at most
one, and *the gradients of the functions $a(t,\cdot)$ at $x$ contain a space $V_x$ of dimension $d-1$.* This
remains true for averages over short times.

## 3. The curvature at a point

Let $f$ be a function on an open set of $X$ with $\operatorname{Hess}f=\lambda h$ and $\lambda\in C^1$. The Ricci identity is

$$R(\xi,\eta)\nabla f=(\xi\lambda)\,\eta-(\eta\lambda)\,\xi. \tag{3}$$

Pairing with $\nabla f$ gives $(\xi\lambda)(\eta f)=(\eta\lambda)(\xi f)$. If $e=\nabla f(x)\neq0$, this means
$d\lambda=-\kappa_e\,df$ at $x$, and

$$R(\xi,\eta)e=\kappa_e\bigl(\langle\eta,e\rangle\xi-\langle\xi,e\rangle\eta\bigr). \tag{4}$$

If $\nabla f(x)=0$, then $d\lambda=0$ at $x$, as $d\ge2$. By Section 2, (4) holds for all $e\in V_x$.
Let $w\perp V_x$, $w\ne0$. For independent $e,e'\in V_x$, equation (4) for $e$, $e'$ and $e+e'$ with $\xi=w$ gives
$\kappa_e=\kappa_{e'}$. So $\kappa$ depends only on $x$. The symmetries of $R$ determine
$\langle R(\xi,\eta)w,e\rangle=-\langle R(\xi,\eta)e,w\rangle$ and $\langle R(\xi,\eta)w,w\rangle=0$, so (4) holds for all vectors $e$ at $x$. *All
sectional curvatures at $x$ are equal to $\kappa(x)$*, also if $d=2$, and for each of the functions $a$

$$d(a_{tt})=-\kappa\,da\quad\text{on }X. \tag{5}$$

## 4. The curvature does not depend on the point

For $d\ge3$ this is Schur's lemma. The following argument holds for all $d\ge2$. The averages have four
derivatives in $t$, and differentiating (2) twice in $t$ gives $\operatorname{Hess}a_{tt}=a_{tttt}h$. Since $\kappa$ does
not depend on $t$, the covariant derivative of (5) is

$$a_{tttt}\,h=-d\kappa\otimes da-\kappa\,a_{tt}\,h .$$

So $d\kappa\otimes da$ is a multiple of $h$. It has rank at most one, and $d\ge2$, so it is zero. By Section 2 there is
a function $a$ with $da\neq0$ at the given point, hence $d\kappa=0$ there. $\square$

If every open set of events contains such a region, the equations "all sectional curvatures at $x$ are equal" and
$d\kappa=0$ hold on a dense set, hence everywhere, and $\kappa$ is constant on $X$.

## 5. What the order gives

*The map is $C^2$.* A continuous injective map to $W$ that preserves and reflects the strict order is open, by the
invariance of domain, and it preserves and reflects light. Fix $v_1$ and $\zeta_1$. The events of $W$ on the line
$\{(s,v_1,\zeta_1)\}$ are lightlike related to each other, so their preimages are on one light ray of $\mathbb R\times X$.
Light that arrives at $P=(u,v,\zeta)$ with $v>v_1$ left this line at $s=u-m_{v_1,v}[\zeta_1,\zeta]/(v-v_1)$, which is a
$C^2$ function of $P$. Its preimage left the light ray at a time that is a $C^2$ function of the event, by the first
variation formula. So these two functions differ by an increasing change of $s$. Take $d+2$ lines in general position. The functions of
$d+1$ of them are coordinates on both sides, in which $\Psi$ changes each coordinate separately, and the last function
gives an equation between these changes. As in Section 2 of [the theorem on all events](ALL-EVENTS.md), the changes are
differentiable almost everywhere, because they are monotone, and the equation then makes them $C^2$.

*Two charts.* Lean computes the curvature in charts, so $\kappa$ could depend on the chart. The time component $a$ of the field $K$
does not. The averages of $a$ satisfy $a_{tt}+\kappa a=c$ in one chart, where $c$ does not depend on the
place, and $a_{tt}+\kappa'a=c'$ in another. So $(\kappa-\kappa')a$ does not depend on the place, and
$\kappa=\kappa'$ since $da\neq0$ for one of the fields.
