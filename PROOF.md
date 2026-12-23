# A proof of Theorem 1.1 from the Borsuk–Ulam theorem

This note proves the main theorem of *Minimal width for uniform approximation by
ReLU networks via antipodal coincidences*. The only topological input is the
Borsuk–Ulam theorem. No bundles, characteristic classes, transversality or
submersion theorems are used. The remaining ingredients are matrices, calculus
and compactness.

The Lean version is [`MinWidthReLU/Direct.lean`](MinWidthReLU/Direct.lean). It is
a side proof: the main proof (`Solution.lean`) also needs only Borsuk–Ulam. The two
share most steps and differ in Step 4, see
[the comparison](#comparison-with-the-main-proof). The paper takes a different route
through Phillips' submersion theorem, formalized in `MinWidthReLU/PhillipsRoute.lean`
and described in [`PHILLIPS.md`](PHILLIPS.md).

## Statement

For $q=(2a+1)2^{4b+c}$ with $0\le c\le 3$, let $\rho(q)=8b+2^c$, and let
$R(n)=\max(\rho(n),\rho(n+1))$. Let $W_\sigma(n,m)$ be the smallest width for which
networks $\mathbb R^n\to\mathbb R^m$ with activation $\sigma$ and arbitrary depth
are uniformly dense in $C(K,\mathbb R^m)$ for every compact $K$.

**Theorem 1.1.** Let $n\ge 2$ and $m\ge 1$. For every continuous monotone
(nondecreasing or nonincreasing) $\sigma$,

```math
W_\sigma(n,m)\ \ge\ n+\min(m,R(n)).
```

If $m\le R(n)$, then $W_\sigma(n,m)=n+m$ for ReLU and for leaky ReLU
$\sigma_a(t)=\max(t,at)$, $0\lt a\lt 1$.

**Borsuk–Ulam.** A continuous odd map $S^N\to\mathbb R^N$ has a zero.

**Outline.** Suppose width $n+m-1$ suffices. Networks of this width are limits of
projections of injective maps into $\mathbb R^{n+m-1}$ (Step 1). We construct a
function $f$ and, for each $u\in S^{n-1}$ and $\vert t\vert\le 1$, two distinct
points near $u$ and $-u$ at which the values of $f$ differ by about $ct$
(Steps 2–4). If an injective map had its first $m$ components close to $f$, its
differences at these pairs would give an odd map
$S^{n+m-1}\to\mathbb R^{n+m-1}$ without zeros (Step 5).

Norms are Euclidean. The Lean proof uses the maximum norm in Steps 3–5, which only
changes constants.

## Step 1. Networks are limits of injective maps

**Lemma 1.** Let $w\ge\max(n,m)$ and let $F:\mathbb R^n\to\mathbb R^m$ be a network
of width at most $w$ with continuous monotone activation. For every compact $K$ and
$\eta\gt 0$ there is a continuous injective map
$(g,h):\mathbb R^n\to\mathbb R^m\times\mathbb R^{w-m}$ with
$\vert g-F\vert\lt\eta$ on $K$.

*Proof.* Pad all layers by zeros to $\mathbb R^w$. Then $F$ consists of the first $m$
components of a composition of the inclusion $\mathbb R^n\to\mathbb R^w$, affine
maps $T:\mathbb R^w\to\mathbb R^w$, and $\sigma$ applied to each coordinate.

- If $\sigma$ is nondecreasing, $\sigma(t)+st$ is strictly increasing for $s\gt 0$.
  If $\sigma$ is nonincreasing, use $\sigma(t)-st$.
- $T+sI$ is injective unless $-s$ is an eigenvalue of the linear part of $T$, which
  excludes finitely many $s$.

Replace every factor by such an injective perturbation with small $s$. The factors
converge uniformly on bounded sets as $s\to 0$ and there are finitely many of them,
so the composition converges uniformly on $K$. $\square$

## Step 2. Radon–Hurwitz frames

**Lemma 2.** There are linear maps $A_\alpha u=(P_\alpha u,\ b_\alpha\cdot u)$ from
$\mathbb R^n$ to $\mathbb R^n\times\mathbb R$, $1\le\alpha\le R(n)$, such that the
vectors $A_\alpha u$ are orthonormal for every unit vector $u$.

*Proof.* Call matrices $K_1,\dots,K_r$ of size $e$ a *Clifford family* if they are
skew-symmetric, $K_i^2=-I$, and $K_iK_j=-K_jK_i$ for $i\ne j$. Then
$I,K_1,\dots,K_r$ send each unit vector $x$ to orthonormal vectors:

- $\vert K_ix\vert^2=-x\cdot K_i^2x=1$, and $x\cdot K_ix=0$ by skew-symmetry;
- for $i\ne j$, $K_ix\cdot K_jx=-x\cdot K_iK_jx$ is symmetric in $i,j$, while the
  right side changes sign when $i,j$ are exchanged. Hence it is zero.

*Families of small size.* For $a,b\in(\mathbb Z/2)^k$ let $E_{a,b}$ be the matrix
of size $2^k$ with $E_{a,b}e_y=(-1)^{b\cdot y}e_{y+a}$. Then

```math
E_{a,b}^{\top}=(-1)^{a\cdot b}E_{a,b},\qquad
E_{a,b}^2=(-1)^{a\cdot b}I,\qquad
E_{a,b}E_{a',b'}=(-1)^{b\cdot a'+b'\cdot a}E_{a',b'}E_{a,b}.
```

So a list of pairs $(a,b)$ gives a Clifford family if $a\cdot b=1$ for each pair and
$b\cdot a'+b'\cdot a=1$ for any two of them. Writing bit vectors as integers, the
following lists have this property:

| size | pairs $(a,b)$ | number |
|---|---|---|
| 1 | none | 0 |
| 2 | (1,1) | 1 |
| 4 | (1,1), (2,3), (3,2) | 3 |
| 8 | (1,1), (2,3), (3,6), (4,7), (5,4), (6,5), (7,2) | 7 |
| 16 | (1,1), (2,3), (3,6), (4,7), (5,4), (6,5), (7,10), (15,2) | 8 |

*Multiplying the size by 16.* Let $E_1,\dots,E_8$ be the family of size 16 and let $V$ be
the matrix with $(a,b)=(15,10)$. It is symmetric, $V^2=I$, and it anticommutes with
every $E_i$. If $K_1,\dots,K_r$ is a Clifford family of size $e$, then
$K_i\otimes V$ and $I\otimes E_j$ form one of size $16e$ with $r+8$ members.

*All sizes.* Starting from size $2^c$ and applying this step $b$ times gives
$8b+2^c-1$ matrices of size $2^{4b+c}$. Tensoring with the identity of size $2a+1$
gives $\rho(e)-1$ matrices for every size $e=(2a+1)2^{4b+c}$. Adding the identity, we
have $\rho(e)$ matrices with orthonormal values.

If $R(n)=\rho(n)$, use $e=n$ and $b_\alpha=0$. If $R(n)=\rho(n+1)$, use $e=n+1$ and
restrict to $\mathbb R^n\times\lbrace 0\rbrace$. $\square$

## Step 3. Corrugation

The frame prescribes a derivative, but in general it is not the derivative of any
function. Fast oscillations correct this, up to a term along a fixed odd function.

**Lemma 3.** Let $w_1,\dots,w_n$ and $B$ be linear maps
$\mathbb R^n\to\mathbb R^m$ and let $\varepsilon\gt 0$. There are smooth functions
$G,C:\mathbb R^n\to\mathbb R^m$ and $\Phi:\mathbb R^n\to\mathbb R$, with $G$ even and
$C,\Phi$ odd, such that for $\vert x\vert\le 2$ and all $v$,

```math
|C(x)-B(x)|\le\varepsilon,\qquad
\Big|DG_xv-\sum_i x_iw_i(v)-(D\Phi_xv)\,C(x)\Big|\le\varepsilon|v|.
```

*Proof.* For $\delta,N\gt 0$ let

```math
p(s)=\delta\sin(Ns),\qquad q(s)=\frac{2}{\delta N}\cos(Ns),\qquad
r(s)=s+\frac{1}{2N}\sin(2Ns).
```

Then $p,r$ are odd, $q$ is even, and $q\,p'=2\cos^2(Ns)=r'$. Start with $G_0=0$,
$C_0=B$, $\Phi_0=0$, and for $i=1,\dots,n$ define, with parameters $\delta_i,N_i$,

```math
\begin{aligned}
G_i&=G_{i-1}+r_i(x_i)\,w_i(x)+p_i(x_i)\,C_{i-1},\\
C_i&=C_{i-1}+q_i(x_i)\,w_i(x),\\
\Phi_i&=\Phi_{i-1}+p_i(x_i).
\end{aligned}
```

The parities follow by induction. Let

```math
E_i(x)v=D(G_i)_xv-\sum_{k\le i}x_kw_k(v)-(D(\Phi_i)_xv)\,C_i(x).
```

The terms $p_i'v_iC_{i-1}$ cancel, and the terms $r_i'v_iw_i(x)$ and $q_ip_i'v_iw_i(x)$ cancel.
What remains is

```math
E_i(x)v=E_{i-1}(x)v+(r_i(x_i)-x_i)\,w_i(v)+p_i(x_i)\,D(C_{i-1})_xv
-q_i(x_i)\,(D(\Phi_{i-1})_xv)\,w_i(x).
```

Here $C_{i-1}$ and $\Phi_{i-1}$ are already fixed, so their derivatives are bounded
on $\vert x\vert\le 2$. Since $\vert p_i\vert\le\delta_i$, first choose $\delta_i$
small. Then choose $N_i$ large, which makes $q_i$ and $r_i(x_i)-x_i$ small. Each step
then changes $E$ and $C$ by at most $\varepsilon\vert v\vert/n$ and $\varepsilon/n$.
$\square$

## Step 4. The function and the explicit pairs

Let $1\le m\le R(n)$, and take $P_\alpha,b_\alpha$ from Lemma 2 for
$\alpha\le m$. Apply Lemma 3 with $\varepsilon=1/8$ to

```math
w_i(v)=\big((P_\alpha^{\top}v)_i\big)_{\alpha\le m},\qquad
B(x)=(b_\alpha\cdot x)_{\alpha\le m},
```

and define

```math
f(x)=G(x)+\tfrac12\,(|x|^2-1)\,C(x).
```

For $u\in S^{n-1}$ we have $f(-u)=G(u)=f(u)$. Since $DG_{-u}=-DG_u$ and $C$ is odd,

```math
Df_uv=DG_uv+(u\cdot v)\,C(u),\qquad Df_{-u}v=-DG_uv+(u\cdot v)\,C(u).
\tag{1}
```

For $\vert t\vert\le 1$ put

```math
V=\sum_\alpha t_\alpha P_\alpha u,\qquad
S=\sum_\alpha t_\alpha\,b_\alpha\cdot u,\qquad
s=S-D\Phi_uV,\qquad
q(u,t)=V+s\,u,
```

and, for small $r\gt 0$, let $a(u,t)=u+r\,q(u,t)$. This is continuous in $(u,t)$.
Replacing $(u,t)$ by $(-u,-t)$ leaves $V$, $S$ and $s$ unchanged, because $D\Phi$ is
even. Hence $a(-u,-t)=-u+r(V-su)$.

**The two points are distinct.** We have $a(u,t)-a(-u,-t)=2(1+rs)u$, which is nonzero
if $r\vert s\vert\lt 1$.

**The values of $f$ differ by about $2rt$.** By (1),

```math
Df_u(V+su)-Df_{-u}(V-su)=2\big(DG_uV+s\,C(u)\big).
```

By orthonormality, $\vert V\vert^2+S^2=\vert t\vert^2$, and the component $\beta$ of
$\sum_iu_iw_i(V)+S\,B(u)$ is

```math
P_\beta u\cdot V+(b_\beta\cdot u)\,S
=\sum_\alpha t_\alpha\big(P_\alpha u\cdot P_\beta u+(b_\alpha\cdot u)(b_\beta\cdot u)\big)
=t_\beta .
```

Therefore

```math
DG_uV+sC(u)-t=\Big(DG_uV-\sum_iu_iw_i(V)-(D\Phi_uV)\,C(u)\Big)+S\,(C(u)-B(u)),
```

which has norm at most $\varepsilon(\vert V\vert+\vert S\vert)\le 1/4$. So the
difference of the derivatives is $2t$ up to an error of norm at most $1/2$. Now
$f(u)=f(-u)$, and $q$ is bounded on the compact set of all $(u,t)$. By Taylor's
formula at $u$ and $-u$, for sufficiently small $r$ and $c=2r$,

```math
\big|f(a(u,t))-f(a(-u,-t))-c\,t\big|\le\frac c2
\qquad(u\in S^{n-1},\ |t|\le1).
\tag{2}
```

Let $K$ be the compact set of all points $a(u,t)$.

## Step 5. The Borsuk–Ulam argument

**Proposition 4.** There is no continuous injective map
$(g,h):K\to\mathbb R^m\times\mathbb R^{n-1}$ with $\vert g-f\vert\le c/8$ on $K$.

*Proof.* Suppose there is one. For $u\in S^{n-1}$ and $\vert t\vert\le 1$ let

```math
A(u,t)=g(a(u,t))-g(a(-u,-t)),\qquad D(u,t)=h(a(u,t))-h(a(-u,-t)).
```

Both are continuous and odd in $(u,t)$. They have no common zero, because the two
points are distinct and $(g,h)$ is injective. By (2),

```math
|A(u,t)-c\,t|\le\frac c2+\frac{2c}8=\frac{3c}4 .
\tag{3}
```

Write points of $S^{n+m-1}$ as $(y,z)\in\mathbb R^n\times\mathbb R^m$. For $y\ne 0$
let $u=y/\vert y\vert$ and $t=z/\max(\vert y\vert,\vert z\vert)$, and define

```math
\Psi(y,z)=\Big(|y|\,A(u,t)+c\,\max(|z|-|y|,0)\,z,\ \ |y|\,D(u,t)\Big),
\qquad \Psi(0,z)=(c\,|z|\,z,\ 0).
```

Since $A$ and $D$ are bounded, $\Psi$ is continuous at $y=0$ as well. It is odd and
maps $S^{n+m-1}$ to $\mathbb R^{m+n-1}$. By Borsuk–Ulam it has a zero $(y,z)$.

- If $y=0$, then $\vert z\vert=1$ and $\Psi(0,z)\ne0$, a contradiction. So $y\ne 0$
  and $D(u,t)=0$.
- If $\vert z\vert\le\vert y\vert$, then $A(u,t)=0$ too, a contradiction.
- If $\vert z\vert\gt \vert y\vert$, then $\vert t\vert=1$ and (3) gives
  $A(u,t)\cdot t\ge c-3c/4\gt 0$. Since $z$ is a positive multiple of $t$, the first
  component of $\Psi(y,z)$ has a positive inner product with $t$, a contradiction.
  $\square$

## Step 6. The lower bound

Let $m'=\min(m,R(n))\ge 1$ and suppose that $W_\sigma(n,m)\le n+m'-1$. Let $f$, $K$, $c$
be as in Step 4 for $m'$ outputs, and extend $f$ by zero to $m$ outputs. There is a
network $F$ of width at most $n+m'-1$ within $c/16$ of this function on $K$. Dropping
the last $m-m'$ outputs only changes the last affine map. Since
$n+m'-1\ge\max(n,m')$, Lemma 1 gives a continuous injective map
$(g,h):\mathbb R^n\to\mathbb R^{m'}\times\mathbb R^{n-1}$ with $g$ within $c/16$ of
the remaining outputs of $F$ on $K$. Then $\vert g-f\vert\lt c/8$ on $K$, which
contradicts Proposition 4. $\square$

## Step 7. The upper bound

This part uses no topology. For ReLU the result is due to Hanin and Sellke.

**ReLU.** Let $f:\mathbb R^n\to\mathbb R^m$ be continuous (extend it from the given
compact set by Tietze), and consider the ball $\vert x\vert\le\bar r$. A hidden layer
of width $n+m$ can carry $x$, shifted by a constant so that ReLU acts as the identity,
and $m$ further numbers $Y_1,\dots,Y_m$. For affine functions $\ell$ and $\mu$ of $x$,
two layers replace each $Y_j$ by $\min(\max(Y_j,\ell_j),\mu_j)$, because

```math
\max(Y,\ell)=\ell+\mathrm{ReLU}(Y-\ell),\qquad
\min(Y,\mu)=\mu-\mathrm{ReLU}(\mu-Y).
```

Let $\varepsilon\gt 0$. Let $\vert f_j\vert\le M$ on $\vert x\vert\le\bar r+1$ with $M\gt 0$, and
let $\vert f_j(x)-f_j(p)\vert\le\varepsilon$ there if $\vert x-p\vert\lt\delta$. For a
point $p$ let

```math
\Delta_p(x)=|p|^2-p\cdot x,\qquad N=\frac{4M}{\delta^2},\qquad
\ell_j,\mu_j=f_j(p)\mp\big(\varepsilon+N\Delta_p(x)\big).
```

These are affine in $x$. If $\vert x\vert\le\vert p\vert\le\bar r+1$, then
$\Delta_p(x)\ge\vert x-p\vert^2/2$, and therefore $\ell_j\le f_j(x)\le\mu_j$: this
is clear if $\vert x-p\vert\lt\delta$, and otherwise $N\Delta_p(x)\ge 2M$.

Choose a finite set of points $p$ with $\vert p\vert\le\bar r+1$ such that every $x$ in
the ball has some $p$ with $\vert x\vert\le\vert p\vert$ and $N\Delta_p(x)\le\varepsilon$.
Such a set exists by compactness, moving points slightly outwards. Start with
$Y=0$ and clamp at the points $p$ in order of increasing norm. Fix $x$ and the
corresponding $p$. After the step at $p$, the error is at most
$\mu_j-\ell_j\le4\varepsilon$. All later points have norm at least
$\vert p\vert\ge\vert x\vert$, so their intervals contain $f_j(x)$ and clamping does not
increase the error. Hence $\vert Y_j-f_j\vert\le4\varepsilon$ on the ball.

**Leaky ReLU.** For $0\lt a\lt 1$, the $j$-fold composition of $\sigma_a$ is
$\sigma_{a^j}$, and
$\vert\sigma_{a^j}(t)-\mathrm{ReLU}(t)\vert\le a^j\vert t\vert$. Replacing each ReLU
layer by $j$ leaky ReLU layers of the same width approximates the network uniformly on
compact sets.

Together with Step 6, this proves Theorem 1.1. $\square$

## Appendix. The Borsuk–Ulam theorem

Lean's Mathlib does not contain the Borsuk–Ulam theorem, so the repository also
proves it, in `MinWidthReLU/BorsukUlam/`. The proof uses polynomials and linear
algebra. Let $N\ge1$.

**A. Common eigenvectors.** Commuting linear maps on a real vector space of odd
dimension have a common eigenvector. *Proof.* Induct on the dimension. If all the maps
are scalars, there is nothing to prove. Otherwise take a map $M$ that is not a scalar.
Its characteristic polynomial has odd degree, so $M$ has a real eigenvalue $\lambda$.
The kernel and the range of $M-\lambda I$ are invariant under all the maps, both are
proper nonzero subspaces, and one of them has odd dimension. $\square$

**B. Polynomial systems.** Let $d$ be odd and let $h_1,\dots,h_N$ be real polynomials
in $N$ variables of degree at most $d$. Then for all but finitely many real $s$ the
system

```math
g_j(z)=\prod_{k=0}^{d-1}(z_j-k)+s\,h_j(z)=0,\qquad j=1,\dots,N,
\tag{4}
```

has a real solution. *Proof.* Let $\mathcal B$ be the span of the $d^N$ monomials with
all exponents less than $d$.

1. *Division.* For $s=0$, every polynomial of degree at most $D=Nd+2$ is an element of
   $\mathcal B$ plus a combination $\sum_jg_jq_j$ with $\deg q_j\le D-d$. For general
   $s$ this changes by a linear map $I+sT$ on the polynomials of degree at most $D$.
   Let $\delta(s)=\det(I+sT)$, so $\delta(0)=1$. If $\delta(s)\ne0$, division still
   works and gives a linear remainder map $\mathrm{red}_s$ into $\mathcal B$ whose
   coefficients are rational in $s$ with denominator $\delta(s)$.
2. *Small parameters.* For $s=0$ the system has the $d^N$ solutions in
   $\lbrace0,\dots,d-1\rbrace^N$. By the implicit function theorem they persist for
   small $s$. An element of $\mathcal B$ is determined by its values at the grid
   points, and hence also at the nearby solutions. So for small $s$,
   $\mathrm{red}_s(v)$ is the unique element of $\mathcal B$ with the same values as
   $v$ at these solutions. This gives, within degree $D$,

   ```math
   \mathrm{red}_s(b)=b\ \ (b\in\mathcal B),\qquad \mathrm{red}_s(g_j)=0,\qquad
   \mathrm{red}_s(z_iv)=\mathrm{red}_s(z_i\,\mathrm{red}_s(v)).
   ```

3. *All parameters.* These identities are rational in $s$ and hold near $0$, so they hold
   whenever $\delta(s)\ne0$.
4. *Eigenvector.* Fix such an $s$. By the third identity, the maps
   $M_i(b)=\mathrm{red}_s(z_ib)$ on $\mathcal B$ commute. The dimension $d^N$ is odd.
   By A, the transposes have a common eigenvector: a functional $l\ne0$ with
   $l(M_ib)=\lambda_il(b)$. By induction on the degree,
   $l(\mathrm{red}_s(v))=v(\lambda)\,l(1)$ if $\deg v\le D$. Since $l\ne0$, this gives
   $l(1)\ne0$. With $v=g_j$ we obtain $g_j(\lambda)=0$. $\square$

**C. Borsuk–Ulam.** Let $F:S^N\to\mathbb R^N$ be continuous and odd without zeros, so
that $\max_j\vert F_j\vert\ge\eta\gt 0$ on $S^N$. By Stone–Weierstrass there are polynomials
$Q_j$ with $\vert Q_j-F_j\vert\lt\eta/2$ on $S^N$. Take an odd $d\ge\deg Q_j$. Keep the
odd part of $Q_j$ and multiply its homogeneous parts by powers of
$\vert x\vert^2$ to obtain a homogeneous polynomial $H_j$ of degree $d$ with
$H_j(x)=(Q_j(x)-Q_j(-x))/2$ on $S^N$. Then $\vert H_j-F_j\vert\lt\eta/2$ on $S^N$.

Apply B to $h_j(z)=H_j(1,z)$ with $s$ large, and let $z$ be a solution. Put
$R=\vert(1,z)\vert\ge1$ and $y=(1,z)/R\in S^N$. By homogeneity and (4),

```math
|H_j(y)|=\frac{|h_j(z)|}{R^d}
=\frac{1}{sR^d}\prod_{k=0}^{d-1}|z_j-k|
\le\frac1s\prod_{k=0}^{d-1}(1+k)=\frac{d!}{s}\lt\frac\eta2
```

for all $j$. Hence $\max_j\vert F_j(y)\vert\lt\eta$, a contradiction. $\square$

## Lean files

| Step | Lean |
|---|---|
| 1 | `IsNetwork.exists_lift` in `Lift.lean` |
| 2 | `hasClifford_radonHurwitz` in `HurwitzRadon.lean`, `hasFrame_R` in `LowerBound.lean` |
| 3 | `exists_corrugated` in `Corrugation.lean` |
| 4 | `Direct.exists_pairing_of_frame` in `Direct.lean` |
| 5 | `IsPairing.not_injective_lift` in `Obstruction.lean` |
| 6 | `not_isUniversalWidth_of_obstruction` in `LowerBound.lean`, `Direct.minWidth_lower_bound` in `Direct.lean` |
| 7 | `isUniversalWidth_relu` in `UpperRelu.lean`, `isUniversalWidth_leakyRelu` in `UpperLeaky.lean` |
| Theorem 1.1 | `Direct.minWidth_lower_bound`, `Direct.minWidth_relu`, `Direct.minWidth_leakyRelu` in `Direct.lean` |
| Appendix A | `exists_common_eigenvector` in `BorsukUlam/Eigenvector.lean` |
| Appendix B | `exists_division` in `BorsukUlam/Division.lean`, `exists_zero_deformed` in `BorsukUlam/OddZero.lean` |
| Appendix C | `borsuk_ulam` in `BorsukUlam/Main.lean` |

## Comparison with the main proof

Both proofs use the same function $f$ and only Borsuk–Ulam. They differ in how the
pairs of points in Step 4 are obtained.

- **Main proof** (`Obstruction.lean`, `Target.lean`). It first shows that
  $\mathrm{im}\,Df_u+\mathrm{im}\,Df_{-u}=\mathbb R^m$. For *any* function with this
  property and $f(u)=f(-u)$, a right inverse of $(v,w)\mapsto Df_uv-Df_{-u}w$ gives the
  pairs. This separates the lower bound from the construction of $f$.
- **This note** (`Direct.lean`). The pairs are written down from the frame, so neither
  the surjectivity nor the right inverse is needed. The argument is shorter but only
  applies to this $f$.
