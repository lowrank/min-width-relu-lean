# The proof through Phillips' submersion theorem

This note describes the second formal proof of Theorem 1.1, in
[`MinWidthReLU/Phillips.lean`](MinWidthReLU/Phillips.lean) and
[`MinWidthReLU/PhillipsRoute.lean`](MinWidthReLU/PhillipsRoute.lean). It follows the
argument of the paper. The shorter proof in `Solution.lean` is described in
[`PROOF.md`](PROOF.md). Both are complete and use no axioms beyond those of Lean and
Mathlib.

## The argument

Let $\gamma$ be the tautological line bundle over $\mathbb{RP}^{n-1}$ and let $E$ be
the total space of $1\oplus\gamma$.

1. The Radon–Hurwitz matrices give $R(n)$ independent sections of
   $(n+1)\gamma\simeq T\mathbb{RP}^{n-1}\oplus1\oplus\gamma$ (`hasFrame_R`).
2. For $m\le R(n)$, the adjoint is a bundle epimorphism $TE\to\mathbb R^m$
   (`exists_formalSubmersion`).
3. Phillips' theorem gives a map $P$ to $\mathbb R^m$ that is a submersion near the zero
   section of $E$ (`phillips`).
4. The function $f(u+su)=P([u],s,s\ell_u)$ satisfies $f(u)=f(-u)$ and
   $\mathrm{im}\,Df_u+\mathrm{im}\,Df_{-u}=\mathbb R^m$ on $S^{n-1}$
   (`exists_isAntipodal_of_phillips`).
5. No function close to $f$ has an injective lift to $\mathbb R^{n+m-1}$
   (`IsAntipodal.not_injective_lift`), and networks are limits of projections of
   injective maps (`IsNetwork.exists_lift`). This gives the lower bound.

Lean has no ready-made version of these bundles, so everything on $E$ is written on its
double cover $\lbrace(x,\tau)\in\mathbb R^n\times\mathbb R: x\ne0\rbrace$ with the
involution $(x,\tau)\mapsto(-x,-\tau)$. The point $([u],s,t\ell_u)$ corresponds to
$((1+s)u,t)$ and the zero section to $\vert x\vert=1$, $\tau=0$. A map on $E$ is an even
map upstairs, and a bundle epimorphism $TE\to\mathbb R^m$ is a family $L$ of surjective
linear maps with $L(-p)=-L(p)$.

## Phillips' theorem near the zero section

**Theorem** (`phillips`). For every continuous bundle epimorphism
$L:TE\to\mathbb R^m$ there is a smooth $P:E\to\mathbb R^m$ that is a submersion on a
neighborhood of the zero section.

This is the case used in the paper. It is weaker than Phillips' theorem, which covers
every open manifold, all of $E$, and also homotopies of submersions. The proof is
convex integration in the coordinate directions.

*Proof.* On the sphere, approximate $L_{(x,0)}(e_j,0)$ and $L_{(x,0)}(0,1)$ by smooth odd
functions $A_j(x)$ and $B(x)$. We construct smooth $G$ even and $C,\Phi$ odd with
$C\approx B$ and

```math
\partial_jG\approx A_j+\partial_j\Phi\,C\qquad(1\le j\le n)
```

on the sphere (`exists_integrated`). Start with $G=0$, $C=B$, $\Phi=0$ and treat the
directions one at a time. In direction $i$ let

```math
W=A_i-\partial_iG+\partial_i\Phi\,C
```

be the missing part of the derivative, and replace

```math
G\to G-\frac{\sin(2Nx_i)}{2N}W+\delta\sin(Nx_i)\,C,\qquad
C\to C-\frac{2\cos(Nx_i)}{\delta N}W,\qquad
\Phi\to\Phi+\delta\sin(Nx_i).
```

This adds $W$ to $\partial_iG-\partial_i\Phi\,C$. All other changes are small if
$\delta$ is small and then $N$ is large. Finally let $P(x,\tau)=G(x)+\tau C(x)$, which is
even. At $(x,0)$ with $\vert x\vert=1$,

```math
DP(v,\,s-D\Phi_xv)=DG_xv-(D\Phi_xv)C+sC\approx L_{(x,0)}(v,s).
```

Surjectivity is an open condition and the sphere is compact, so $DP$ is surjective at
the zero section, and hence nearby. $\square$

## Differences from the paper

- The paper cites Phillips' theorem. Here the case above is proved.
- The common zero in step 5 comes from the Borsuk–Ulam theorem, not from Thom classes.
- Networks are approximated by projections of injective maps, not of diffeomorphisms.
- The upper bound, which the paper cites from Hanin and Sellke, is proved.
- The criterion for general hypersurfaces is not formalized, only its sufficient part
  for the sphere.
