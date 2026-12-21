# From Abhyankar–Jung to the three local hypotheses

**Proof status.** This note gives a mathematical argument for the hypotheses of [`Schinzel.theoremA_of_local_splitting`](scripts/witt-link/LinkedWitt.lean). Their implications for Theorem A are checked in Lean. The appeal to Abhyankar–Jung and the constructions below still require formalization. None has been added to Lean as an axiom.

The [tower in the Lean statement](Schinzel/ToricLocalCriterion.lean) begins with the algebraic closure of the coefficient field. Each succeeding field is a rational function field in one more variable. Work over any one of these fields $k$, put $L=\overline{k}$, and use characteristic zero throughout. The extension and the local parameter may depend on the equation and the point.

## The local theorem

Use the Abhyankar–Jung theorem in the form of A. Parusiński and G. Rond, [*The Abhyankar–Jung Theorem*, Theorem 1.3](https://arxiv.org/pdf/1103.2559#page=1). Suppose $H\in L[[u,v]][Z]$ is monic and

$$\operatorname{disc}_Z H=u^a v^b U,\qquad U(0,0)\ne0.$$

Then $H$ splits after $u=r^e$, $v=s^e$ for some $e>0$. **If $b=0$, one can keep $v$ unchanged.** This last clause is essential in the two arguments involving a transverse parameter.

Here is the passage from the Weierstrass formulation to arbitrary monic polynomials. Factor the closed fibre as a product of powers of distinct linear factors. The coprime factorization lifts by Hensel's lemma in the complete local ring. The pairwise resultants of the lifted factors are units since their residues are nonzero. By the product formula for the discriminant, the discriminant of each lifted factor divides that of $H$. Each divisor of $u^a v^b U$ is a monomial times a unit, since $u$ and $v$ are prime. Translate $Z$ in each factor by its residual root and apply Theorem 1.3. A common multiple of the resulting indices works for the product.

## 1. The corner

The condition [`GeometricBranch`](Schinzel/ToricSplittingCriterion.lean) asks for one formal root of an [irreducible local equation](Schinzel/IntermediateIrreducibleAJ.lean) of degree at least three, under the displayed normal-crossing condition and in the absence of a simple residual root. Apply the preceding result and choose any root. If a variable did not need ramification, substituting its $e$-th power as well gives exactly the simultaneous expansion in `SeriesRoot`.

The bound on the ramification index is a separate deduction in Lean. The orbit of one root under the two groups of roots of unity has size at most the degree. The exponent of the quotient by its stabilizer divides the orbit size. [IntermediatePuiseuxDegree.lean](Schinzel/IntermediatePuiseuxDegree.lean) and [IntermediateBoundedSheet.lean](Schinzel/IntermediateBoundedSheet.lean) use this to produce a sheet with index at most the degree. The bound concerns one sheet, even when a common index for all sheets is larger.

## 2. Zero and infinity

For [`TwoEndSplitting`](Schinzel/ToricLocalSplitting.lean) let $P(y,t,Z)$ be monic of degree $d$ in $Z$, with coefficients in $k[y,t]$. Write $D=\operatorname{Res}_Z(P,P_Z)$. It agrees with the discriminant up to sign. The hypothesis `PreservesSupport` says that every power of $y$ occurring in $D$ occurs in $D(y,0)$. In particular, if the smallest and largest exponents are $a$ and $b$, the coefficients at both ends are units in $L[[t]]$. The two local conditions are proved in [ToricVerticalEnds.lean](Schinzel/ToricVerticalEnds.lean).

At zero, $D(y,t)=y^a U(y,t)$ with $U(0,0)\ne0$. Apply the local theorem keeping $t$ unchanged. For $y=r^e$, the roots lie in $L[[r,t]]=L[[r]][[t]]$. Put $R=L[[r]]$ and $E=\operatorname{Frac}(R)$. The embedding $k(y)\to E$ is injective because $r$ is transcendental over $k$. For $p\in k[y]$, the element $p(r^e)$ is a unit of $R$ exactly when $p(0)\ne0$. These are the place and the splitting required by [`SplitAtZero`](Schinzel/ToricEndSplitting.lean). Every root in $E[[t]]$ occurs among the displayed roots, by evaluating the product of the linear factors in a domain.

At infinity, set $v=y^{-1}$. Choose an integer $M\ge0$ at least as large as every $y$-degree of the coefficients of $P$, and enlarge it so that $Md(d-1)\ge b$. The polynomial

$$Q(v,t,W)=v^{Md}P(v^{-1},t,v^{-M}W)$$

is monic in $W$ with coefficients in $k[v,t]$. Its discriminant is, up to sign,

$$v^{Md(d-1)-b}\big(v^b D(v^{-1},t)\big).$$

The factor in parentheses is a unit at $(0,0)$. After $v=r^e$ the roots of $Q$ lie in $R[[t]]$. Thus every root of $P$ in $E[[t]]$ has all its coefficients in $v^{-M}R$, with the same $M$ in every transverse order. For $p\ne0$ the element $v^{\deg p}p(v^{-1})$ is a unit, with residue the leading coefficient of $p$. This gives `InfinityPlace` and the uniform bound in `SplitAtInfinity`.

## 3. A transverse intersection

In [`CrossingSplitting`](Schinzel/ToricMovingSplit.lean) let $q$ be the Laurent equation, $P$ its monic polynomial model, and $\Delta=\operatorname{Res}_Z(q,q_Z)$. Thus the roots of $P$ are obtained from those of $q$ by scaling by a Laurent unit. On the torus the derivative resultants of the two equations differ by a unit. Let $A\mid\Delta$ and $\Delta\mid A^m$. Take a point $x\in L^\times$ where $A(y,y^B)$ vanishes and its logarithmic derivative is nonzero.

Put $y=x+s$ and consider

$$a(s,t)=A\big(x+s,(x+s)^B(1+t)\big)\in L[[s,t]].$$

Both torus coordinates are units. By the chain rule,

$$x\,a_s(0,0)=\big(X A_X+B Y A_Y\big)(x,x^B)\ne0.$$

The formal inverse function theorem gives a change of coordinates $(s,t)\leftrightarrow (u,t)$ with $u=a(s,t)$. Write the inverse as $s=\sigma(u,t)$. The discriminant of $P(y,y^B(1+t),Z)$ divides a unit times $u^m$ in these coordinates. It is therefore a power of $u$ times a unit. Apply the local theorem with $u=r^e$, leaving $t$ unchanged.

With $R=L[[r]]$ and $E=\operatorname{Frac}(R)$ as above, the resulting map

$$\eta\colon k[y]\longrightarrow R[[t]],\qquad y\longmapsto x+\sigma(r^e,t)$$

has injective reduction modulo $t$. Indeed $\sigma(u,0)$ has nonzero linear term, so $x+\sigma(r^e,0)$ is nonconstant and hence transcendental over the algebraically closed field $L$. Also $\eta(p)$ is a unit exactly when $p(x)\ne0$, by reduction modulo $(r,t)$. The transformed polynomial splits in $R[[t]][Z]$. Identifying $R$ with its image in $E$, these are precisely the hypotheses of [`movingSplit_of_coordinate`](Schinzel/ToricMovingCoordinate.lean). Its proof constructs the extension to $k(y)[[t]]$ and verifies integrality for every root in $E[[t]]$.

The moving coordinate matters. At a branch point, adjoining a fractional power of $y-x$ while fixing $y$ can leave poles in the coefficients of the transverse expansion. Using the local equation of the branch divisor as coordinate keeps its zero set fixed.

## What Lean proves from here

[`surfaceBounds_of_local_splitting`](Schinzel/ToricSplittingCriterion.lean) combines these three conclusions on the finite tower of ground fields. [`LocalSheets.contact`](Schinzel/ToricLocalSheets.lean) and [`sheet_approximation`](Schinzel/ToricApproximation.lean) supply the numerical lower bound on the contact divisor by an auxiliary polynomial argument. The [linked proof](scripts/witt-link/LinkedWitt.lean) then applies the section theorem and the arithmetic estimates. Removing the explicit hypotheses from that proof requires Lean proofs of the local assertions above or a separate proof of the surface estimate.
