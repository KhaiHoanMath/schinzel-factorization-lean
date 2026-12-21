# The local proof of the surface estimate

[Schinzel.surfaceBounds](Schinzel/ToricAbhyankarJung.lean) proves the geometric estimate for all dimensions and every ground field of characteristic zero. The local argument has two parts. First one proves the Abhyankar–Jung theorem in two variables. One then uses it at a corner, at the two ends of a graph, and at its transverse intersections with the branch divisor.

The [tower](Schinzel/ToricLocalCriterion.lean) begins with the algebraic closure of the coefficient field. Each succeeding field is a rational function field in one more variable. Work over any one of these fields $k$ and put $L=\overline{k}$. The parameters may depend on the point.

## The two-variable Abhyankar–Jung theorem

Let $H\in L[[u,v]][Z]$ be monic of degree $d$ and suppose

$$\operatorname{disc}_Z H=u^a v^b U,\qquad U(0,0)\ne0.$$

Then $H$ splits after $u=r^e$, $v=s^e$ for some $e>0$. For the classical theorem see A. Parusiński and G. Rond, [*The Abhyankar–Jung Theorem*, Theorem 1.3](https://arxiv.org/pdf/1103.2559#page=1). The Lean proof of [Toric.abhyankar_jung](Schinzel/ToricAbhyankarJung.lean) works directly with arbitrary monic polynomials in two base variables. Its main step is to recover integral coefficients from two iterated series expansions.

### Splitting in two orders

[Newton–Puiseux in one variable](Schinzel/ToricPuiseux.lean) follows by induction on degree. Translate to kill the coefficient of $Z^{d-1}$. Unless the equation is $Z^d$, the least ratio of the order of a lower coefficient to its distance from the leading term gives a rescaling after a power substitution. The normalized polynomial has a lower unit coefficient. In degree at least two its reduction must have two distinct roots, since a pure power $(Z-c)^d$ with vanishing trace forces $c=0$. Lift a coprime factorization by Hensel's lemma and apply induction to the two factors.

Apply this result in $u$ over an algebraic closure of $L((v))$. A [single finite extension](Schinzel/ToricAJFinite.lean) contains all the coefficients of all the roots. Indeed, for each pair of distinct series roots choose one coefficient distinguishing them. Every automorphism fixing those finitely many coefficients fixes every root. A second application of Newton–Puiseux to an integral primitive element of this extension [realizes it](Schinzel/ToricPuiseuxEmbed.lean) inside a ramified Laurent series field.

Repeat in the opposite order. By [taking a common multiple](Schinzel/ToricAJCommon.lean), we obtain the same polynomial $P=H(r^e,s^e,Z)$ split over both

$$A=L((s))[[r]],\qquad B=L((r))[[s]].$$

It remains to exclude poles in the coefficients. Matching the two lists of roots term by term would already presuppose that this problem had been solved.

### Descent by differentiation

Write $R=L[[r,s]]$, $\Delta=\operatorname{disc}_Z P$, and $D=\partial/\partial r$. This derivation [acts on both rings](Schinzel/ToricAJCompatible.lean), on the outer variable in $A$ and on the coefficient field in $B$. For each $n\ge0$ there are a polynomial $q\in R[Z]$ and an integer $m\ge0$ such that for every root $z$ in either ring,

$$q(z)=\Delta^m D^n z.$$

Indeed, implicit differentiation and a Bézout identity for $P,P_Z$ clear the denominator in the first derivative. [Induction](Schinzel/ToricAJDerivative.lean) gives the same assertion in every order.

Consider the [monic norm polynomial](Schinzel/ToricAJNorm.lean)

$$N(W)=\operatorname{Res}_Z(P(Z),W-q(Z))\in R[W].$$

In each splitting it is the product of the factors $W-q(z)$. Thus its coefficient of $W^j$ is divisible by $\Delta^{m(d-j)}$ in both $A$ and $B$, for $0\le j\le d$. Since $\Delta$ is a monomial times a unit, the first divisibility forces the required order in $r$, and the second forces the required order in $s$. [Together](Schinzel/ToricAJIntersection.lean) they give divisibility in $R$. Consequently

$$\Delta^{-md}N(\Delta^m W)\in R[W]$$

is monic and [annihilates](Schinzel/ToricAJIntegral.lean) $D^n z$.

Now take $z=\sum_i c_i(s)r^i\in A$. Setting $r=0$ gives a monic equation for $n!c_n(s)$ over $L[[s]]$. This ring is integrally closed in $L((s))$ and $n!$ is a unit. Therefore every $c_n$ belongs to $L[[s]]$. [All roots descend](Schinzel/ToricAJBoth.lean), which proves the theorem.

### Ramification along one axis

**If $b=0$, one can keep $v$ unchanged.** Indeed, replacing $s$ by $\zeta s$ for an $e$-th root of unity permutes the roots and fixes their reductions modulo $s$. Two distinct roots with equal reductions would force $s$ to divide the discriminant. Thus every root is invariant and only exponents divisible by $e$ occur in $s$. [IntermediateStandardAJ.lean](Schinzel/IntermediateStandardAJ.lean) carries out this descent. For simultaneous ramification, [ToricAJTwoParameters.lean](Schinzel/ToricAJTwoParameters.lean) also shows that one may take $e=d!$.

## 1. The corner

The condition [`GeometricBranch`](Schinzel/ToricSplittingCriterion.lean) asks for one formal root of an [irreducible local equation](Schinzel/IntermediateIrreducibleAJ.lean) of degree at least three, under the displayed normal-crossing condition and in the absence of a simple residual root. Apply the preceding result and choose any root. If a variable did not need ramification, substituting its $e$-th power as well gives exactly the simultaneous expansion in `SeriesRoot`.

The bound on the ramification index is a separate deduction in Lean. The orbit of one root under the two groups of roots of unity has size at most the degree. The exponent of the quotient by its stabilizer divides the orbit size. [IntermediatePuiseuxDegree.lean](Schinzel/IntermediatePuiseuxDegree.lean) and [IntermediateBoundedSheet.lean](Schinzel/IntermediateBoundedSheet.lean) use this to produce a sheet with index at most the degree. The bound concerns one sheet, even when a common index for all sheets is larger.

## 2. Zero and infinity

For [`TwoEndSplitting`](Schinzel/ToricLocalSplitting.lean) let $P(y,t,Z)$ be monic of degree $d$ in $Z$, with coefficients in $k[y,t]$. Write $D=\operatorname{Res}_Z(P,P_Z)$. It agrees with the discriminant up to sign. The hypothesis `PreservesSupport` says that every power of $y$ occurring in $D$ occurs in $D(y,0)$. In particular, if the smallest and largest exponents are $a$ and $b$, the coefficients at both ends are units in $L[[t]]$. The two local conditions are proved in [ToricVerticalEnds.lean](Schinzel/ToricVerticalEnds.lean).

[At zero](Schinzel/ToricAJZero.lean), $D(y,t)=y^a U(y,t)$ with $U(0,0)\ne0$. Apply the local theorem keeping $t$ unchanged. For $y=r^e$, the roots lie in $L[[r,t]]=L[[r]][[t]]$. Put $R=L[[r]]$ and $E=\operatorname{Frac}(R)$. The embedding $k(y)\to E$ is injective because $r$ is transcendental over $k$. For $p\in k[y]$, the element $p(r^e)$ is a unit of $R$ exactly when $p(0)\ne0$. These are the place and the splitting required by [`SplitAtZero`](Schinzel/ToricEndSplitting.lean). Every root in $E[[t]]$ occurs among the displayed roots, by evaluating the product of the linear factors in a domain.

[At infinity](Schinzel/ToricAJInfinity.lean), set $v=y^{-1}$. Choose an integer $M\ge0$ at least as large as every $y$-degree of the coefficients of $P$, and enlarge it so that $Md(d-1)\ge b$. The polynomial

$$Q(v,t,W)=v^{Md}P(v^{-1},t,v^{-M}W)$$

is monic in $W$ with coefficients in $k[v,t]$. Its discriminant is, up to sign,

$$v^{Md(d-1)-b}\big(v^b D(v^{-1},t)\big).$$

The factor in parentheses is a unit at $(0,0)$. After $v=r^e$ the roots of $Q$ lie in $R[[t]]$. Thus every root of $P$ in $E[[t]]$ has all its coefficients in $v^{-M}R$, with the same $M$ in every transverse order. For $p\ne0$ the element $v^{\deg p}p(v^{-1})$ is a unit, with residue the leading coefficient of $p$. This gives `InfinityPlace` and the uniform bound in `SplitAtInfinity`.

## 3. A transverse intersection

In [`CrossingSplitting`](Schinzel/ToricMovingSplit.lean) let $q$ be the Laurent equation, $P$ its monic polynomial model, and $\Delta=\operatorname{Res}_Z(q,q_Z)$. Thus the roots of $P$ are obtained from those of $q$ by scaling by a Laurent unit. On the torus the derivative resultants of the two equations differ by a unit. Let $A\mid\Delta$ and $\Delta\mid A^m$. Take a point $x\in L^\times$ where $A(y,y^B)$ vanishes and the Euler derivative $y\,(d/dy) A(y,y^B)$ is nonzero.

Put $y=x+s$ and consider

$$a(s,t)=A\big(x+s,(x+s)^B(1+t)\big)\in L[[s,t]].$$

Both torus coordinates are units. By the chain rule,

$$x\,a_s(0,0)=\big(X A_X+B Y A_Y\big)(x,x^B)\ne0.$$

[The inverse construction](Schinzel/ToricInverse.lean) gives a change of coordinates $(s,t)\leftrightarrow (u,t)$ with $u=a(s,t)$. Write the inverse as $s=\sigma(u,t)$. The discriminant of $P(y,y^B(1+t),Z)$ divides a unit times $u^m$ in these coordinates. It is therefore a power of $u$ times a unit. Apply the local theorem with $u=r^e$, leaving $t$ unchanged.

With $R=L[[r]]$ and $E=\operatorname{Frac}(R)$ as above, the resulting map

$$\eta\colon k[y]\longrightarrow R[[t]],\qquad y\longmapsto x+\sigma(r^e,t)$$

has injective reduction modulo $t$. Indeed $\sigma(u,0)$ has nonzero linear term, so $x+\sigma(r^e,0)$ is nonconstant and hence transcendental over the algebraically closed field $L$. Also $\eta(p)$ is a unit exactly when $p(x)\ne0$, by reduction modulo $(r,t)$. The transformed polynomial splits in $R[[t]][Z]$. Identifying $R$ with its image in $E$, these are precisely the hypotheses of [`movingSplit_of_coordinate`](Schinzel/ToricMovingCoordinate.lean). Its proof constructs the extension to $k(y)[[t]]$ and verifies integrality for every root in $E[[t]]$.

The [transverse splitting proof](Schinzel/ToricMovingVertical.lean) uses a [simple-root lifting argument](Schinzel/ToricNonmonic.lean) adapted from Johan Commelin’s [Newton iteration in mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Henselian.lean). No monicity of the equation for the coordinate is required.

The moving coordinate matters. At a branch point, adjoining a fractional power of $y-x$ while fixing $y$ can leave poles in the coefficients of the transverse expansion. Using the local equation of the branch divisor as coordinate keeps its zero set fixed.

## From local splitting to Theorem A

[The three local deductions](Schinzel/ToricAbhyankar.lean) apply at every stage of the finite tower. [LocalSheets.contact](Schinzel/ToricLocalSheets.lean) and [sheet_approximation](Schinzel/ToricApproximation.lean) give the required lower bound on the contact divisor. The [surface argument](RESULTS.md#the-surface-estimate) supplies the geometric sections. Finally, [the linked theorem](scripts/witt-link/LinkedWitt.lean) combines these sections with the arithmetic estimates over number fields.
