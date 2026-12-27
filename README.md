# Formalization of `doi:10.1515/crelle-2019-0006`

> **Version formalized** · The [journal article](https://doi.org/10.1515/crelle-2019-0006), in the 39-page ahead-of-print version (2019). Page references follow that PDF. The article appeared in volume 764 (2020), pp. 71–109.

Lean 4 (`v4.37.0`) formalization of *Harnack inequalities for curvature flows in Riemannian and Lorentzian manifolds* by Paul Bryan, Mohammad N. Ivaki and Julian Scheuer.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *Harnack inequalities for curvature flows in Riemannian and Lorentzian manifolds*
- **Authors** · Paul Bryan, Mohammad N. Ivaki and Julian Scheuer
- **Source** · [arXiv:1703.07493v1](https://arxiv.org/abs/1703.07493v1) · *Journal für die reine und angewandte Mathematik* **764** (2020), 71–109 · [DOI 10.1515/crelle-2019-0006](https://doi.org/10.1515/crelle-2019-0006)
- **Copyright of the journal article** · © 2019 De Gruyter, as recorded in the ahead-of-print version.
- **Source paper license** · The preprint carries the [arXiv distribution license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/). The [journal article](https://www.degruyterbrill.com/document/doi/10.1515/crelle-2019-0006/html) carries the publisher’s copyright notice.
- **Adaptation** · The Lean proofs and this guide were prepared with AI assistance. The [formalization notes](#formalization-notes) explain where the Lean statements or proofs differ from the source.
- **Formalization license** · The repository specifies no separate license for the Lean code.

## Architecture

- [**Theorem 1.1**](HarnackFlows/Harnack/FlatModel.lean) treats anisotropic flows in Euclidean and Minkowski space. The [first note](#formalization-notes) explains the monotonicities at $p=-1$.
- [**Theorems 1.6 and 1.7**](HarnackFlows/Harnack/Geometric.lean) establish differential Harnack estimates for mean curvature flow in locally symmetric Einstein manifolds and for curvature flows in space forms. In [Theorem 5.4](HarnackFlows/Harnack/OpenStaticMean.lean) we assume that $M$ is compact, as in Theorem 1.6.
- [**Theorem 1.9**](HarnackFlows/Harnack/Expanding.lean) uses the polar motion to prove the pseudo-Harnack inequalities for expanding flows in the sphere and hyperbolic space.
- [**Theorem 1.10**](HarnackFlows/Harnack/Geometric.lean) proves the equivalence of the differential and integral Harnack inequalities.
- [**Equation (6.1)**](HarnackFlows/Intrinsic/SectionSix.lean) concerns cross curvature flow on a compact three-manifold without boundary. Both proofs assume local isometric embeddability in $\mathbb{R}^{3,1}$ at each positive time.

[HarnackFlows.lean](HarnackFlows.lean) imports the project. The [project metadata](formalization.yaml) identifies the journal version and lists the main Lean declarations.

## Source Correspondence

The declarations below belong to the namespace `HarnackFlows`. Page numbers refer to the 39-page ahead-of-print version.

<details>
<summary>Main declarations and hypotheses</summary>

- [Principal curvatures](HarnackFlows/Harnack/PrincipalSpeed.lean). The versions of Theorems 1.1, 1.7, 1.9, 5.6 and 5.9 with suffix `_principal` start with the scalar curvature function. `PrincipalSpeed.representation` constructs the operator in (2.6).
- Theorem 1.1 in [Euclidean](HarnackFlows/Harnack/Euclidean.lean) and [Minkowski](HarnackFlows/Harnack/Minkowski.lean) space, signed support function and anisotropy for $p\notin\lbrace 0,-1\rbrace$. `Hypersurface.theorem_1_1_euclidean` and `Hypersurface.theorem_1_1_minkowski`.
- [Remark 1.2](HarnackFlows/Harnack/Geometric.lean). Constant support weight, including translations. `Hypersurface.theorem_1_1_flat`.
- [Theorem 1.1, critical case](HarnackFlows/Harnack/Geometric.lean). The corrected monotonicities in [note 1](#formalization-notes). `Hypersurface.theorem_1_1_critical`.
- [Inverse concave case](HarnackFlows/Critical/Counterexample.lean) at $p=-1$. `Critical.Ellipsoid.theorem_1_1_i_counterexample` and `Critical.Ellipsoid.theorem_5_3_inverse_concave_counterexample`.
- [Inverse convex case](HarnackFlows/InverseConvex/Counterexample.lean) at $p=-1$. `InverseConvex.Axial.theorem_1_1_ii_counterexample` and `InverseConvex.Axial.theorem_5_3_inverse_convex_counterexample`.
- [Theorem 1.6](HarnackFlows/Harnack/Geometric.lean). Mean curvature flow of compact hypersurfaces in a locally symmetric Einstein manifold with nonnegative sectional curvature. `Hypersurface.theorem_1_6`.
- [Theorem 1.7](HarnackFlows/Harnack/Geometric.lean). Riemannian and Lorentzian space forms, with $\kappa_i\leq 1$ in the Lorentzian case. `Hypersurface.theorem_1_7`.
- [Remark 1.8](HarnackFlows/Harnack/OpenTime.lean). Parallel weights in space forms. `InteriorFamily.theorem_1_7`.
- [Theorems 1.9, 5.6 and 5.9](HarnackFlows/Harnack/Expanding.lean). Expanding flows in the sphere and horoconvex flows in hyperbolic space. `QuadricMotion.theorem_1_9`.
- [Theorem 1.10](HarnackFlows/Harnack/Geometric.lean). Equivalence of (1.5) and (1.6) for either sign of the speed. `Hypersurface.theorem_1_10`.
- [Theorem 2.3](HarnackFlows/Curvature/SmoothInvariants.lean). `Invariant.theorem_2_3` gives both differential formulas for the same smooth operator, including at repeated eigenvalues.
- [Theorems 4.1–4.3](HarnackFlows/Geometry/PolarDuality.lean). Polar duality for compact connected hypersurfaces of dimension at least two. `ConvexSlice.theorem_4_1`, `ConvexSlice.theorem_4_2`, `ConvexSlice.theorem_4_3`.
- [Theorem 5.3](HarnackFlows/Harnack/StaticFlatGeometry.lean). The flat estimates in (1.1), including the corrected critical case. `Hypersurface.theorem_5_3_euclidean` and `Hypersurface.theorem_5_3_minkowski`.
- [Theorem 5.4](HarnackFlows/Harnack/OpenStaticMean.lean). We assume that $M$ is compact, as in Theorem 1.6. See [note 3](#3-remark-18-and-theorem-54) for the Einstein term. `Hypersurface.theorem_5_4_constant_static` and `Hypersurface.theorem_5_4_weighted_static`.
- [Theorems 5.5 and 5.7](HarnackFlows/Harnack/OpenStaticSpaceForms.lean). Estimates in the parametrization (1.1) for complete connected solutions. `Hypersurface.theorem_5_5` and `Hypersurface.theorem_5_7`.
- [Theorem 5.6](HarnackFlows/Harnack/ExpandingComplete.lean) and [Theorem 5.9](HarnackFlows/Harnack/HyperbolicComplete.lean). Monotonicity in the parametrization (4.3). `QuadricMotion.theorem_5_6_complete` and `QuadricMotion.theorem_5_9_complete`.
- [Remark 5.8](HarnackFlows/Harnack/AncientMean.lean). Failure of the spherical bonus for ancient mean curvature flow in de Sitter space. `remark_5_8_ancient`.
- [Equation (6.1)](HarnackFlows/Intrinsic/SectionSix.lean). The proof via the Gauss curvature flow and Theorem 1.1. `CrossCurvature.eq_6_1_via_gauss_flow`. The [intrinsic proof](HarnackFlows/Intrinsic/CrossCurvature.lean) gives the same estimate under the same hypotheses on the open time interval.
- [Gauss curvature flow on a cover](HarnackFlows/Intrinsic/GaussRealization.lean). `CrossCurvature.gauss_flow_on_cover` constructs the immersion for the whole time interval. [`CrossCurvature.unique_embeddable`](HarnackFlows/Intrinsic/SectionSix.lean) proves forward uniqueness from any common positive time among locally embeddable solutions.
- [Integrable solutions](HarnackFlows/Intrinsic/Integrability.lean). The same estimate under the Codazzi condition in [Theorem 3.4.13 of the chapter](https://doi.org/10.1017/9781108884136.005). `CrossCurvature.theorem_3_4_13_open`.

</details>

<details>
<summary>§1 · The two parametrizations</summary>

[Hypersurface](HarnackFlows/Geometry/Hypersurface.lean) starts with a smooth codimension one family $x$ on $M\times(0,T)$, a smooth normal $\nu$ with $\bar g(\nu,\nu)=\sigma=\pm1$ and the positivity of $g$ and $h$. The proof uses the torsion free ambient connection to show that $h$ is symmetric. The inverse of $g$ gives the tangential projection, and the inverse of $h$ gives the vector field $V$ determined by $h(V,\cdot)=df$. Hence $h(V,V)=b(df,df)$ for $b=h^{-1}$.

[Geometric](HarnackFlows/Harnack/Geometric.lean) imposes (1.2) on the immersion. The normal component $f=-\bar g(\partial_t x,\nu)$ is smooth. In a [principal frame](HarnackFlows/Geometry/PrincipalFrames.lean), strict convexity gives $\kappa_i>0$, so $f$ has the sign of $p$ for the curvature powers. For Theorem 1.6, $H=\mathrm{tr}W=\sum_i \kappa_i>0$. This permits the construction of $h/f$ and supplies all the data used in [InteriorFamily](HarnackFlows/Geometry/Interior.lean).

The proof for a solution in the standard parametrization (1.2) has four steps.

1. [LabelFlow](HarnackFlows/Geometry/LabelFlow.lean) integrates $-V$ by the flow of a vector field on space-time. [Deck](HarnackFlows/Harnack/Deck.lean) proves completeness using a compact set of representatives when $M$ is noncompact. On the open interval, invariance of $h$ and $f$ implies equivariance of $V$.
2. [Pullback](HarnackFlows/Geometry/Pullback.lean) and [Relabel](HarnackFlows/Harnack/Relabel.lean) transport the metrics and the second fundamental form. Differentiating the relabeled immersion yields (1.1). Differentiating the speed yields (1.3). The map in the reverse direction and the inverse form $b$ are in [Standard](HarnackFlows/Harnack/Standard.lean).
3. [Power](HarnackFlows/Harnack/Power.lean) transports an orthonormal principal frame. [Support](HarnackFlows/Harnack/Support.lean) and [Original](HarnackFlows/Harnack/Original.lean) differentiate the affine position vector. With $s=\sigma\langle x,\nu\rangle$ one has $\dot{s}=-\sigma f$. The change $s\mapsto\sigma s$ accounts for the hypothesis $\sigma\varphi'\leq 0$.
4. [Localization](HarnackFlows/PDE/Localization.lean) constructs a smooth change of time that agrees with the identity near $[a,b]\subset(0,T)$ and takes values in $(0,T)$ everywhere. [OpenTime](HarnackFlows/Harnack/OpenTime.lean) applies the estimate at $t-a$ and lets $a\to 0^{+}$. At the critical exponent, one interval containing both times suffices. No smoothness at the initial time is used in this argument.

In the [flat models](HarnackFlows/Geometry/AffineMetric.lean) the Koszul formula on constant fields gives the ordinary derivative and zero curvature. [FlatModel](HarnackFlows/Harnack/FlatModel.lean) uses $x$ as the position vector and proves the two signs of $\sigma$. Parallel fields are constant, so a smooth positive function on the unit directions supplies the weight.

In [Euclidean space](HarnackFlows/Harnack/Euclidean.lean) the function $\psi$ is given on $\mathbb{S}^n$. Its radial extension is smooth away from the origin. In [Minkowski space](HarnackFlows/Harnack/Minkowski.lean) we write $\mathbb{H}^n$ as the graph $v\mapsto(\sqrt{1+\lVert v\rVert^2},v)$ and use $v$ as the global coordinate for the weight.

#### The compact quotient in Theorem 1.1

Let $G$ act by isometries on Minkowski space and preserve each image $x(M,t)$. On a complete connected spacelike hypersurface, [spatial projection](HarnackFlows/Geometry/SpacelikeGraph.lean) is a local diffeomorphism that increases lengths. Hence it is a covering of Euclidean space and is injective. For $B\in G$ this gives a unique label $L_t(y)$ with

$\displaystyle x(L_t(y),t)=B(x(y,t)).$

The inverse function theorem with the time coordinate included gives smoothness of $L_t$. Both velocities in (1.2) are normal. Differentiating the identity in time therefore gives $dx(\partial_t L_t)=0$. [ImageSymmetry](HarnackFlows/Geometry/ImageSymmetry.lean) proves that $L_t$ is a fixed diffeomorphism $L$. [SpacelikeQuotient](HarnackFlows/Harnack/SpacelikeQuotient.lean) proves that the projection onto the orbit space defined at one interior time is open. The hypothesis on this orbit space is compactness.

The fixed sign of the speed gives $\nu(Ly,t)=dB(\nu(y,t))$. [Symmetry](HarnackFlows/Harnack/Symmetry.lean) proves invariance of $f$ and $h$. [CompactQuotient](HarnackFlows/Harnack/CompactQuotient.lean) obtains a compact set of representatives by a finite subcover.

For [Remarks 1.3 and 1.4](HarnackFlows/Geometry/MinkowskiSupport.lean), a linear Lorentz isometry preserving a complete connected slice induces a smooth change of labels. Preservation of the future sheet fixes the sign of the transformed normal. Thus the support function descends to the quotient. It is positive when the slice lies in the interior of the future cone.

[Applications](HarnackFlows/PDE/Applications.lean) proves the expanding hyperboloid calculation of Remark 1.5, convergence to the light cone and the identities for homothetic solutions.

#### Theorem 1.10

[MoserHarnack](HarnackFlows/PDE/MoserHarnack.lean) and [Applications](HarnackFlows/PDE/Applications.lean) prove both implications between (1.5) and (1.6). The proofs `theorem_1_10_log_pos` and `theorem_1_10_log_neg` integrate $\log |f|$ along a space-time path as in (1.8). The action has an infimum for positive speed and a supremum for negative speed. For the converse one may prescribe the velocity of a short path at a given point and optimize the resulting quadratic expression.

The open-interval proof `theorem_1_10` uses an integrating factor and proves constancy of the sign by connectedness. [InteriorMoser](HarnackFlows/Harnack/InteriorMoser.lean) specializes it to the second fundamental form of the moving hypersurface. Theorem 1.6 then yields the time factor $\sqrt{b/a}\exp((a-b)\bar{R}/(n+1))$. [Comparison](HarnackFlows/Harnack/Comparison.lean) derives the power law equivalence and applies it to Theorem 1.1 for $p>-1$ and to Theorem 1.7. In the specialization following (1.6) on p. 7, the printed quotient inequality has the sign $\geq$. As in (1.5), this sign applies when $f>0$ and changes to $\leq$ when $f<0$. The Lean statement `theorem_1_10_power` multiplies by $f$ before stating the inequality. For $p<-1$ the differential inequality in Theorem 1.1 has the opposite sign from the lower bound required by (1.5).

</details>

<details>
<summary>§2 · Curvature functions</summary>

[OperatorFunctions](HarnackFlows/Curvature/OperatorFunctions.lean) works with a smooth representation $\Phi=\rho(p_1,\ldots,p_m)$ by power sums, as in (2.5). The corresponding power sums of an endomorphism $W$ are $\mathrm{tr}(W^k)$. Definition 2.12 includes this representation in the definition of a curvature function. [InvariantPolynomial](HarnackFlows/Curvature/InvariantPolynomial.lean) derives the power sum representation for symmetric polynomials from Newton’s identities. [DeterminantExample](HarnackFlows/Curvature/DeterminantExample.lean) proves the determinant formula in Example 2.2, including the factor $1/k!$.

For a smooth symmetric function $\Phi$ on an open permutation-invariant set $\Gamma$, [InvariantExtension](HarnackFlows/Curvature/InvariantExtension.lean) proves the representation cited on p. 13. The function $\rho$ is smooth on an open neighborhood of the image of $\Gamma$ under the first $n$ power sums. This includes spectra with repeated eigenvalues.

1. [InvariantInterpolation](HarnackFlows/Curvature/InvariantInterpolation.lean) expresses the differential of $\Phi$ in terms of the differentials of the power sums. Smooth division at coincident coordinates makes the coefficients smooth. [InvariantCommutation](HarnackFlows/Curvature/InvariantCommutation.lean) proves that the resulting differentiations commute.
2. [InvariantTaylor](HarnackFlows/Curvature/InvariantTaylor.lean) constructs Taylor polynomials in the power sums. On bounded sets [InvariantOrbit](HarnackFlows/Curvature/InvariantOrbit.lean) bounds the distance between two spectra, up to permutation, in terms of the distance between their power sums. This gives the estimates needed to compare Taylor polynomials at different centers.
3. [WhitneyWeights](HarnackFlows/Curvature/WhitneyWeights.lean) and [WhitneySeries](HarnackFlows/Curvature/WhitneySeries.lean) combine these polynomials into a smooth extension on compact sets. [InvariantLocal](HarnackFlows/Curvature/InvariantLocal.lean) and [InvariantDescent](HarnackFlows/Curvature/InvariantDescent.lean) localize the construction and glue the extensions.

[SmoothInvariants](HarnackFlows/Curvature/SmoothInvariants.lean) passes through the elementary symmetric functions and Newton’s identities as in (2.5). Substitution of traces gives (2.6). The trace formula in Theorem 2.3 holds on the whole open operator domain. At every real diagonalizable operator with spectrum in $\Gamma$, differentiation of the power sums and the chain rule give (2.7) in any matrix direction.

The derivatives can also be obtained directly. At each spectrum, [InvariantSecondJet](HarnackFlows/Curvature/InvariantSecondJet.lean) constructs a quadratic polynomial in the power sums with the same value and first two derivatives along every admissible smooth matrix family. [InvariantSecondFormula](HarnackFlows/Curvature/InvariantSecondFormula.lean) proves (2.7), including the smooth continuation of the divided difference. [InvariantForms](HarnackFlows/Curvature/InvariantForms.lean) and [InvariantSecondForms](HarnackFlows/Curvature/InvariantSecondForms.lean) give the first and second variations for bilinear forms. These arguments require no extension of $\rho$ to an open neighborhood.

At repeated eigenvalues the coefficient in (2.7) is half the second directional derivative along the difference of the two coordinate vectors. [OperatorFunctions](HarnackFlows/Curvature/OperatorFunctions.lean) also proves Proposition 2.9 and Remark 2.10. [Bilinear](HarnackFlows/Curvature/Bilinear.lean) treats the bilinear form formulation and the change of frame in Remark 2.14. [Examples](HarnackFlows/Curvature/Examples.lean) treats the trace, determinant and consecutive elementary symmetric quotients in Example 2.11. [DualOperator](HarnackFlows/Curvature/DualOperator.lean) uses Newton identities to construct the operator representing $\Phi_{\ast}(\kappa)=1/\Phi(\kappa^{-1})$ on the positive cone.

</details>

<details>
<summary>§3 · Evolution</summary>

[FlowCalculus](HarnackFlows/Geometry/FlowCalculus.lean) treats the affine connection, the tangential and normal decompositions and Lemmas 3.1–3.2. In (1.1) the normal is parallel along each time line. [EvolutionEqs](HarnackFlows/Geometry/EvolutionEqs.lean) proves Lemmas 3.3–3.6 by commuting covariant derivatives and differentiating the shape operator. The trace and second differential from §2 enter Lemma 3.7.

Write $c=\varphi(s)\psi$ and let $W$ denote the shape operator. Set $Y=x_{\ast}W^{-1}\mathrm{grad}_g c$. The general formula `SpeedData.lemma_3_7_master_evolution` contains the term

$\displaystyle \frac{1}{c}\overline{\mathrm{Rm}}(\dot x,Y,\nu,\dot x).$

The specialization `CurvatureSpeedFlow.lemma_3_7_master_evolution` proves (3.12) when this term vanishes. The distinction matters for footnote 8.

#### Parallel weights in Assumption 2.13(iv)

[UnitWeight](HarnackFlows/Geometry/UnitWeight.lean) extends $\psi$ from the spacelike and timelike unit vectors by $\psi(v)=\psi(v/\sqrt{|\bar g(v,v)|})$ for $\bar g(v,v)\ne 0$. [OpenTime](HarnackFlows/Harnack/OpenTime.lean) uses the original values on the unit bundle in `InteriorFamily.SpeedLaw.ofUnit`.

Let $S$ be a vector field along a curve and let $Z$ be the [vertical gradient](HarnackFlows/Geometry/VerticalDerivative.lean) of $\psi$. At a fixed time $t$ choose the [parallel field](HarnackFlows/Geometry/ParallelAlong.lean) $P$ with $P(t)=S(t)$. The connection terms cancel in the difference of the two derivatives at $t$. Since $\psi(P)$ is constant, [ParallelInvariance](HarnackFlows/Geometry/ParallelInvariance.lean) gives

$\displaystyle \frac{d}{dt}\psi(S(t))=\bar g\bigl(\bar\nabla_t S,Z(S(t))\bigr).$

If $S$ and $W$ are parallel, $\psi(S+sW)$ is constant along the curve for every fixed $s$. Differentiation in $s$ at zero gives constancy of $\bar g(W,Z(S))$. Hence $Z(S)$ is parallel. [Anisotropy](HarnackFlows/Geometry/Anisotropy.lean) applies these identities to the normal in (1.1).

The curvature commutator annihilates $\overline{\mathrm{Rm}}(U,V,\nu,Z)$ for the relevant directions and vertical gradient $Z$. In the evolution formula the slots occur in a different order. In `ProductCurvature.different_contractions` the pointwise curvature tensor of a product of two unit spheres and the weight $2+\lVert v_1\rVert^2/2$ yield zero for the first contraction and $144/625$ for the second with the indicated tangent vectors. This example tests the cancellation at one point. The existence of a global flow in the product is a separate question. [Paper](HarnackFlows/Harnack/Paper.lean) proves the required cancellation for the flat, space form and constant weight applications.

</details>

<details>
<summary>§4 · Polar hypersurfaces</summary>

#### The polar motion

[QuadricMotion](HarnackFlows/Geometry/QuadricMotion.lean) starts with the position $X$ and unit normal $Z$ of the original motion in a flat ambient space with scalar product $B$. The polar immersion has position $Z$ and normal $X$. Strict convexity implies that $dZ$ is injective. The images of $dX$ and $dZ$ coincide, hence the polar is spacelike.

[Quadric](HarnackFlows/Geometry/Quadric.lean), [QuadricLift](HarnackFlows/Geometry/QuadricLift.lean) and [QuadricConnection](HarnackFlows/Geometry/QuadricConnection.lean) construct the target quadric and its induced metric and prove the Gauss formula and the curvature identity. [PolarForms](HarnackFlows/Geometry/PolarForms.lean) and [PolarConstruction](HarnackFlows/Geometry/PolarConstruction.lean) construct the fundamental forms and the polar family on the open time interval.

[Polar](HarnackFlows/Geometry/Polar.lean) determines the tangential velocity from the derivative of the normal. [GaussMap](HarnackFlows/Geometry/GaussMap.lean) relates the two second fundamental forms, proves reciprocity of the principal curvatures and proves the equivalence of (4.3) and (4.4). [InteriorPolar](HarnackFlows/Harnack/InteriorPolar.lean) derives the dual velocity from (4.3). [Pseudo](HarnackFlows/Harnack/Pseudo.lean) uses horoconvexity to bound the polar principal curvatures from above by one.

For $-1\leq p<0$ the dual exponent is $-p$ and the coefficient in Theorem 1.9 is $p/((p-1)t)$. [Expanding](HarnackFlows/Harnack/Expanding.lean) uses the positive expansion rate $F^p$, the negative of the signed speed in the paper. The maximum principle applies on the compact parameter manifold. This argument requires only a polar immersion.

#### Global properties of the polar

The paper cites Gerhardt for Theorems 4.1–4.3. The Lean proof of strict support uses linear height functions on the compact connected parameter manifold. Here $n\geq 2$ as in the first paragraph of §1. At a point $z$, the height $y\mapsto B(X(y),Z(z))$ has Hessian $-h$ at $z$ by [ConvexSlice](HarnackFlows/Geometry/ConvexSlice.lean). In particular $z$ is a strict local maximum.

[HeightZeros](HarnackFlows/Geometry/HeightZeros.lean) treats the regular and critical zeros of a height. [HeightComponents](HarnackFlows/Geometry/HeightComponents.lean) and [PositiveHeights](HarnackFlows/Geometry/PositiveHeights.lean) track the connected components of its positive set as the direction varies. [GlobalSupport](HarnackFlows/Geometry/GlobalSupport.lean) rules out antipodal points and proves $B(X(y),Z(z))<0$ for $y\neq z$. [GaussRegularity](HarnackFlows/Geometry/GaussRegularity.lean) and [GlobalPolar](HarnackFlows/Geometry/GlobalPolar.lean) prove the regularity of the Gauss embedding and identify its image. Put $Q_\tau=\lbrace u\in A\colon B(u,u)=\tau\rbrace$ and $h(u)=\sup_{y\in M}B(X(y),u)$, where $A$ is the ambient vector space and $\tau=B(Z,Z)$. Then

$\displaystyle Z(M)=\lbrace u\in Q_\tau\colon h(u)=0\rbrace.$

[PolarSet](HarnackFlows/Geometry/PolarSet.lean) proves the same description on a time slice under the strict support and tangent space hypotheses. In the hyperbolic case [Achronal](HarnackFlows/Geometry/Achronal.lean) applies the mean value theorem and Darboux's theorem to exclude timelike curves between points of the polar.

[InducedConnection](HarnackFlows/Geometry/InducedConnection.lean) proves metric compatibility, vanishing torsion and the Gauss formula for the induced connection. When $Z$ is of class $C^2$, [PolarDuality](HarnackFlows/Geometry/PolarDuality.lean) interchanges $X$ and $Z$ and proves that the shape operators are inverses. For $X$ of class $C^{k+1}$ with $k\geq 2$, the Gauss map is a $C^k$ embedding. In Theorem 4.3 the chosen normal is future directed.

[ConvexBody](HarnackFlows/Geometry/ConvexBody.lean) gives another proof in all positive dimensions. It assumes that $X$ is injective and lies on the boundary of a convex cone with nonempty interior. The cone condition follows when the projective image is the boundary of a convex body in an affine chart. A supporting linear form gives the weak support inequality. Differentiating at a point of equality yields strict support away from the point of contact. The case $n=1$ uses this global convexity assumption.

For the remark following Theorem 4.2, [Beltrami](HarnackFlows/Geometry/Beltrami.lean) constructs the strictly convex body in the Klein model for $n\geq 2$. Its boundary is the projection of the original hypersurface. A Lorentz change of coordinates sending a point of the hyperboloid to $(1,0)$ puts the whole polar in $z^0>0$ precisely when the chosen point projects to the interior of the body.

</details>

<details>
<summary>§5 · Maximum principle and signs</summary>

[MainTheorems](HarnackFlows/Harnack/MainTheorems.lean) applies Lemma 5.1 to the pointwise evolution and proves the differential inequalities in Lemma 5.2. For $u=\dot{f}/f$ in (1.1), the test function is $q=t(u-\beta)+p/(p+1)$. [ParabolicMP](HarnackFlows/PDE/ParabolicMP.lean) proves the maximum principle, including the version on a compact set of representatives. For a solution of (1.1) on $(0,T)$, [restrict the flow](HarnackFlows/Harnack/OpenStatic.lean) to $[a,b]\subset(0,T)$, apply the estimate at $t-a$ and let $a$ decrease to zero. This uses no extension of the flow through either endpoint.

In [Theorem 5.3](HarnackFlows/Harnack/OpenStaticFlat.lean), an ambient isometry preserving all the spacelike slices induces a [fixed diffeomorphism](HarnackFlows/Harnack/OpenStaticQuotient.lean) of the parameter manifold. Indeed, the normal is parallel along each time line in (1.1). Differentiating the transformation rule for the normal shows that the velocity of the change of labels lies in the kernel of the Weingarten operator. Strict convexity makes this kernel trivial. Thus each value of $u$ is attained on a fixed compact set of representatives of the quotient.

Theorems 1.6, 1.7 and 1.9 assume compactness. For [Theorem 5.5](HarnackFlows/Harnack/OpenStaticSpaceForms.lean) and [Theorem 5.6](HarnackFlows/Harnack/ExpandingComplete.lean), completeness of one connected slice suffices. Indeed, the [Gauss equation](HarnackFlows/Geometry/MyersGauss.lean) and strict convexity give sectional curvature at least one for the induced metric. Since $n\geq 2$, [Bonnet–Myers](HarnackFlows/Geometry/Myers.lean) gives compactness. In Theorem 5.6 the complete metric is that of the original hypersurface.

For $f=\psi H^p$ with $p>0$, [WeightedPowers](HarnackFlows/Harnack/WeightedPowers.lean) carries the additional curvature term of §3 through (5.6) and (5.4) in both signatures. Write $C$ for the contraction of the curvature tensor before division by $\psi$. The right side of the lower bound for the parabolic operator on $q$ then contains $tC/\psi$. If $C\geq 0$, dropping this term gives the inequality in Lemma 5.2.

For $p\notin\lbrace 0,-1\rbrace$ the flat estimate in the standard parametrization has the form

$\displaystyle Q=\partial_t f-b(df,df)+\frac{p}{(p+1)t}f.$

One has $Q\geq 0$ for $p>-1$ and $Q\leq 0$ for $p<-1$ under the corresponding structural hypotheses. The sign of $f$ for $-1<p<0$ accounts for the reversal between the estimates for $u$ and $Q$.

#### Complete solutions of Theorems 5.7 and 5.9

For compact hypersurfaces the proof follows §5. For complete connected noncompact hypersurfaces, the following additional argument proves that the Weingarten operator is the identity on each slice. In [Theorem 5.7](HarnackFlows/Harnack/OpenStaticSpaceForms.lean) the normal is parallel along each time line in (1.1), so the [speed is independent of time](HarnackFlows/Harnack/ConstantCurvatureSpeed.lean). In [Theorem 5.9](HarnackFlows/Harnack/HyperbolicComplete.lean) the signed speed is the constant $-F(1,\ldots,1)^p$.

Fix a time. In the Lorentzian case, pass to the [simply connected cover](HarnackFlows/Geometry/LorentzCover.lean) of the hypersurface. On the direct sum of the ambient tangent bundle and a trivial line, define $D_U(Y,a)=(V,b)$ by

$V=\bar\nabla_U Y+aU,$

$b=U(a)-\bar g(U,Y).$

This connection is [flat](HarnackFlows/Geometry/LorentzParallel.lean) since the sectional curvature is one. A [parallel frame](HarnackFlows/Geometry/LorentzGlobal.lean) gives a [de Sitter immersion](HarnackFlows/Geometry/LorentzRealization.lean) with the same first and second fundamental forms.

Let $B$ be the ambient bilinear form, $X$ the position and $Z$ the unit normal. Put $L=X+Z$. Take $K=Z-X$ in [de Sitter space](HarnackFlows/Geometry/NullLorentz.lean) and $K=X-Z$ in [hyperbolic space](HarnackFlows/Geometry/NullMotion.lean). Both fields are null and $B(L,K)=-2$. In either case the curvature bound gives

$B(dL,dL)\geq g$ and $B(dL,dK)\leq 0$.

Suppose the second inequality is strict at $p$ in some direction. Use the [chart](HarnackFlows/Geometry/NullSlice.lean) of the projective null cone with pole $[K(p)]$ and put $r=-B(L,K(p))/2$. Along the lift of any straight line through the origin, $r^{-1/2}$ is [convex](HarnackFlows/Geometry/NullConvex.lean), with initial value one and initial derivative zero. Thus $r\leq 1$. The speed bound and completeness give a [section over the whole chart](HarnackFlows/Geometry/NullLift.lean).

In the chosen direction the second derivative of $r^{-1/2}$ is positive at zero. Hence $r^{-1/2}$ grows at least linearly along the ray. Its lift has [finite length](HarnackFlows/Geometry/NullTail.lean) and converges to a point over the pole. Since $n\geq 2$, small punctured balls in the other chart are connected. The inverse branch there [extends the section](HarnackFlows/Geometry/NullEnd.lean) across the pole. Its image is compact and open, contradicting connectedness and noncompactness. Thus $B(dL,dK)=0$, which [forces all principal curvatures to equal one](HarnackFlows/Geometry/NullRigidity.lean).

#### Critical case of Theorems 1.1 and 5.3 (pp. 4 and 34)

In (1.1) the quotient is $u=\dot f/f$. In the standard parametrization (1.2) it is $(\partial_t f-b(df,df))/f$. The [change of labels](HarnackFlows/Harnack/StandardSurface.lean) preserves both extrema.

The two examples below were constructed during the formalization.

**Inverse concave case.** Write $G(r)=1/F(r^{-1})$ for the speed as a function of the principal radii. For $1\leq\lambda\leq 3/2$ we require

$\displaystyle G(\lambda,1,1)=\frac43-\frac1{3\lambda}.$

To extend this prescription, let $x_i=1/r_i$ and put $D=\max(0,2\max_i x_i-\sum_i x_i)$. Define

$\displaystyle K=\frac{(\sum_i x_i)^2-2\sum_i x_i^2+D^2}{3x_1x_2x_3},$ $\displaystyle H=\frac54\Big(\sum_i x_i^{12}\Big)^{-1/12}.$

[Supporting planes](HarnackFlows/Critical/Support.lean) give concavity of $K$. When the $x_i$ are the sides of a triangle, the coefficients of a supporting plane are $2(1-\cos\theta_i)/3$, where $\theta_i$ is opposite $x_i$. Otherwise $K=4\min_i r_i/3$. The [power mean](HarnackFlows/Critical/PowerMean.lean) satisfies $H\leq 5\min_i r_i/4$.

Take a [smooth concave function](HarnackFlows/Critical/SmoothMinimum.lean) $h$ which equals the identity up to $1$, is nondecreasing and is constant from $21/20$ onwards. Set $G=Hh(K/H)$. The ratio $K/H$ is at least $16/15$ at a degenerate triangle and at most $1$ on the prescribed radii. Thus the transition preserves the prescribed speed and removes the nonsmoothness at a degenerate triangle. [ConcaveSpeed](HarnackFlows/Critical/ConcaveSpeed.lean) and [Representation](HarnackFlows/Critical/Representation.lean) prove strict monotonicity, inverse concavity of $F$ and the smooth representation (2.5) using the power sums of orders $1,2,3,12$.

Let $e$ be the axis, $v\in\mathbb{S}^3$ the normal and $y=\langle v,e\rangle^2$. The [support function](HarnackFlows/Critical/Profiles.lean) is

$\displaystyle s=\sqrt{a(1+\beta y)},$ $\displaystyle \beta=\tfrac12 e^{-8t/3},$ $\displaystyle a=e^{2t}(1+\beta)^{-1/4}.$

The [embedding](HarnackFlows/Critical/Parametrization.lean) is $X=(a/s)(v+\beta\langle v,e\rangle e)$. Its [principal radii](HarnackFlows/Critical/PrincipalRadii.lean) are $(a/s)(\lambda,1,1)$ with $\lambda=(1+\beta)/(1+\beta y)$. Hence $s_t=G$ and $f=-s_t$. The [fixed normal condition](HarnackFlows/Geometry/FixedNormal.lean) yields (1.1).

At a fixed normal, $\dot f/f$ attains its minimum at $y=0$. Substituting $\beta=9/20$ and then $\beta=2/5$ gives $27/29$ and $449/483$, respectively. Thus the infimum decreases. The Lean proof translates the time origin to an earlier interior time and [passes to (1.2)](HarnackFlows/Critical/Counterexample.lean).

**Inverse convex case.** For the second example take the [dual speed](HarnackFlows/InverseConvex/Speed.lean)

$\displaystyle G(r)=\frac{7}{24}\sum_{i=1}^3r_i+\frac{\sum_{i=1}^3r_i^2}{8\sum_{i=1}^3r_i}.$

Supporting planes give convexity, and the partial derivatives are positive on the positive cone. Again write $y=\langle v,e\rangle^2$. Starting at the unit sphere, choose $\varepsilon=10^{-7}$ and $\psi(v)=1+\varepsilon(12y+5y^2)$. For the support function $s(t,y)$ put

$\displaystyle r=s-2ys_y,$ $\displaystyle D=\frac{1-y}{3}(2s_y+4ys_{yy}),$ $\displaystyle L=r+D.$

The [principal radii](HarnackFlows/InverseConvex/AxialRadii.lean) are $r,r,r+3D$. Thus $G=L+D^2/(4L)$. At fixed normal the equation is

$\displaystyle s_t=\psi\left(L+\frac{D^2}{4L}\right),$ $\displaystyle s(0,y)=1.$

For this example Lean proves short-time existence directly. Expand in powers of $y/8$ and sum the uniform norms of the coefficients. The diagonal entry of $L$ in degree $n$ is $1-4n(n+1)/3$. Solving the [scalar equations](HarnackFlows/InverseConvex/Damping.lean) for the term $-4n(n+1)/3$ gives a [contraction](HarnackFlows/InverseConvex/Contraction.lean) for the remaining terms. The series can be [differentiated](HarnackFlows/InverseConvex/SeriesDerivatives.lean) to every order in $y$ for $|y|<2$. The [evolution equation](HarnackFlows/InverseConvex/Solution.lean) then gives [joint smoothness](HarnackFlows/InverseConvex/Smooth.lean) at positive times. Both radii stay positive for a common time interval. The [embedding](HarnackFlows/InverseConvex/Geometry.lean) is obtained from the support function.

At the initial sphere, $u=s_{tt}/s_t$ extends continuously to $t=0$. The initial value and the [right derivative at the equator](HarnackFlows/InverseConvex/Rise.lean) are

$\displaystyle u(0,y)=1+8\varepsilon-35\varepsilon y^2,$ $\displaystyle \partial_t^+u(0,0)=32\varepsilon^2.$

Thus $u(t_2,0)>1+8\varepsilon$ for small $t_2>0$. By [compactness](HarnackFlows/InverseConvex/Interior.lean) there is a time $0<t_1<t_2$ with $\sup_y u(t_1,y)<u(t_2,0)$. Both times are interior to the interval of the [geometric flow](HarnackFlows/InverseConvex/Counterexample.lean).

#### Einstein term in Theorem 1.6, Remark 1.8 and Theorem 5.4 (pp. 5–6 and 34)

[Mean](HarnackFlows/Harnack/Mean.lean) and [InteriorMean](HarnackFlows/Harnack/InteriorMean.lean) take $H=\mathrm{tr} W$. The unweighted calculation proves

$\displaystyle \partial_t H-b(dH,dH)-\tfrac{\bar{R}H}{n+1}+\tfrac{H}{2t}\geq 0.$

For $f=cH$ with constant $c>0$, time rescaling changes the coefficient of $f$ to $c\bar{R}/(n+1)$. For a variable weight with the curvature cancellation of §3, `theorem_5_4_mcf_einstein_of_bonus_le` allows any constant $\beta\leq\psi\bar{R}/(n+1)$ everywhere. On a compact hypersurface `theorem_5_4_mcf_einstein_anisotropic` takes the infimum of this expression.

For a general parallel weight on a compact hypersurface, the following correction to (5.7) uses the extra term from §3. Put $b_0=\psi\bar R/(n+1)$ and $V=x_{\ast}\mathrm{grad}_h f$. Let $Z$ be the tangential projection of the vertical gradient of $\psi$ and put $C=\overline{\mathrm{Rm}}(V,Z,\nu,V)$. For $0<a<t$, let $\beta$ be the minimum over $M\times[a,t]$ of

$\displaystyle b_0-\sqrt{\max\lbrace 0,-C/(2\psi)\rbrace}.$

At a spatial minimum of $u$ in (1.1), [WeightedMinimum](HarnackFlows/Harnack/WeightedMinimum.lean) proves

$\displaystyle \partial_t u\geq 2(u-b_0)^2+C/\psi.$

When $u\leq\beta$, the right side is at least $2(u-\beta)^2$. The [maximum principle](HarnackFlows/Harnack/WeightedEinstein.lean) and the [change of parameters](HarnackFlows/Harnack/WeightedGeometric.lean) give

$\displaystyle \frac{\partial_t f-b(df,df)}{f}\geq\beta-\frac{1}{2(t-a)}.$

If the position and normal extend smoothly in space and time through $t=0$ and the initial second fundamental form is positive definite, [WeightedInitialGradient](HarnackFlows/Harnack/WeightedInitialGradient.lean) extends the gradient to time zero. [WeightedInitial](HarnackFlows/Harnack/WeightedInitial.lean) proves that the minimum on $M\times[0,t]$ equals the infimum over $M\times(0,t]$. The estimate then holds with $a=0$.

The factor $c$ is necessary. For latitudes of the unit sphere, write $X(t,y)=(a(t),b(t)y)$ with $a'=cna$ and $b=\sqrt{1-a^2}$. Then $H=na/b$ and $u=c(n+H^2/n)$. For each $0<c<1$ the proof chooses a sufficiently late time and a sufficiently small positive height at that time. The resulting smooth solution satisfies

$\displaystyle t(u-n)+\tfrac{1}{2}<0,$ $\displaystyle t(u-cn)+\tfrac{1}{2}>0$

before extinction. [Round](HarnackFlows/Geometry/Round.lean) verifies the embedding, tangent map, normal, principal curvatures, velocity and lifetime in extrinsic coordinates. [RoundMotion](HarnackFlows/Geometry/RoundMotion.lean) and [QuadricSurface](HarnackFlows/Geometry/QuadricSurface.lean) lift the solution to a smooth family of embeddings into the unit sphere. [RoundExample](HarnackFlows/Harnack/RoundExample.lean) proves that the spatial gradient vanishes and verifies the weighted mean curvature flow in both (1.1) and (1.2). The theorem `Round.theorem_5_4_counterexample` proves both strict inequalities for this family.

#### Space forms and Remark 5.8

[Unweighted](HarnackFlows/Harnack/Unweighted.lean) constructs the constant parallel weight. It derives $h\leq g$ from $\kappa_i\leq 1$ in the Lorentzian case by expanding in an orthonormal principal frame. The space form inequalities follow from Theorems 5.5 and 5.7.

For Remark 5.8, [WeingartenTrace](HarnackFlows/Geometry/WeingartenTrace.lean) commutes the trace with covariant differentiation. [MeanEvolution](HarnackFlows/Geometry/MeanEvolution.lean) derives (5.8). In (1.1) the drift is $-V$. At a spatial maximum the drift vanishes, $\Delta H\leq 0$ and $H^2\leq n\lvert A\rvert^2$, so $\partial_t H-nH\leq -H^3/n$ in the original parametrization as well. Hence [the proposed inequality fails](HarnackFlows/Harnack/AncientMean.lean) whenever $t-s>n/(2H^2)$ at that maximum. An ancient solution admits arbitrarily early starting times $s$.

[DeSitter](HarnackFlows/Geometry/DeSitter.lean) also checks an explicit ancient family in extrinsic coordinates. Here $a=e^{nt}$, $b=\sqrt{1+a^2}$ and $\kappa=a/b$. The spherical term fails at time $t$ whenever the starting time $s$ satisfies $t-s>1/(2n\kappa(t)^2)$.

</details>

<details>
<summary>§6 · Cross curvature flow</summary>

[Equation (6.1)](HarnackFlows/Intrinsic/SectionSix.lean) holds on a compact boundaryless three-manifold with negative sectional curvature evolving by cross curvature flow, provided each positive-time metric is locally isometrically embeddable in $\mathbb{R}^{3,1}$. In any orthonormal frame, with $v=\sqrt{\det E}$ and $v_i=\nabla_i v$, the conclusion is

$\displaystyle \partial_t v-v^{-1}E^{ij}v_i v_j+\tfrac{3v}{4t}\geq 0.$

The proof starts with a local isometric immersion at a fixed time. The [Gauss and Codazzi equations](HarnackFlows/Intrinsic/GaussCodazzi.lean) and [negative sectional curvature](HarnackFlows/Intrinsic/Orientation.lean) give a choice of normal for which the shape operator $A$ is positive definite. Write $h=g(A\cdot,\cdot)$ and $K=\det A$. Lean proves [Andrews' observation](HarnackFlows/Intrinsic/Andrews.lean) and both [volume-form identities](HarnackFlows/Intrinsic/Volume.lean) on p. 37. In an orthonormal frame,

$\displaystyle E=\mathrm{adj}A,$ $\displaystyle \det E=K^2,$ $\displaystyle c=Kh.$

#### The proof through Theorem 1.1

Fix $s\in(0,t)$. On overlaps, the first fundamental form and the positive second fundamental form determine the local immersion up to an [affine Lorentz isometry](HarnackFlows/Intrinsic/Rigidity.lean). These isometries are locally constant on each overlap. The [transition maps](HarnackFlows/Intrinsic/ImmersionCover.lean) define a [cover](HarnackFlows/Intrinsic/DiscreteCover.lean) on which the local immersions at time $s$ agree. This cover can be disconnected.

The [moving frame equations](HarnackFlows/Intrinsic/MotionSystem.lean) determine the position, the normal and the tangent frame from their values at $s$. The [Gauss and Weingarten equations](HarnackFlows/Intrinsic/MotionRealization.lean) propagate along this system. [Equivariance](HarnackFlows/Intrinsic/Equivariance.lean) follows by uniqueness for the linear system. In particular the ambient isometries are independent of time. The resulting [Gauss curvature flow](HarnackFlows/Intrinsic/GaussRealization.lean) has velocity $K\nu$ and induces the lift of $g(t)$ for every $0<t<T$.

To compare two solutions agreeing at $s$, use the same immersion at that time. In the fixed normal parametrization the [maximum principle](HarnackFlows/Intrinsic/UniqueMotion.lean) applied to the difference of the support functions gives equality. Returning to the original labels gives [equality of the metrics](HarnackFlows/Intrinsic/Comparison.lean) for all later times in the common interval.

Since $K=v$, Theorem 1.1 with $p=3$ gives the [estimate on the quotient](HarnackFlows/Intrinsic/UniqueShift.lean) with $3v/(4(t-s))$ in place of $3v/(4t)$. The proof of `CrossCurvature.eq_6_1_via_gauss_flow` in [SectionSix](HarnackFlows/Intrinsic/SectionSix.lean) lets $s$ decrease to zero.

#### A second proof using the metric

In the [intrinsic proof](HarnackFlows/Intrinsic/CrossCurvature.lean), the [variation of the metric](HarnackFlows/Intrinsic/Variation.lean) gives

$\displaystyle D=\tfrac12 g^{-1}\partial_t g=KA,$ $\displaystyle K=(\det D)^{1/4},$ $\displaystyle A=K^{-1}D.$

Thus the [local shape operators agree](HarnackFlows/Intrinsic/Gluing.lean) on overlaps and vary smoothly in time. No family of immersions depending smoothly on time is assumed. Let $h(V,\cdot)=dK$ and $u=(\partial_t K-dK(V))/K$. Lean [differentiates the Gauss equation](HarnackFlows/Intrinsic/Commutation.lean) and derives the [evolution equation](HarnackFlows/Intrinsic/SpeedEvolution.lean) for $u$ under Gauss curvature flow. At a spatial minimum, $\partial_t u\geq 4u^2/3$. The [maximum principle](HarnackFlows/Intrinsic/Minimum.lean) gives $u\geq -3/(4t)$. The [gradient identity](HarnackFlows/Intrinsic/Einstein.lean) gives $dK(V)=K^{-1}E^{ij}\nabla_i K\nabla_j K$.

#### Comparison with the uniqueness argument on p. 38

See P. Bryan, M. Ivaki and J. Scheuer, [*Negatively Curved Three-Manifolds, Hyperbolic Metrics, Isometric Embeddings in Minkowski Space and the Cross Curvature Flow*](https://doi.org/10.1017/9781108884136.005), in *Differential Geometry in the Large* (2020), pp. 75–97. Equation (3.7) recovers the positive Weingarten operator from the Einstein endomorphism $\mathcal E$. Theorem 3.3.4 relates the Codazzi condition on $\mathcal O=\sqrt{\det\mathcal E}\thinspace \mathcal E^{-1}$ to the embedding of the universal cover. Lemma 3.4.4 proves that the induced metric under Gauss curvature flow solves cross curvature flow.

[IntrinsicShape](HarnackFlows/Intrinsic/IntrinsicShape.lean) proves (3.7) and the Codazzi condition from local isometric immersions at a single time. Conversely, [IntegrableGauss](HarnackFlows/Intrinsic/IntegrableGauss.lean) reconstructs the Gauss equation from $\mathcal O$ in dimension three. This gives a direct proof of [Theorem 3.4.13](HarnackFlows/Intrinsic/Integrability.lean) under the Codazzi condition at every positive time. It does not require the global embedding theorem. The chapter cites §6 of the Harnack paper for Theorem 3.4.13.

Theorem 3.4.5 concerns a **closed** three-manifold. To justify the step on p. 84 of the chapter, first use the [equivariant Gauss curvature flow of Andrews, Chen, Fang and McCoy](https://maths-people.anu.edu.au/~andrews/Spacelike.pdf). Its induced metric is invariant under the deck transformations and descends to the closed base. There it solves the same flow as the prescribed metric and has the same initial value. For strictly negatively curved metrics, [Kotschwar, Theorem 15](https://arxiv.org/pdf/1501.00213#page=17), gives equality on each common closed time interval. No uniqueness theorem on the noncompact universal cover is needed.

An earlier [conditional proof](HarnackFlows/Harnack/CompactQuotient.lean) takes the equivariant motion and `XCFUniqueness` as hypotheses. It verifies the equation for the [induced metric](HarnackFlows/Harnack/Realization.lean) and [descends it](HarnackFlows/Harnack/Cover.lean) to the base. [Verify.lean](Verify.lean) checks that neither proof of (6.1) above depends on this general uniqueness statement. It also checks that the proof through Theorem 1.1 is independent of the intrinsic estimate.

</details>

<a name="comments-on-the-paper"></a>

## Formalization Notes

### 1. Theorems 1.1 and 5.3 at $p=-1$

The two extrema appear to have been interchanged on pp. 4 and 34. For $p=-1$ and $\varphi=1$, the factor $1/f$ in (3.12) is negative since $f=-\psi/F$. Applying the [maximum principle](HarnackFlows/Harnack/OpenTime.lean) gives the following statements for $u=(\partial_t f-b(df,df))/f$ in (1.2).

- If $F$ is inverse concave, $\sup u$ is nonincreasing.
- If $F$ is inverse convex, $\inf u$ is nondecreasing.

The [ellipsoids](HarnackFlows/Critical/Counterexample.lean) and the [axially symmetric flow](HarnackFlows/InverseConvex/Counterexample.lean) give counterexamples to the printed monotonicities. This correction concerns only $p=-1$.

### 2. Lemma 3.7 and footnote 8

Let $c=\varphi(s)\psi(\nu)$. The first equality in footnote 8 (p. 25) omits the spatial derivative of $c$. Indeed, in Remark 2.14(iii) we compute $f'$ by differentiating $f=\mathrm{sgn}(p)cF^p$ with respect to the Weingarten operator, keeping $c$ fixed. For any tangent vector $X$ and any $g$-orthonormal frame $(e_i)$, the [product rule](HarnackFlows/Geometry/EvolutionEqs.lean#L1186-L1204) yields

$\displaystyle \sum_i(\nabla_X h)(e_i,f'(e_i))=d_h f(\nabla_X h)$ $\displaystyle =cX\left(\frac{f}{c}\right)=X(f)-\frac{f}{c}X(c).$

Since the contraction in part (ii) is a trace, in footnote 8 we should set $j=i$ and sum over $i$ alone.

Let $V$ be the gradient of $f$ with respect to $h$. By (3.1), we have $x_{\ast}V=-\sigma f\nu-\dot{x}$. Thus, with $Y=x_{\ast}(\mathrm{grad}_h c)$, the [corrected sum in footnote 8](HarnackFlows/Geometry/EvolutionEqs.lean#L2122-L2142) equals

$\displaystyle \overline{\mathrm{Rm}}\left(\dot{x},x_{\ast}V-\frac{f}{c}Y,\nu,\dot{x}\right)$ $\displaystyle =-\sigma f\thinspace\overline{\mathrm{Rm}}(\dot{x},\nu,\nu,\dot{x})$ $\displaystyle -\frac{f}{c}\thinspace\overline{\mathrm{Rm}}(\dot{x},Y,\nu,\dot{x}).$

Since the trace in part (ii) occurs with the factor $-1/f$, the missing term on the right-hand side of [(3.12)](HarnackFlows/Geometry/EvolutionEqs.lean#L1565-L1605) is

$\displaystyle +\frac{1}{c}\thinspace\overline{\mathrm{Rm}}(\dot{x},Y,\nu,\dot{x}).$

The correction does not affect Theorems 1.1, 1.6, 1.7 or 1.9. Indeed, the ambient space in Theorem 1.1 is flat. In Theorems 1.6 and 1.7 as well as in the polar flow used to prove Theorem 1.9, we have $c\equiv 1$.

For the speeds in Remark 1.8, we have $c=\psi(\nu)$. Since $\psi$ is [invariant under parallel transport](HarnackFlows/Geometry/Anisotropy.lean#L174-L187),

$\displaystyle \overline{\mathrm{Rm}}(\dot{x},x_{\ast}X,\nu,Y)=0$

for every tangent vector $X$. Taking $X=V$ and using (3.1) and the [symmetries of the curvature tensor](HarnackFlows/Geometry/Anisotropy.lean#L189-L214), we obtain

$\displaystyle \overline{\mathrm{Rm}}(\dot{x},Y,\nu,\dot{x})$ $\displaystyle =\overline{\mathrm{Rm}}(x_{\ast}V,Y,\nu,x_{\ast}V).$

The last term [vanishes in a space form](HarnackFlows/Geometry/Anisotropy.lean#L218-L241) since $x_{\ast}V$ and $Y$ are tangent. In the [pointwise example on the product of two unit spheres](HarnackFlows/Geometry/Anisotropy.lean#L273-L317), we have $\overline{\mathrm{Rm}}(\dot{x},x_{\ast}X,\nu,Y)=0$ for every $X$, whereas

$\displaystyle \overline{\mathrm{Rm}}(\dot{x},Y,\nu,\dot{x})=\frac{144}{625}.$

For $f=\psi(\nu)H$, the [estimate for Theorem 5.4](#3-remark-18-and-theorem-54) includes the additional curvature term.

### 3. Remark 1.8 and Theorem 5.4

Theorem 1.6 (p. 5) assumes that $M$ is compact. We use the same hypothesis in [Theorem 5.4](HarnackFlows/Harnack/OpenStaticMean.lean) (p. 34), where the proof applies the maximum principle to (5.4) without restating compactness.

Equation (5.7) contains $u-\bar{R}/(n+1)$. For $f=cH$ with constant $c>0$ the [correct expression](HarnackFlows/Harnack/OpenStaticMean.lean) is $u-c\bar{R}/(n+1)$. For every $0<c<1$, [round spheres](HarnackFlows/Harnack/RoundExample.lean) violate the inequality with the printed coefficient. [Theorem 1.6](HarnackFlows/Harnack/InteriorMean.lean) has $c=1$ and holds as stated. For a variable parallel weight, the [weighted estimate](HarnackFlows/Harnack/WeightedInitial.lean) includes the curvature term from Lemma 3.7. The discussion of §5 above explains the choice of coefficient.

### 4. The uniqueness argument in §6

The paper invokes Buckland’s uniqueness theorem to identify the flow before applying Theorem 1.1. [Lemma 3.4.4 of Bryan, Ivaki and Scheuer](https://doi.org/10.1017/9781108884136.005) gives the equation for the induced metric. Lean [constructs the Gauss curvature flow on a cover](HarnackFlows/Intrinsic/GaussRealization.lean) and proves [forward uniqueness](HarnackFlows/Intrinsic/SectionSix.lean) within the locally embeddable class from a common positive time. This suffices for (6.1). The general initial value uniqueness theorem is outside the scope of this argument.

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

1. `lake exe cache get`
2. `lake build HarnackFlows`
3. `lake env lean Verify.lean`

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins [PaperLib](https://github.com/google-deepmind/formal-papers), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [mathlib](https://github.com/leanprover-community/mathlib4).

[Verify.lean](Verify.lean) checks that [HarnackFlows.lean](HarnackFlows.lean) imports all 248 modules listed in the audit. It checks the axiom dependencies of 6,168 theorem declarations, traces 161 main proofs and verifies the compactness hypothesis in Theorems 1.6 and 5.4. The library contains 55,120 lines of Lean, including the root module. There are no `sorry`, `admit` or custom axioms. The only axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.

<details>
<summary>Inspect the theorem statements and axioms in Lean</summary>

`import HarnackFlows`<br>
`open HarnackFlows`<br>
`#check Invariant.power_sum_representation`<br>
`#check Invariant.theorem_2_3`<br>
`#check PrincipalSpeed.representation`<br>
`#check Hypersurface.theorem_1_1_euclidean_principal`<br>
`#check Hypersurface.theorem_1_1_minkowski_principal`<br>
`#check Hypersurface.theorem_1_7_principal`<br>
`#check QuadricMotion.theorem_1_9_principal`<br>
`#check Hypersurface.theorem_1_1_euclidean`<br>
`#check Hypersurface.theorem_1_1_minkowski`<br>
`#check Hypersurface.theorem_1_1_critical`<br>
`#check Critical.Ellipsoid.theorem_1_1_i_counterexample`<br>
`#check Critical.Ellipsoid.theorem_5_3_inverse_concave_counterexample`<br>
`#check InverseConvex.Axial.theorem_1_1_ii_counterexample`<br>
`#check InverseConvex.Axial.theorem_5_3_inverse_convex_counterexample`<br>
`#check Hypersurface.theorem_1_6`<br>
`#check Hypersurface.theorem_1_7`<br>
`#check QuadricMotion.theorem_1_9`<br>
`#check Hypersurface.theorem_1_10`<br>
`#check ConvexSlice.polar_set`<br>
`#check ConvexSlice.theorem_4_2`<br>
`#check CrossCurvature.gauss_flow_on_cover`<br>
`#check CrossCurvature.unique_embeddable`<br>
`#check CrossCurvature.eq_6_1_via_gauss_flow`<br>
`#check CrossCurvature.eq_6_1_intrinsic_open`<br>
`#check Hypersurface.theorem_5_4_weighted_from_zero`<br>
`#check Round.theorem_5_4_counterexample`<br>
`#check Hypersurface.theorem_5_3_euclidean`<br>
`#check Hypersurface.theorem_5_3_minkowski`<br>
`#check Hypersurface.theorem_5_4_constant_static`<br>
`#check Hypersurface.theorem_5_4_weighted_static`<br>
`#check Hypersurface.theorem_5_4_weighted_static_from_zero`<br>
`#check Hypersurface.theorem_5_5`<br>
`#check Hypersurface.theorem_5_7`<br>
`#check QuadricMotion.theorem_5_9_complete`<br>
`#check Null.Slice.vanish`<br>
`#check QuadricMotion.theorem_5_6_complete`<br>
`#check Invariant.eq_2_7`<br>
`#check CrossCurvature.rootDet_spec_open`<br>
`#check CrossCurvature.theorem_3_4_13_open`<br>
`#check remark_5_8_ancient`<br>
`#print axioms Round.remark_1_8_round_counterexample`

</details>
