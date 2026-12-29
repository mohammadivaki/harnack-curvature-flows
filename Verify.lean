import HarnackFlows

/-!
Run with `lake env lean Verify.lean`.
Check that the root imports every source file, audit every declaration, and trace the principal results through the proof.
The types of the theorems record the geometric hypotheses.
-/

open Lean

private def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleFor? n with
  | none => false
  | some m => (`HarnackFlows).isPrefixOf m

private partial def dependencies (env : Environment) (n : Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n then return seen
  if !inProject env n then return seen.insert n
  let some decl := env.find? n | return seen
  let mut result := seen.insert n
  for d in decl.getUsedConstantsAsSet do
    result := dependencies env d result
  return result

private def hasCompactInstance : Expr → Bool
  | .forallE _ dom body info =>
    (info == .instImplicit && dom.isAppOf ``CompactSpace) || hasCompactInstance body
  | _ => false

private def modules : List Name := [
  `HarnackFlows.Critical.ConcaveSpeed,
  `HarnackFlows.Critical.Cosines,
  `HarnackFlows.Critical.Counterexample,
  `HarnackFlows.Critical.Ellipsoid,
  `HarnackFlows.Critical.Parametrization,
  `HarnackFlows.Critical.PowerMean,
  `HarnackFlows.Critical.PrincipalRadii,
  `HarnackFlows.Critical.Profiles,
  `HarnackFlows.Critical.Representation,
  `HarnackFlows.Critical.SmoothMinimum,
  `HarnackFlows.Critical.Support,
  `HarnackFlows.Critical.UnitSphere,
  `HarnackFlows.Curvature.Bilinear,
  `HarnackFlows.Curvature.DeterminantExample,
  `HarnackFlows.Curvature.DualOperator,
  `HarnackFlows.Curvature.Examples,
  `HarnackFlows.Curvature.InvariantCommutation,
  `HarnackFlows.Curvature.InvariantDescent,
  `HarnackFlows.Curvature.InvariantDivision,
  `HarnackFlows.Curvature.InvariantEstimate,
  `HarnackFlows.Curvature.InvariantExtension,
  `HarnackFlows.Curvature.InvariantForms,
  `HarnackFlows.Curvature.InvariantImage,
  `HarnackFlows.Curvature.InvariantInterpolation,
  `HarnackFlows.Curvature.InvariantJet,
  `HarnackFlows.Curvature.InvariantLocal,
  `HarnackFlows.Curvature.InvariantOperator,
  `HarnackFlows.Curvature.InvariantOrbit,
  `HarnackFlows.Curvature.InvariantPolynomial,
  `HarnackFlows.Curvature.InvariantSecondForms,
  `HarnackFlows.Curvature.InvariantSecondFormula,
  `HarnackFlows.Curvature.InvariantSecondJet,
  `HarnackFlows.Curvature.InvariantSmooth,
  `HarnackFlows.Curvature.InvariantTaylor,
  `HarnackFlows.Curvature.InvariantTaylorBound,
  `HarnackFlows.Curvature.InvariantTaylorHigher,
  `HarnackFlows.Curvature.OperatorFunctions,
  `HarnackFlows.Curvature.SmoothInvariants,
  `HarnackFlows.Curvature.WhitneyData,
  `HarnackFlows.Curvature.WhitneyRadius,
  `HarnackFlows.Curvature.WhitneySeries,
  `HarnackFlows.Curvature.WhitneySeriesBounds,
  `HarnackFlows.Curvature.WhitneyWeights,
  `HarnackFlows.Curvature.WhitneyWeightsBound,
  `HarnackFlows.Curvature.WhitneyWeightsNet,
  `HarnackFlows.Geometry.Achronal,
  `HarnackFlows.Geometry.AffineMetric,
  `HarnackFlows.Geometry.Anisotropy,
  `HarnackFlows.Geometry.Beltrami,
  `HarnackFlows.Geometry.ConvexBody,
  `HarnackFlows.Geometry.ConvexSlice,
  `HarnackFlows.Geometry.DeSitter,
  `HarnackFlows.Geometry.EvolutionEqs,
  `HarnackFlows.Geometry.FixedNormal,
  `HarnackFlows.Geometry.FlowCalculus,
  `HarnackFlows.Geometry.GaussMap,
  `HarnackFlows.Geometry.GaussRegularity,
  `HarnackFlows.Geometry.GlobalPolar,
  `HarnackFlows.Geometry.GlobalSupport,
  `HarnackFlows.Geometry.HeightComponents,
  `HarnackFlows.Geometry.HeightZeros,
  `HarnackFlows.Geometry.Hypersurface,
  `HarnackFlows.Geometry.ImageSymmetry,
  `HarnackFlows.Geometry.InducedConnection,
  `HarnackFlows.Geometry.Interior,
  `HarnackFlows.Geometry.LabelFlow,
  `HarnackFlows.Geometry.LorentzCover,
  `HarnackFlows.Geometry.LorentzFrame,
  `HarnackFlows.Geometry.LorentzGlobal,
  `HarnackFlows.Geometry.LorentzGlue,
  `HarnackFlows.Geometry.LorentzLocal,
  `HarnackFlows.Geometry.LorentzParallel,
  `HarnackFlows.Geometry.LorentzRealization,
  `HarnackFlows.Geometry.MeanEvolution,
  `HarnackFlows.Geometry.MinkowskiSupport,
  `HarnackFlows.Geometry.Myers,
  `HarnackFlows.Geometry.MyersGauss,
  `HarnackFlows.Geometry.NullConvex,
  `HarnackFlows.Geometry.NullEnd,
  `HarnackFlows.Geometry.NullFrame,
  `HarnackFlows.Geometry.NullInfinity,
  `HarnackFlows.Geometry.NullLength,
  `HarnackFlows.Geometry.NullLift,
  `HarnackFlows.Geometry.NullLorentz,
  `HarnackFlows.Geometry.NullMotion,
  `HarnackFlows.Geometry.NullRigidity,
  `HarnackFlows.Geometry.NullSegment,
  `HarnackFlows.Geometry.NullSlice,
  `HarnackFlows.Geometry.NullTail,
  `HarnackFlows.Geometry.ParallelAlong,
  `HarnackFlows.Geometry.ParallelInvariance,
  `HarnackFlows.Geometry.Polar,
  `HarnackFlows.Geometry.PolarConstruction,
  `HarnackFlows.Geometry.PolarDuality,
  `HarnackFlows.Geometry.PolarForms,
  `HarnackFlows.Geometry.PolarSet,
  `HarnackFlows.Geometry.PositiveHeights,
  `HarnackFlows.Geometry.PrincipalFrames,
  `HarnackFlows.Geometry.Pullback,
  `HarnackFlows.Geometry.Quadric,
  `HarnackFlows.Geometry.QuadricConnection,
  `HarnackFlows.Geometry.QuadricLift,
  `HarnackFlows.Geometry.QuadricMotion,
  `HarnackFlows.Geometry.QuadricSurface,
  `HarnackFlows.Geometry.Round,
  `HarnackFlows.Geometry.RoundMotion,
  `HarnackFlows.Geometry.Slices,
  `HarnackFlows.Geometry.SpacelikeGraph,
  `HarnackFlows.Geometry.UnitEinstein,
  `HarnackFlows.Geometry.UnitWeight,
  `HarnackFlows.Geometry.VerticalDerivative,
  `HarnackFlows.Geometry.WeingartenTrace,
  `HarnackFlows.Harnack.AncientMean,
  `HarnackFlows.Harnack.CompactQuotient,
  `HarnackFlows.Harnack.Comparison,
  `HarnackFlows.Harnack.ConstantCurvatureSpeed,
  `HarnackFlows.Harnack.Cover,
  `HarnackFlows.Harnack.CrossCurvature,
  `HarnackFlows.Harnack.Deck,
  `HarnackFlows.Harnack.Euclidean,
  `HarnackFlows.Harnack.Expanding,
  `HarnackFlows.Harnack.ExpandingComplete,
  `HarnackFlows.Harnack.FlatModel,
  `HarnackFlows.Harnack.FlatQuotient,
  `HarnackFlows.Harnack.Geometric,
  `HarnackFlows.Harnack.HyperbolicComplete,
  `HarnackFlows.Harnack.InteriorMean,
  `HarnackFlows.Harnack.InteriorMoser,
  `HarnackFlows.Harnack.InteriorPolar,
  `HarnackFlows.Harnack.LorentzComplete,
  `HarnackFlows.Harnack.MainTheorems,
  `HarnackFlows.Harnack.Mean,
  `HarnackFlows.Harnack.Minkowski,
  `HarnackFlows.Harnack.OpenStatic,
  `HarnackFlows.Harnack.OpenStaticFlat,
  `HarnackFlows.Harnack.OpenStaticMean,
  `HarnackFlows.Harnack.OpenStaticQuotient,
  `HarnackFlows.Harnack.OpenStaticSpaceForms,
  `HarnackFlows.Harnack.OpenTime,
  `HarnackFlows.Harnack.Original,
  `HarnackFlows.Harnack.Paper,
  `HarnackFlows.Harnack.Power,
  `HarnackFlows.Harnack.PrincipalEvolution,
  `HarnackFlows.Harnack.PrincipalSpeed,
  `HarnackFlows.Harnack.Pseudo,
  `HarnackFlows.Harnack.Quotient,
  `HarnackFlows.Harnack.Realization,
  `HarnackFlows.Harnack.Relabel,
  `HarnackFlows.Harnack.RiemannianComplete,
  `HarnackFlows.Harnack.RoundExample,
  `HarnackFlows.Harnack.SpacelikeQuotient,
  `HarnackFlows.Harnack.Standard,
  `HarnackFlows.Harnack.StandardSurface,
  `HarnackFlows.Harnack.StaticFlatGeometry,
  `HarnackFlows.Harnack.StaticPrincipalSpeed,
  `HarnackFlows.Harnack.Support,
  `HarnackFlows.Harnack.Symmetry,
  `HarnackFlows.Harnack.Unweighted,
  `HarnackFlows.Harnack.WeightedEinstein,
  `HarnackFlows.Harnack.WeightedGeometric,
  `HarnackFlows.Harnack.WeightedInitial,
  `HarnackFlows.Harnack.WeightedInitialGradient,
  `HarnackFlows.Harnack.WeightedMinimum,
  `HarnackFlows.Harnack.WeightedPowers,
  `HarnackFlows.Intrinsic.Andrews,
  `HarnackFlows.Intrinsic.Commutation,
  `HarnackFlows.Intrinsic.Comparison,
  `HarnackFlows.Intrinsic.Connection,
  `HarnackFlows.Intrinsic.CrossCurvature,
  `HarnackFlows.Intrinsic.Directions,
  `HarnackFlows.Intrinsic.DiscreteCover,
  `HarnackFlows.Intrinsic.Einstein,
  `HarnackFlows.Intrinsic.Equivariance,
  `HarnackFlows.Intrinsic.GaussCodazzi,
  `HarnackFlows.Intrinsic.GaussRealization,
  `HarnackFlows.Intrinsic.Gluing,
  `HarnackFlows.Intrinsic.Immersion,
  `HarnackFlows.Intrinsic.ImmersionCover,
  `HarnackFlows.Intrinsic.Integrability,
  `HarnackFlows.Intrinsic.IntegrableGauss,
  `HarnackFlows.Intrinsic.IntrinsicShape,
  `HarnackFlows.Intrinsic.LocalMotion,
  `HarnackFlows.Intrinsic.LorentzMotion,
  `HarnackFlows.Intrinsic.Metric,
  `HarnackFlows.Intrinsic.Minimum,
  `HarnackFlows.Intrinsic.MotionCover,
  `HarnackFlows.Intrinsic.MotionDevelopment,
  `HarnackFlows.Intrinsic.MotionFamily,
  `HarnackFlows.Intrinsic.MotionFrame,
  `HarnackFlows.Intrinsic.MotionGluing,
  `HarnackFlows.Intrinsic.MotionODE,
  `HarnackFlows.Intrinsic.MotionRealization,
  `HarnackFlows.Intrinsic.MotionSlice,
  `HarnackFlows.Intrinsic.MotionSystem,
  `HarnackFlows.Intrinsic.MotionTransport,
  `HarnackFlows.Intrinsic.MovingFrame,
  `HarnackFlows.Intrinsic.Negative,
  `HarnackFlows.Intrinsic.Orientation,
  `HarnackFlows.Intrinsic.Patch,
  `HarnackFlows.Intrinsic.PatchAlgebra,
  `HarnackFlows.Intrinsic.PatchBracket,
  `HarnackFlows.Intrinsic.PatchDerivatives,
  `HarnackFlows.Intrinsic.PatchField,
  `HarnackFlows.Intrinsic.PointEstimate,
  `HarnackFlows.Intrinsic.Ricci,
  `HarnackFlows.Intrinsic.Rigidity,
  `HarnackFlows.Intrinsic.Scalar,
  `HarnackFlows.Intrinsic.SectionSix,
  `HarnackFlows.Intrinsic.Shape,
  `HarnackFlows.Intrinsic.SpeedEvolution,
  `HarnackFlows.Intrinsic.TraceEstimate,
  `HarnackFlows.Intrinsic.UniqueCover,
  `HarnackFlows.Intrinsic.UniqueDeck,
  `HarnackFlows.Intrinsic.UniqueLabels,
  `HarnackFlows.Intrinsic.UniqueLift,
  `HarnackFlows.Intrinsic.UniqueMotion,
  `HarnackFlows.Intrinsic.UniqueShape,
  `HarnackFlows.Intrinsic.UniqueShift,
  `HarnackFlows.Intrinsic.UniqueSlice,
  `HarnackFlows.Intrinsic.UniqueSpeed,
  `HarnackFlows.Intrinsic.UniqueStandard,
  `HarnackFlows.Intrinsic.UniqueSupport,
  `HarnackFlows.Intrinsic.Variation,
  `HarnackFlows.Intrinsic.Volume,
  `HarnackFlows.Intrinsic.Weingarten,
  `HarnackFlows.InverseConvex.Algebra,
  `HarnackFlows.InverseConvex.AxialFlow,
  `HarnackFlows.InverseConvex.AxialRadii,
  `HarnackFlows.InverseConvex.Contraction,
  `HarnackFlows.InverseConvex.Counterexample,
  `HarnackFlows.InverseConvex.Damping,
  `HarnackFlows.InverseConvex.Geometry,
  `HarnackFlows.InverseConvex.Interior,
  `HarnackFlows.InverseConvex.Linear,
  `HarnackFlows.InverseConvex.Monomials,
  `HarnackFlows.InverseConvex.Operators,
  `HarnackFlows.InverseConvex.Polynomial,
  `HarnackFlows.InverseConvex.Ratio,
  `HarnackFlows.InverseConvex.Rise,
  `HarnackFlows.InverseConvex.SeriesDerivatives,
  `HarnackFlows.InverseConvex.Smooth,
  `HarnackFlows.InverseConvex.Solution,
  `HarnackFlows.InverseConvex.Speed,
  `HarnackFlows.InverseConvex.Times,
  `HarnackFlows.PDE.Applications,
  `HarnackFlows.PDE.Localization,
  `HarnackFlows.PDE.MoserHarnack,
  `HarnackFlows.PDE.ParabolicMP]

run_cmd do
  let env ← getEnv
  for m in modules do
    unless env.header.moduleNames.contains m do
      throwError "Missing module {m}"
  for m in env.header.moduleNames do
    if (`HarnackFlows).isPrefixOf m && m != `HarnackFlows && !modules.contains m then
      throwError "Unlisted project module {m}"

private def sourceModules : IO NameSet := do
  let mut modules : NameSet := {}
  unless ← System.FilePath.pathExists "HarnackFlows.lean" do
    throw <| IO.userError "Run Verify.lean in the project directory."
  modules := modules.insert `HarnackFlows
  for path in (← System.FilePath.walkDir "HarnackFlows") do
    if path.extension == some "lean" then
      let stem := String.intercalate "." (path.withExtension "").components
      modules := modules.insert stem.toName
  return modules

private def isProjectModule (m : Name) : Bool :=
  (`HarnackFlows).isPrefixOf m

private def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/- Lean generates runtime implementations for recursive definitions and for
   constructor indices. The audit checks their axiom dependencies too. -/
private def isRuntimeImpl (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo d := ci | return false
  if let some p := Compiler.isUnsafeRecName? d.name then
    let some original := env.find? p | return false
    return ci.isPartial && !original.isUnsafe && !original.isPartial
  let .str p "_impl" := d.name | return false
  return ci.isUnsafe && (isCtorIdxCore? env p).isSome && Compiler.getImplementedBy? env p == some d.name &&
    d.value.getUsedConstants.contains `getObjTagNat

run_cmd do
  let env ← getEnv
  let sources ← sourceModules
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames do
    unless isProjectModule m do continue
    unless sources.contains m do throwError "Imported module {m} has no source"
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    modules := modules + 1
    for ci in env.header.moduleData[i.toNat]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throwError "Project axiom {n}"
      if ci.isUnsafe || ci.isPartial then
        unless isRuntimeImpl env ci do throwError "Unsafe or partial declaration {n}"
        logInfo m!"Lean generated the runtime implementation {n}."
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throwError "Incomplete declaration {n}"
      for ax in (← collectAxioms n) do
        unless standardAxioms.contains ax do throwError "Unexpected axiom {ax} in {n}"
        used := used.insert ax
      decls := decls + 1
      if ci.isTheorem then thms := thms + 1
  unless thms > 0 do throwError "No theorems found"
  logInfo m!"Checked {decls} declarations, including {thms} theorems, in {modules} modules."
  logInfo m!"Axioms used by the library: {used.toList}"
  for m in sources do
    unless (env.getModuleIdx? m).isSome do logError m!"Source module {m} was not imported"

open HarnackFlows CurvatureSpeedFlow

run_cmd do
  let env ← getEnv
  let evolution := [``SpeedData.lemma_3_7_master_evolution, ``NormalStaticFlow.lemma_3_2_eq_3_5, ``NormalStaticFlow.lemma_3_3,
    ``NormalStaticFlow.lemma_3_4, ``NormalStaticFlow.lemma_3_5, ``NormalStaticFlow.lemma_3_6,
    ``lemma_3_7_master_evolution]
  let labels := [``NormalStaticFlow.StandardParam.deriv_sub_b]
  let flat := [``OperatorCurvatureFn.lemma_5_1_invConcave, ``lemma_5_2_eq_5_5_flat,
    ``theorem_5_3_flat_pos_or_lt_neg1, ``parabolic_mp_nonneg_of_fundamental_onK]
  let spherical := [``OperatorCurvatureFn.lemma_5_1_convex, ``lemma_5_2_eq_5_6_spaceform]
  let interior := [``InteriorFamily.onSlab_deriv, ``InteriorFamily.standard_onSlab,
    ``InteriorFamily.PreservesFlowData.gradient, ``speed_estimate_limit]
  let quotient := [``compact_representatives, ``InteriorFamily.OrientedSymmetry.preservesFlowData,
    ``InteriorFamily.metric_deriv, ``InteriorFamily.CompactQuotient.representatives]
  let polar := [``FlatForm.exists_quadric, ``Quadric.gauss, ``Quadric.curvature, ``QuadricMotion.dZ_pos,
    ``QuadricMotion.second_symm, ``QuadricMotion.polar, ``QuadricMotion.pair, ``QuadricMotion.pair_speed]
  let staticPolar := [``ConvexSlice.duality, ``ConvexSlice.normal_regularity,
    ``ConvexSlice.embedding_of_position, ``ConvexSlice.polar_set, ``ConvexSlice.dual_gauss,
    ``ConvexSlice.principal_frame]
  let checks := [
    (``Hypersurface.support_on_quotient, [
      ``Hypersurface.remark_1_3,
      ``Hypersurface.space_injective,
      ``Hypersurface.space_cover,
      ``Hypersurface.slice_derivative,
      ``Hypersurface.orbit_iff]),
    (``Hypersurface.remark_1_4, [
      ``Hypersurface.minkowski_sign,
      ``remark_1_4_support_pos]),
    (``Hypersurface.theorem_5_3_euclidean, [
      ``InteriorFamily.theorem_5_3,
      ``Hypersurface.StaticPrincipalFlow.law,
      ``PrincipalSpeed.representation,
      ``Hypersurface.euclidean_sign]),
    (``Hypersurface.theorem_5_3_minkowski, [
      ``InteriorFamily.theorem_5_3,
      ``Hypersurface.StaticPrincipalFlow.regular,
      ``Hypersurface.StaticPrincipalFlow.law,
      ``Hypersurface.static_representatives,
      ``Hypersurface.fixedNormal_of_static,
      ``NormalStaticFlow.lemma_3_2_eq_3_5,
      ``Hypersurface.minkowski_sign]),
    (``Hypersurface.static_representatives, [
      ``compact_representatives,
      ``Hypersurface.quotient_open,
      ``Hypersurface.orbit_lift,
      ``Hypersurface.ImageSymmetry.static_fixed,
      ``Hypersurface.ImageSymmetry.static_zero,
      ``Hypersurface.ImageSymmetry.speed_normal]),
    (``InteriorFamily.theorem_5_3, [
      ``InteriorFamily.staticSlab_u,
      ``InteriorFamily.SpeedLaw.staticSlab,
      ``InteriorFamily.Position.staticSlab,
      ``CurvatureSpeedFlow.unsigned_s_deriv,
      ``CurvatureSpeedFlow.theorem_5_3_flat_pos_or_lt_neg1,
      ``CurvatureSpeedFlow.theorem_5_3_flat_between_neg1_zero,
      ``nonneg_of_shifted_nonneg,
      ``nonpos_of_shifted_nonpos]),
    (``InteriorFamily.theorem_5_3_critical, [
      ``CurvatureSpeedFlow.theorem_5_3_flat_crit_invConcave_sup_anti,
      ``CurvatureSpeedFlow.theorem_5_3_flat_crit_invConvex_inf_mono,
      ``InteriorFamily.staticSlab_u]),
    (``Hypersurface.theorem_5_3_euclidean_critical, [
      ``InteriorFamily.theorem_5_3_critical]),
    (``Hypersurface.theorem_5_3_minkowski_critical, [
      ``InteriorFamily.theorem_5_3_critical,
      ``Hypersurface.static_representatives]),
    (``Hypersurface.theorem_5_4_constant_static, [
      ``Hypersurface.StaticBy.scalar,
      ``Hypersurface.StaticBy.normalStatic,
      ``InteriorFamily.theorem_5_4_constant_static,
      ``NormalStaticFlow.theorem_5_4_constant,
      ``InteriorFamily.staticSlab_u]),
    (``Hypersurface.theorem_5_4_weighted_static, [
      ``InteriorFamily.theorem_5_4_weighted_static,
      ``InteriorFamily.staticRateInf_attained,
      ``InteriorFamily.static_weighted_estimate,
      ``InteriorFamily.staticSlab_rate,
      ``NormalStaticFlow.weighted_harnack_of_lower_bound]),
    (``Hypersurface.theorem_5_4_weighted_static_from_zero, [
      ``Hypersurface.SmoothInitial.closedRateInf_le,
      ``InteriorFamily.theorem_5_4_weighted_static_initial]),
    (``Hypersurface.theorem_5_5, [
      ``Hypersurface.compactSpace_of_completeAt,
      ``Hypersurface.StaticPrincipalFlow.law,
      ``InteriorFamily.staticSlab_u,
      ``CurvatureSpeedFlow.theorem_5_5_riem_spaceform,
      ``nonneg_of_shifted_nonneg]),
    (``Hypersurface.theorem_5_7, [
      ``Hypersurface.second_le_first_of_principal,
      ``Hypersurface.identity_of_noncompact,
      ``CurvatureSpeedFlow.theorem_5_7_lorentz_spaceform,
      ``NormalStaticFlow.theorem_5_7_of_W_id,
      ``Hypersurface.StaticPrincipalFlow.law,
      ``InteriorFamily.staticSlab_u,
      ``nonneg_of_shifted_nonneg]),
    (``NormalStaticFlow.theorem_5_7_complete, [
      ``NormalStaticFlow.theorem_5_7_of_W_id,
      ``NormalStaticFlow.u_zero_of_W_id,
      ``CurvatureSpeedFlow.theorem_5_7_lorentz_spaceform,
      ``Hypersurface.identity_of_noncompact]),
    (``Hypersurface.theorem_1_7_lorentz_complete, [
      ``Hypersurface.theorem_1_7_principal,
      ``Hypersurface.theorem_1_7_of_W_id,
      ``Hypersurface.identity_of_noncompact]),
    (``Hypersurface.identity_of_noncompact, [
      ``Hypersurface.W_eq_id_of_simplyConnected,
      ``Lorentz.global_frame,
      ``Lorentz.local_frame,
      ``HasConstSectCurv.parallel,
      ``Lorentz.flat,
      ``Lorentz.connection,
      ``Lorentz.Parallel.pair,
      ``parallel_glue,
      ``Hypersurface.deSitterLift_of_global,
      ``Hypersurface.DeSitterLift.W_eq_id_of_null,
      ``Hypersurface.DeSitterLift.nullSlice,
      ``Null.Slice.vanish]),
    (``QuadricMotion.theorem_5_9_complete, [
      ``QuadricMotion.expanding_estimates_principal,
      ``QuadricMotion.identity_of_noncompact,
      ``QuadricMotion.estimates_of_identity,
      ``QuadricMotion.dZ_eq_dX_of_null,
      ``Null.Slice.vanish]),
    (``QuadricMotion.theorem_1_9_complete, [
      ``QuadricMotion.theorem_1_9_hyperbolic_complete,
      ``QuadricMotion.theorem_1_9_sphere_complete]),
    (``Null.Slice.vanish, [
      ``Null.Slice.section_exists,
      ``Null.Slice.pole,
      ``Null.Slice.segment,
      ``Null.Slice.ray_strict,
      ``Null.Slice.ray_convex,
      ``Null.Slice.speed_bound,
      ``Null.lift_section,
      ``Null.extend_segment,
      ``Null.RayAt.estimate,
      ``Null.RayAt.initial_velocity,
      ``Null.RayAt.speed,
      ``Null.ed_le_of_speed,
      ``Null.bound_segment,
      ``Null.limit_ray,
      ``Null.compactSpace_of_section,
      ``Null.Frame.tendsto_inv,
      ``Null.Frame.closed]),
    (``NormalStaticFlow.theorem_5_5_complete, [
      ``NormalStaticFlow.SpeedLaw.flow,
      ``NormalStaticFlow.surface,
      ``CurvatureSpeedFlow.theorem_5_5_riem_spaceform,
      ``Hypersurface.compactSpace_of_complete]),
    (``Hypersurface.theorem_1_7_riemannian_complete, [
      ``Hypersurface.theorem_1_7_principal,
      ``Hypersurface.compactSpace_of_complete]),
    (``Hypersurface.compactSpace_of_complete, [
      ``Hypersurface.compactSpace_of_completeAt,
      ``Hypersurface.sectional_ge_one,
      ``Hypersurface.gauss_equation,
      ``Hypersurface.second_det_nonneg]),
    (``QuadricMotion.theorem_5_6_complete, [
      ``QuadricMotion.compactSpace_of_complete,
      ``QuadricMotion.surface_completeAt,
      ``Hypersurface.compactSpace_of_completeAt,
      ``QuadricMotion.theorem_5_6_principal]),
    (``QuadricMotion.theorem_1_9_sphere_complete, [
      ``QuadricMotion.compactSpace_of_complete,
      ``QuadricMotion.theorem_1_9_principal]),
    (``Round.theorem_5_4_counterexample, [
      ``Round.Flow.static_law,
      ``Hypersurface.StaticBy,
      ``Round.failure,
      ``Round.einstein,
      ``HasConstSectCurv.einstein_one,
      ``Round.remark_1_8_round_counterexample,
      ``Round.Flow.motion_velocity,
      ``Round.Flow.motion_shape,
      ``QuadricMotion.surface_second,
      ``QuadricMotion.surface_first,
      ``QuadricMotion.surface_embedding,
      ``Round.Flow.law,
      ``Round.Flow.gradient_zero,
      ``Round.Flow.ratio_eq]),
    (``CrossCurvature.theorem_3_4_13, [
      ``CrossCurvature.theorem_3_4_13_open]),
    (``CrossCurvature.eq_6_1_integrable, [
      ``CrossCurvature.eq_6_1_integrable_open]),
    (``CrossCurvature.eq_6_1_via_codazzi, [
      ``CrossCurvature.eq_6_1_via_codazzi_open]),
    (``CrossCurvature.rootDet_spec, [
      ``CrossCurvature.rootDet_spec_open]),
    (``CrossCurvature.eq_6_1_intrinsic, [
      ``CrossCurvature.eq_6_1_intrinsic_open]),
    (``Hypersurface.theorem_1_1_euclidean_principal, [
      ``Hypersurface.PrincipalFlow.operator,
      ``PrincipalSpeed.representation,
      ``Invariant.power_sum_representation,
      ``Hypersurface.theorem_1_1_euclidean]),
    (``Hypersurface.theorem_1_1_euclidean_critical_principal, [
      ``Hypersurface.PrincipalFlow.operator,
      ``PrincipalSpeed.representation,
      ``Invariant.power_sum_representation,
      ``Hypersurface.theorem_1_1_euclidean_critical]),
    (``Hypersurface.theorem_1_1_minkowski_principal, [
      ``Hypersurface.PrincipalFlow.operator,
      ``PrincipalSpeed.representation,
      ``Invariant.power_sum_representation,
      ``Hypersurface.theorem_1_1_minkowski]),
    (``Hypersurface.theorem_1_1_minkowski_critical_principal, [
      ``Hypersurface.PrincipalFlow.operator,
      ``PrincipalSpeed.representation,
      ``Invariant.power_sum_representation,
      ``Hypersurface.theorem_1_1_minkowski_critical]),
    (``Hypersurface.theorem_1_7_principal, [
      ``Hypersurface.PrincipalFlow.operator,
      ``PrincipalSpeed.representation,
      ``Invariant.power_sum_representation,
      ``Hypersurface.theorem_1_7]),
    (``QuadricMotion.theorem_1_9_principal, [
      ``PrincipalSpeed.inverse_convex,
      ``PrincipalSpeed.representation,
      ``Invariant.power_sum_representation,
      ``QuadricMotion.expanding_estimates]),
    (``QuadricMotion.theorem_5_6_principal, [
      ``PrincipalSpeed.inverse_convex,
      ``PrincipalSpeed.representation,
      ``Invariant.power_sum_representation,
      ``QuadricMotion.expanding_estimates]),
    (``QuadricMotion.theorem_5_9_principal, [
      ``PrincipalSpeed.inverse_convex,
      ``PrincipalSpeed.representation,
      ``Invariant.power_sum_representation,
      ``QuadricMotion.expanding_estimates]),
    (``Invariant.theorem_2_3, [
      ``Invariant.eq_2_5_2_6,
      ``Invariant.variation_eq,
      ``OperatorCurvatureFn.fderiv_val_apply,
      ``OperatorCurvatureFn.secondDirDeriv_val_diagonal,
      ``Invariant.hessian_sum]),
    (``Invariant.eq_2_5_2_6, [
      ``Invariant.elementary_representation,
      ``Invariant.power_in_elementary,
      ``Invariant.power_sum_representation,
      ``Invariant.ofElementary,
      ``Invariant.invariants_powerSum]),
    (``Invariant.power_sum_representation, [
      ``Invariant.of_compact_extension,
      ``Invariant.localize_symmetric,
      ``Invariant.of_local_repeated,
      ``Invariant.glue,
      ``Invariant.Sym.compact_extension,
      ``Invariant.orbit_bound,
      ``Invariant.orbit_upper,
      ``Invariant.orbit_lower,
      ``Invariant.Sym.compatible,
      ``Invariant.Whitney.radius_control,
      ``Invariant.Sym.compare_higher,
      ``Invariant.Sym.compare_value,
      ``Invariant.Sym.compare_centers,
      ``Invariant.Sym.center_derivative,
      ``Invariant.Sym.term_deriv,
      ``Invariant.Sym.commute,
      ``Invariant.gradient,
      ``Invariant.Whitney.weights,
      ``Invariant.Whitney.Net.exists_net,
      ``Invariant.Whitney.Net.piece_bound,
      ``Invariant.Whitney.extend,
      ``Invariant.Whitney.Series.smooth_series,
      ``Invariant.Whitney.Series.bound_correction,
      ``Invariant.Whitney.Series.series_eq]),
    (``Invariant.eq_2_7, [
      ``Invariant.theorem_2_3_ii,
      ``Invariant.second_jet,
      ``Invariant.derivatives_on_image,
      ``Invariant.second_jet_within,
      ``Invariant.hessian_sum]),
    (``Invariant.eq_2_7_jet, [
      ``Invariant.second_jet,
      ``Invariant.second_jet_within]),
    (``Invariant.pair_mixed, [
      ``Invariant.mixed_along_family,
      ``Invariant.theorem_2_3_ii,
      ``Invariant.second_jet]),
    (``Invariant.divided_smooth, [
      ``Invariant.divided_eq_divide,
      ``Invariant.divide_smooth]),
    (``ConvexSlice.theorem_4_2_of_cone, [
      ``ConvexSlice.weakSupport_of_cone,
      ``ConvexSlice.strict_of_weak,
      ``ConvexSlice.duality_of_weak,
      ``ConvexSlice.achronal_of_weak]),
    (``Hypersurface.theorem_5_4_weighted_from_zero, [
      ``Hypersurface.theorem_5_4_weighted_initial,
      ``Hypersurface.SmoothInitial.closedRateInf_le,
      ``SpeedData.weighted_interval]),
    (``Hypersurface.SmoothInitial.closedRateInf_eq, [
      ``Hypersurface.SmoothInitial.closedRateInf_attained]),
    (``CrossCurvature.gauss_flow_on_cover, [
      ``CrossCurvature.ImmersionAtlas.evolve,
      ``CrossCurvature.Transitions.covering,
      ``CrossCurvature.ImmersionAtlas.realization,
      ``CrossCurvature.rigid_near,
      ``CrossCurvature.Shape.develop_univ,
      ``CrossCurvature.Shape.Development.equivariant,
      ``CrossCurvature.Shape.Development.agree,
      ``CrossCurvature.DeckProjection.shape_invariant,
      ``CrossCurvature.DeckProjection.speed_eq,
      ``CrossCurvature.DeckProjection.tangential_invariant,
      ``CrossCurvature.Shape.Development.standard,
      ``CrossCurvature.Motion.solve_spec]),
    (``Invariant.smooth_on_image, [
      ``Invariant.desc_contDiffOn,
      ``Invariant.derivative_within,
      ``Invariant.derivative_bound,
      ``Invariant.displacement,
      ``Invariant.gradient,
      ``Invariant.interpolate,
      ``Invariant.divide_smooth,
      ``Invariant.integralQ_smooth]),
    (``Invariant.along_curve, [
      ``Invariant.theorem_2_3_i,
      ``Invariant.first_jet,
      ``Invariant.derivative_within]),
    (``Invariant.prop_2_4_smooth, [
      ``Invariant.val_smooth,
      ``Invariant.desc_contDiffOn]),
    (``Invariant.prop_2_4_derivative, [
      ``Invariant.derivative_pair_agrees,
      ``Invariant.first_jet]),
    (``Invariant.prop_2_7_derivative, [
      ``Invariant.derivative_pair_agrees,
      ``Invariant.first_jet]),
    (``Hypersurface.theorem_5_4_weighted, [
      ``Hypersurface.rateInf_attained,
      ``InteriorFamily.weighted_deriv,
      ``SpacelikeFamily.rate_back,
      ``NormalStaticFlow.contraction_eq,
      ``NormalStaticFlow.weightedMeanLaw,
      ``NormalStaticFlow.weighted_harnack_of_lower_bound,
      ``SpeedData.weighted_interval,
      ``SpeedData.square_estimate,
      ``SpeedData.weighted_min,
      ``SpeedData.operator_at_min,
      ``SpeedData.weighted_evolution,
      ``SpeedData.lemma_3_7_master_evolution]),
    (``NormalStaticFlow.theorem_5_4_weighted_standard, [
      ``NormalStaticFlow.StandardParam.eq_1_3]),
    (``NormalStaticFlow.lemma_5_2_weighted_powers, [
      ``SpeedData.lemma_5_2_eq_5_4_weighted_powers,
      ``SpeedData.lemma_5_2_eq_5_6_weighted_powers,
      ``SpeedData.lemma_3_7_master_evolution,
      ``OperatorCurvatureFn.secondDirDeriv_speed_eq,
      ``SpeedData.sum_fDeriv_hAA_ge_remark_2_10]),
    (``ConvexSlice.beltrami, [
      ``Beltrami.coordinates,
      ``ConvexSlice.body_strict,
      ``ConvexSlice.body_frontier,
      ``ConvexSlice.body_compact,
      ``ConvexSlice.beltrami_point]),
    (``CrossCurvature.eq_6_1_via_gauss_flow, [
      ``CrossCurvature.eq_6_1_from_slice,
      ``CrossCurvature.ImmersionAtlas.realization,
      ``CrossCurvature.ImmersionAtlas.transitions,
      ``CrossCurvature.rigid_near,
      ``CrossCurvature.Transitions.projection,
      ``CrossCurvature.DeckProjection.immersion,
      ``CrossCurvature.DeckProjection.eq_6_1_shifted,
      ``CrossCurvature.DeckProjection.lift_xcf,
      ``CrossCurvature.Shape.develop_univ,
      ``CrossCurvature.Motion.solve_spec,
      ``CrossCurvature.Uniqueness.StandardCover.eq_6_1_compact,
      ``CrossCurvature.Uniqueness.motion_unique,
      ``CrossCurvature.Uniqueness.comparison_at_max,
      ``CrossCurvature.CoverData.eq_6_1_base,
      ``CrossCurvature.eq_6_1,
      ``CurvatureSpeedFlow.theorem_5_3_flat_pos_or_lt_neg1,
      ``SpeedData.lemma_3_7_master_evolution,
      ``speed_estimate_limit]),
    (``CrossCurvature.unique_embeddable, [
      ``CrossCurvature.DeckProjection.unique,
      ``CrossCurvature.ImmersionAtlas.realization,
      ``CrossCurvature.Uniqueness.StandardCover.unique_metric,
      ``CrossCurvature.Uniqueness.motion_unique,
      ``CrossCurvature.Uniqueness.q_nonpos,
      ``CrossCurvature.Shape.develop_univ,
      ``CrossCurvature.rigid_near]),
    (``InverseConvex.Axial.theorem_1_1_ii_counterexample, [
      ``InverseConvex.Axial.standard_law,
      ``NormalStaticFlow.StandardParam.surface_law,
      ``NormalStaticFlow.StandardParam.surface_ratio,
      ``Hypersurface.complete_of_compact,
      ``Hypersurface.smoothEmbedding,
      ``Critical.Ellipsoid.orientation,
      ``InverseConvex.Axial.standard_rise,
      ``InverseConvex.Axial.image_injective,
      ``InverseConvex.Axial.flow_ratio,
      ``InverseConvex.inverse_convex,
      ``InverseConvex.comparison_exists,
      ``InverseConvex.Equator.u_dt,
      ``InverseConvex.Series.exists_solution,
      ``InverseConvex.S_smooth,
      ``InverseConvex.Axial.flow_law]),
    (``InverseConvex.Axial.theorem_5_3_inverse_convex_counterexample, [
      ``InverseConvex.Axial.fixed_rise,
      ``InverseConvex.Axial.flow_law,
      ``InverseConvex.Axial.flow_ratio,
      ``InverseConvex.Axial.rise,
      ``InverseConvex.Comparison.increase,
      ``InverseConvex.comparison_exists,
      ``InverseConvex.inverse_convex,
      ``Hypersurface.fixed_velocity]),
    (``InverseConvex.Axial.flow_law, [
      ``InverseConvex.Axial.principal_index,
      ``InverseConvex.Axial.normal_space,
      ``InverseConvex.Axial.image_space,
      ``InverseConvex.Axial.velocity,
      ``InverseConvex.speed_eq,
      ``InverseConvex.speed_special,
      ``InverseConvex.speed_pos,
      ``InverseConvex.speed_hom,
      ``InverseConvex.speed_mono]),
    (``InverseConvex.Axial.flow_ratio, [
      ``InverseConvex.G_time,
      ``InverseConvex.Axial.flow_u,
      ``InteriorFamily.onSlab_deriv]),
    (``InverseConvex.inverse_convex, [
      ``InverseConvex.dual_supports,
      ``InverseConvex.Radii.plane_le,
      ``InverseConvex.Radii.distance]),
    (``InverseConvex.speed_mono, [
      ``InverseConvex.dual_fderiv_pos,
      ``OperatorCurvatureFn.fderiv_dualΦ_single]),
    (``InverseConvex.speed_special, [
      ``InverseConvex.dual_special,
      ``InverseConvex.dual_eq,
      ``InverseConvex.speed_eq_value,
      ``InverseConvex.PowerSums.combined_eq]),
    (``InverseConvex.speed_eq, [
      ``InverseConvex.mean_ev,
      ``InverseConvex.gap_ev,
      ``InverseConvex.Series.equation,
      ``InverseConvex.Series.exists_solution,
      ``InverseConvex.Series.step_lip,
      ``InverseConvex.Series.step_small,
      ``InverseConvex.Series.ev_L,
      ``InverseConvex.Series.ev_D,
      ``InverseConvex.Series.ev_conv,
      ``InverseConvex.primitive_damped]),
    (``InverseConvex.S_smooth, [
      ``InverseConvex.S_smooth_nat,
      ``InverseConvex.S_deriv,
      ``InverseConvex.Series.jet_deriv,
      ``InverseConvex.G_expr,
      ``InverseConvex.Expr.dy,
      ``InverseConvex.speed_eq_good]),
    (``InverseConvex.comparison_exists, [
      ``InverseConvex.exists_valid,
      ``InverseConvex.early_upper,
      ``InverseConvex.u_initial,
      ``InverseConvex.u_rise,
      ``InverseConvex.Equator.u_dt,
      ``InverseConvex.Equator.G1_dt,
      ``InverseConvex.Equator.meanG_dt]),
    (``Critical.Ellipsoid.theorem_1_1_i_counterexample, [
      ``Critical.Ellipsoid.standard_law,
      ``NormalStaticFlow.StandardParam.surface_law,
      ``NormalStaticFlow.StandardParam.surface_ratio,
      ``Hypersurface.complete_of_compact,
      ``Hypersurface.smoothEmbedding,
      ``Critical.Ellipsoid.orientation,
      ``Critical.Ellipsoid.inf₁,
      ``Critical.Ellipsoid.inf₂,
      ``Critical.Ellipsoid.flow_min,
      ``Critical.Ellipsoid.flow_law,
      ``Critical.inverse_concave]),
    (``Critical.Ellipsoid.theorem_5_3_inverse_concave_counterexample, [
      ``Critical.Ellipsoid.fixed_drop,
      ``Critical.Ellipsoid.flow_law,
      ``Critical.Profile.u_drop,
      ``Critical.inverse_concave,
      ``Hypersurface.fixed_velocity]),
    (``Critical.Ellipsoid.flow_law, [
      ``Critical.Ellipsoid.principal_index,
      ``Critical.Ellipsoid.normal_space,
      ``Critical.Ellipsoid.X_space,
      ``Critical.Ellipsoid.velocity,
      ``Critical.Profile.speed_eq,
      ``Critical.speed_pos,
      ``Critical.speed_hom,
      ``Critical.speed_mono]),
    (``Critical.Ellipsoid.flow_u, [
      ``Critical.Profile.f_deriv,
      ``InteriorFamily.onSlab_deriv]),
    (``Critical.inverse_concave, [
      ``Critical.G_supports,
      ``Critical.PositiveSupports.concave,
      ``Critical.Representation.combined_eq]),
    (``Critical.speed_mono, [
      ``Critical.PositiveSupports.fderiv_pos,
      ``OperatorCurvatureFn.fderiv_dualΦ_single]),
    (``Critical.Ellipsoid.corrected_monotonicity, [
      ``Critical.Ellipsoid.standard_law,
      ``Hypersurface.theorem_1_1_critical]),
    (``Hypersurface.theorem_1_1_minkowski, [
      ``Hypersurface.theorem_1_1,
      ``Hypersurface.quotient_of_images,
      ``Hypersurface.quotient_open,
      ``Hypersurface.ImageSymmetry.lift_moves,
      ``Hypersurface.ImageSymmetry.fixed,
      ``Hypersurface.ImageSymmetry.time_zero,
      ``Hypersurface.ImageSymmetry.spatial_surjective,
      ``Hypersurface.ImageSymmetry.smooth,
      ``Hypersurface.space_cover,
      ``Hypersurface.space_increases,
      ``Hypersurface.space_injective,
      ``Hypersurface.smooth_lift,
      ``Hyperboloid.Weight.regular]),
    (``Hypersurface.theorem_1_1_minkowski_critical, [
      ``Hypersurface.theorem_1_1_critical,
      ``Hypersurface.quotient_of_images]),
    (``Hypersurface.theorem_1_1_euclidean, [
      ``Hypersurface.theorem_1_1,
      ``Hypersurface.identityQuotient,
      ``Hypersurface.euclidean_sign,
      ``SphereWeight.regular,
      ``SphereWeight.extend_smooth,
      ``SphereWeight.extend_eq]),
    (``Hypersurface.theorem_1_1_euclidean_critical, [
      ``Hypersurface.theorem_1_1_critical,
      ``Hypersurface.identityQuotient,
      ``SphereWeight.radial_smooth]),
    (``Hypersurface.quotient_of_images, [
      ``Hypersurface.orbit_lift,
      ``Hypersurface.ImageSymmetry.lift,
      ``Hypersurface.ImageSymmetry.metric,
      ``Hypersurface.ImageSymmetry.differential,
      ``Hypersurface.graphMap_local,
      ``Hypersurface.graphMap_injOn,
      ``Hypersurface.covering_injective]),
    (``Hypersurface.theorem_1_1, [
      ``Hypersurface.CurvatureFlow.standard,
      ``Hypersurface.CurvatureFlow.speedLaw,
      ``Hypersurface.CurvatureFlow.quotient,
      ``Hypersurface.CurvatureFlow.oriented,
      ``Hypersurface.equivariant_velocity,
      ``Hypersurface.position,
      ``FlatForm.along,
      ``FlatForm.flat,
      ``FlatForm.parallel_const,
      ``InteriorFamily.theorem_1_1_quotient,
      ``InteriorFamily.SpeedLaw.ofUnit]),
    (``Hypersurface.theorem_1_1_critical, [
      ``Hypersurface.CurvatureFlow.sign,
      ``InteriorFamily.theorem_1_1_critical_quotient]),
    (``Hypersurface.theorem_1_6, [
      ``Hypersurface.frame,
      ``Hypersurface.mean_pos,
      ``Hypersurface.FlowsBy.regular,
      ``Hypersurface.toInterior,
      ``Hypersurface.V_smooth,
      ``Hypersurface.V_gradient,
      ``Hypersurface.second_symm,
      ``Hypersurface.decompose,
      ``Hypersurface.hf_sm,
      ``principal_frame,
      ``InteriorFamily.theorem_1_6_trace,
      ``InteriorFamily.theorem_5_4_constant]),
    (``Hypersurface.theorem_1_6_moser, [
      ``InteriorFamily.theorem_1_6_moser,
      ``InteriorFamily.theorem_1_10]),
    (``Hypersurface.theorem_1_7, [
      ``InteriorFamily.h_le_g_of_principal,
      ``Hypersurface.CurvatureFlow.speedLaw,
      ``InteriorFamily.theorem_1_7]),
    (``Hypersurface.theorem_1_10, [
      ``Hypersurface.secondForm,
      ``InteriorFamily.theorem_1_10]),
    (``Hypersurface.theorem_5_4_constant, [
      ``Hypersurface.mean_pos,
      ``InteriorFamily.theorem_5_4_constant]),
    (``remark_5_8_ancient, [
      ``InteriorFamily.remark_5_8,
      ``InteriorFamily.maximum_mean,
      ``InteriorFamily.onSlab_deriv,
      ``SpacelikeFamily.maximum_mean,
      ``SpacelikeFamily.speed_back,
      ``NormalStaticFlow.maximum_mean,
      ``NormalStaticFlow.positive_trace_bound,
      ``NormalStaticFlow.equation_5_8,
      ``connHessian_self_nonpos_of_isLocalMax]),
    (``NormalStaticFlow.equation_5_8, [
      ``NormalStaticFlow.mean_evolution,
      ``NormalStaticFlow.trace_velocity,
      ``NormalStaticFlow.derivative_mean,
      ``NormalStaticFlow.codazzi_shape,
      ``NormalStaticFlow.hessian_f,
      ``NormalStaticFlow.A_eq,
      ``CurvatureSpeedFlow.hasDerivAt_WMat_time,
      ``CurvatureSpeedFlow.HasConstSectCurv_LambdaMat_eq]),
    (``InteriorFamily.remark_5_8, [
      ``InteriorFamily.maximum_mean,
      ``InteriorFamily.standard_onSlab,
      ``SpacelikeFamily.meanCurvature_back,
      ``NormalStaticFlow.mean_time]),
    (``CrossCurvature.eq_6_1_via_codazzi_open, [
      ``CrossCurvature.theorem_3_4_13_open,
      ``CrossCurvature.integrable_of_embeddings,
      ``CrossCurvature.integrable_slice,
      ``CrossCurvature.Immersion.Normal.eq_O,
      ``CrossCurvature.Metric.local_codazzi]),
    (``CrossCurvature.theorem_3_4_13_open, [
      ``CrossCurvature.eq_6_1_integrable_open,
      ``CrossCurvature.contract_gradient,
      ``CrossCurvature.matrix_einstein,
      ``CrossCurvature.matrix_ricci]),
    (``CrossCurvature.eq_6_1_integrable_open, [
      ``CrossCurvature.Metric.shapeOfCodazzi,
      ``CrossCurvature.O_gauss,
      ``CrossCurvature.O_adjoint,
      ``CrossCurvature.O_positive,
      ``CrossCurvature.O_variation,
      ``CrossCurvature.Shape.harnack_einstein,
      ``CrossCurvature.gauss_minimum]),
    (``CrossCurvature.O_gauss, [
      ``CrossCurvature.gauss_of_adjugate,
      ``CrossCurvature.Curvature3.eq_of_dual,
      ``CrossCurvature.Curvature3.dual_gauss,
      ``CrossCurvature.einstein_O]),
    (``CrossCurvature.integrable_of_local_isometries, [
      ``CrossCurvature.integrable_slice,
      ``CrossCurvature.Immersion.Normal.eq_O,
      ``CrossCurvature.eq_O_of_adjugate,
      ``CrossCurvature.Immersion.Normal.gauss,
      ``CrossCurvature.Immersion.Normal.codazzi]),
    (``CrossCurvature.Shape.eq_O, [
      ``CrossCurvature.eq_O_of_adjugate,
      ``CrossCurvature.Shape.einstein_eq]),
    (``CrossCurvature.Shape.cross_identities, [
      ``CrossCurvature.Shape.einstein_pos,
      ``CrossCurvature.Shape.matrix_pos,
      ``CrossCurvature.Shape.cross_eq,
      ``CrossCurvature.cross_adjugate,
      ``CrossCurvature.cross_volume,
      ``CrossCurvature.Curvature3.volumeRm_eq,
      ``CrossCurvature.Curvature3.einstein_dual,
      ``CrossCurvature.volumeEinstein_eq]),
    (``CrossCurvature.Shape.cross_principal, [
      ``CrossCurvature.Shape.cross_eq,
      ``CrossCurvature.Shape.einstein_eq]),
    (``CrossCurvature.eq_6_1_intrinsic_open, [
      ``CrossCurvature.Metric.shape,
      ``CrossCurvature.Metric.local_operator,
      ``CrossCurvature.Immersion.convex_normal,
      ``CrossCurvature.Immersion.Normal.variation,
      ``CrossCurvature.Metric.unique_operator,
      ``CrossCurvature.Shape.harnack_einstein,
      ``CrossCurvature.Shape.rootDet_eq,
      ``CrossCurvature.Shape.einstein_correction,
      ``CrossCurvature.Shape.harnack,
      ``CrossCurvature.gauss_minimum,
      ``CrossCurvature.Shape.ratio_min,
      ``CrossCurvature.Patch.patch_estimate,
      ``CrossCurvature.ChartFlow.T_u,
      ``CrossCurvature.ChartFlow.L_zero]),
    (``CrossCurvature.rootDet_spec_open, [
      ``CrossCurvature.Shape.sqrt_det,
      ``CrossCurvature.einstein_adjugate,
      ``CrossCurvature.Immersion.Normal.gauss,
      ``CrossCurvature.Immersion.Normal.codazzi]),
    (``CrossCurvature.Metric.shape, [
      ``CrossCurvature.Immersion.normal,
      ``CrossCurvature.Immersion.Normal.definite,
      ``CrossCurvature.Immersion.Normal.positive_near,
      ``CrossCurvature.Immersion.Normal.gauss,
      ``CrossCurvature.Immersion.Normal.codazzi,
      ``CrossCurvature.Immersion.Normal.variation,
      ``CrossCurvature.Immersion.tangential,
      ``CrossCurvature.Immersion.Normal.weingarten,
      ``CrossCurvature.Metric.operator_eq,
      ``CrossCurvature.cross_adjugate,
      ``CrossCurvature.einstein_of_gauss]),
    (``CrossCurvature.Shape.ratio_min, [
      ``CrossCurvature.Shape.gauss_patch,
      ``CrossCurvature.Shape.codazzi_patch,
      ``CrossCurvature.Shape.rate_det,
      ``CrossCurvature.ChartFlow.δ_rm,
      ``CrossCurvature.ChartFlow.variation_gauss,
      ``CrossCurvature.ChartFlow.δ_shape,
      ``CrossCurvature.ChartFlow.T_speed,
      ``CrossCurvature.ChartFlow.T_u,
      ``CrossCurvature.ChartFlow.time_ineq,
      ``CrossCurvature.trace_estimate,
      ``CrossCurvature.Patch.min_test]),
    (``CrossCurvature.Shape.einstein_correction, [
      ``CrossCurvature.Shape.einstein_gradient,
      ``CrossCurvature.Shape.tangential_grad,
      ``CrossCurvature.einstein_of_gauss]),
    (``InteriorFamily.SpeedLaw.ofUnit, [``InteriorFamily.unit_normal, ``UnitWeight.positive, ``UnitWeight.value_eq]),
    (``UnitWeight.toParallelWeight, [``UnitWeight.extend_smooth, ``UnitWeight.extend_invariant, ``Transport.length_constant, ``Transport.radial_smooth]),
    (``ParallelWeight.differential, [``Transport.Invariant.differential, ``Transport.coord_difference, ``Transport.exists_parallel, ``Transport.local_solution]),
    (``ParallelWeight.grad_parallel, [``Transport.Invariant.grad_parallel, ``Transport.Invariant.vertical_eq, ``Transport.vertical_line, ``Transport.verticalG_smooth, ``Transport.exists_parallel]),
    (``NormalStaticFlow.Rm_xdot_dx_normal_grad, [``ParallelWeight.grad_parallel, ``ParallelWeight.differential]),
    (``ConvexSlice.theorem_4_1, staticPolar),
    (``ConvexSlice.theorem_4_2, staticPolar ++ [``ConvexSlice.achronal]),
    (``ConvexSlice.theorem_4_3, staticPolar),
    (``ConvexSlice.embedding_of_position, [``ConvexSlice.normal_regularity, ``ConvexSlice.gauss_embedding, ``ConvexSlice.strict_support]),
    (``ConvexSlice.polar_set, [``ConvexSlice.strict_support, ``ConvexSlice.normal_sign, ``ConvexSlice.critical_normal, ``ConvexSlice.height_hessian, ``Height.support_of_components]),
    (``ConvexSlice.achronal, [``ConvexSlice.acausal, ``ConvexSlice.orthogonal_positive, ``ConvexSlice.strict_support]),
    (``ConvexSlice.gauss, [``ConvexSlice.dx_projection, ``ConvexSlice.d2_normal, ``ConvexSlice.d2_position]),
    (``QuadricMotion.theorem_1_9, evolution ++ spherical ++ polar ++ [``InteriorPolarPair.theorem_1_9]),
    (``QuadricMotion.theorem_5_6, polar ++ [``InteriorPolarPair.theorem_5_6]),
    (``QuadricMotion.theorem_5_9, polar ++ [``InteriorPolarPair.theorem_5_9]),
    (``InteriorFamily.theorem_1_1_quotient, evolution ++ flat ++ quotient ++ interior),
    (``InteriorFamily.theorem_1_1_flat_quotient, evolution ++ flat ++ quotient ++ interior),
    (``InteriorFamily.theorem_1_1_critical_quotient, evolution ++ quotient ++
      [``InteriorFamily.theorem_1_1_critical_cocompact]),
    (``CrossCurvature.eq_6_1_compact_quotient, evolution ++ flat ++
      [``compact_representatives, ``CrossCurvature.eq_6_1_detSpeed_on_base]),
    (``InteriorFamily.theorem_1_1_moser, evolution ++ flat ++
      [``InteriorFamily.theorem_1_1_cocompact, ``InteriorFamily.theorem_1_10_power, ``theorem_1_10]),
    (``InteriorFamily.theorem_1_7_moser, evolution ++ spherical ++
      [``InteriorFamily.theorem_1_7_power, ``InteriorFamily.theorem_1_10_power, ``theorem_1_10]),
    (``InteriorFamily.theorem_1_6_moser, evolution ++ [``InteriorFamily.theorem_1_6,
      ``InteriorFamily.theorem_1_10, ``InteriorFamily.secondForm_curve, ``theorem_1_10]),
    (``DeSitter.remark_5_8_ancient_example, [``DeSitter.solution,
      ``DeSitter.bonus_failure, ``DeSitter.evolution]),
    (``CrossCurvature.eq_6_1_detSpeed_on_base, evolution ++ flat ++
      [``CrossCurvature.CoverData.eq_6_1_base, ``CrossCurvature.DeckProjection.projection_of_initial,
       ``CrossCurvature.StandardLabels.induced_xcf, ``CrossCurvature.CoverData.quotientSpeed_eq]),
    (``InteriorFamily.theorem_1_7_power, evolution ++ spherical ++ interior ++
      [``InteriorFamily.h_le_g_of_principal, ``InteriorFamily.Power.speedLaw, ``ParallelWeight.constant]),
    (``InteriorPolarPair.theorem_1_9, evolution ++ spherical ++
      [``InteriorPolarPair.speed_onSlab, ``InteriorPolarPair.evolves_onSlab, ``PolarPair.theorem_1_9]),
    (``InteriorFamily.theorem_1_1, evolution ++ flat ++ interior ++
      [``InteriorFamily.Position.onSlab, ``SpacelikeFamily.theorem_1_1_cocompact]),
    (``InteriorFamily.theorem_1_1_flat, evolution ++ flat ++ interior ++
      [``SpacelikeFamily.theorem_1_1_flat]),
    (``InteriorFamily.theorem_1_1_critical, evolution ++
      [``InteriorFamily.ratio_onSlab, ``SpacelikeFamily.theorem_1_1_critical_cocompact]),
    (``InteriorFamily.theorem_1_6_trace, evolution ++
      [``speed_estimate_limit, ``InteriorFamily.onSlab_meanCurvature, ``SpacelikeFamily.theorem_5_4_constant]),
    (``InteriorFamily.theorem_1_7, evolution ++ spherical ++ interior ++
      [``SpacelikeFamily.theorem_1_7_cocompact]),
    (``CrossCurvature.DeckProjection.invariant_uniqueness,
      [``CrossCurvature.DeckProjection.descend_isometry, ``CrossCurvature.DeckProjection.xcf]),
    (``SpacelikeFamily.theorem_1_1_flat, evolution ++ flat ++
      [``SpacelikeFamily.CompactRepresentatives.completeLabels, ``SpacelikeFamily.CompactRepresentatives.asNormal]),
    (``PolarPair.polar_set, [``PolarPair.normal_line, ``mvfderiv_eq_zero_of_isLocalMax]),
    (``CrossCurvature.eq_6_1_detSpeed_of_initial_cover, evolution ++ flat ++
      [``CrossCurvature.StandardLabels.induced_xcf, ``CrossCurvature.realizes_cover_of_initial]),
    (``SpacelikeFamily.theorem_1_1, evolution ++ flat ++
      [``SpacelikeFamily.SpeedLaw.asNormal, ``SpacelikeFamily.back_velocity,
       ``SpacelikeFamily.speed_back, ``SpacelikeFamily.Position.back,
       ``NormalStaticFlow.theorem_1_1]),
    (``SpacelikeFamily.theorem_1_1_critical, evolution ++
      [``SpacelikeFamily.ratio_back, ``NormalStaticFlow.theorem_1_1_critical]),
    (``SpacelikeFamily.theorem_1_6, evolution ++
      [``SpacelikeFamily.meanCurvature_back, ``SpacelikeFamily.speed_back,
       ``NormalStaticFlow.ofMeanCurvature, ``theorem_1_6_mcf_einstein]),
    (``SpacelikeFamily.theorem_1_7, evolution ++ spherical ++
      [``SpacelikeFamily.h_back, ``SpacelikeFamily.speed_back,
       ``theorem_5_5_riem_spaceform, ``theorem_5_7_lorentz_spaceform]),
    (``theorem_1_10_log_pos, [``theorem_1_10_moser_equiv_pos, ``eq_1_8_path_integration]),
    (``theorem_1_10_log_neg, [``theorem_1_10_moser_equiv_neg, ``eq_1_8_path_integration]),
    (``Round.remark_1_8_round_counterexample,
      [``Round.Flow.solution, ``Round.Flow.log_deriv, ``Round.Flow.lifetime]),
    (``CrossCurvature.eq_6_1_detSpeed_of_initial, evolution ++ flat ++
      [``CrossCurvature.StandardLabels.induced_xcf, ``CrossCurvature.StandardLabels.eq_induced_of_initial,
       ``CrossCurvature.StandardLabels.induced_einstein, ``CrossCurvature.eq_6_1]),
    (``NormalStaticFlow.theorem_1_1, [``NormalStaticFlow.hRm_grad_weight_flat,
       ``NormalStaticFlow.normalWeight_time_eq, ``ParallelWeight.differential, ``theorem_1_1_signed_support]),
    (``NormalStaticFlow.theorem_1_7, [``NormalStaticFlow.hRm_grad_weight_spaceform,
       ``theorem_1_7_i_standard, ``theorem_1_7_ii_standard]),
    (``NormalStaticFlow.theorem_1_6, [``NormalStaticFlow.hRm_grad_weight_const,
       ``theorem_1_6_standard]),
    (``theorem_1_1_signed_support, evolution ++ labels ++ flat ++
      [``NormalStaticFlow.Position.pairing_deriv, ``OperatorCurvatureFn.lemma_5_1_invConvex,
       ``theorem_5_3_flat_between_neg1_zero, ``lemma_5_2_eq_5_5_flat_reversed]),
    (``theorem_1_1_standard_critical, evolution ++
      [``lemma_5_2_flat_critical_invConcave, ``lemma_5_2_flat_critical_invConvex]),
    (``theorem_1_6_standard, evolution ++ labels ++
      [``lemma_5_2_eq_5_6_mcf_einstein, ``theorem_5_4_mcf_einstein_of_bonus_le]),
    (``theorem_1_7_i_standard, evolution ++ labels ++ spherical ++ [``theorem_5_5_riem_spaceform]),
    (``theorem_1_7_ii_standard, evolution ++ labels ++ spherical ++ [``theorem_5_7_lorentz_spaceform]),
    (``PolarPair.theorem_1_9, evolution ++ spherical ++
      [``OperatorCurvatureFn.exists_dual, ``PolarPair.equation_4_4, ``PolarPair.reciprocal,
       ``PolarPair.dual_bound, ``theorem_5_5_riem_spaceform, ``theorem_5_7_lorentz_spaceform]),
    (``theorem_1_10, [``moser_pathwise_iff, ``theorem_1_10_moser_pos,
      ``theorem_1_10_moser_neg, ``smoothPathBetween_nonempty]),
    (``CrossCurvature.eq_6_1_detSpeed_cocompact, [``CrossCurvature.eq_6_1_intrinsic_cocompact,
       ``NormalStaticFlow.CompactRepresentatives.fundamental, ``CrossCurvature.eq_6_1]),
    (``CrossCurvature.eq_6_1_detSpeed, evolution ++ flat ++
      [``CrossCurvature.StandardLabels.xcf, ``CrossCurvature.eq_of_cross_eq,
       ``CrossCurvature.eq_6_1, ``CrossCurvature.PrincipalFrame.det_einstein])]
  for (n, steps) in checks do
    let used := dependencies env n
    for step in steps do
      unless used.contains step do logError m!"Missing proof step {step} in {n}"
  for goal in [``Hypersurface.theorem_1_6, ``Hypersurface.theorem_5_4_constant_static,
      ``Hypersurface.theorem_5_4_weighted_static,
      ``Hypersurface.theorem_5_4_weighted_static_from_zero] do
    let some ci := env.find? goal | throwError "Missing theorem {goal}"
    unless hasCompactInstance ci.type do
      throwError "Missing compactness hypothesis in {goal}"
  logInfo "Checked compactness in Theorem 1.6 and all three estimates for Theorem 5.4 in (1.1)."
  let codazzi := dependencies env ``CrossCurvature.theorem_3_4_13_open
  for old in [``CrossCurvature.XCFUniqueness, ``CrossCurvature.Immersion,
      ``CrossCurvature.LocallyEmbeddable, ``CrossCurvature.eq_6_1_compact_quotient] do
    if codazzi.contains old then logError m!"Unexpected dependency in the Codazzi proof {old}"
  for goal in [``CrossCurvature.gauss_flow_on_cover,
      ``CrossCurvature.eq_6_1_via_gauss_flow, ``CrossCurvature.unique_embeddable] do
    let route := dependencies env goal
    for old in [``CrossCurvature.XCFUniqueness, ``CrossCurvature.eq_6_1_intrinsic_open,
        ``CrossCurvature.Shape.harnack_einstein] do
      if route.contains old then logError m!"Unexpected dependency of {goal} on {old}"
  let intrinsic := dependencies env ``CrossCurvature.eq_6_1_intrinsic_open
  for old in [``CrossCurvature.XCFUniqueness, ``CrossCurvature.eq_6_1_compact_quotient,
      ``CrossCurvature.CoverData, ``CrossCurvature.StandardLabels,
      ``CrossCurvature.DeckProjection] do
    if intrinsic.contains old then logError m!"Unexpected extrinsic dependency {old}"
  logInfo m!"Traced {checks.length} main proofs."

#print axioms theorem_1_1_signed_support
#print axioms theorem_1_1_standard_critical
#print axioms theorem_1_6_standard
#print axioms theorem_1_7_i_standard
#print axioms theorem_1_7_ii_standard
#print axioms PolarPair.theorem_1_9
#print axioms theorem_1_10
#print axioms CrossCurvature.eq_6_1_detSpeed
#print axioms Round.remark_1_8_round_speed_counterexample
#print axioms CrossCurvature.eq_6_1_detSpeed_cocompact
#print axioms SpacelikeFamily.theorem_1_1
#print axioms SpacelikeFamily.theorem_1_6
#print axioms SpacelikeFamily.theorem_1_7
#print axioms CrossCurvature.eq_6_1_detSpeed_of_initial
#print axioms InteriorFamily.theorem_1_1
#print axioms InteriorFamily.theorem_1_1_critical
#print axioms InteriorFamily.theorem_1_6_trace
#print axioms InteriorFamily.theorem_1_7
#print axioms CrossCurvature.eq_6_1_detSpeed_of_initial_cover
#print axioms InteriorFamily.theorem_1_7_power
#print axioms InteriorPolarPair.theorem_1_9
#print axioms CrossCurvature.eq_6_1_detSpeed_on_base
#print axioms InteriorFamily.theorem_1_10
#print axioms InteriorFamily.theorem_1_6_moser
#print axioms DeSitter.remark_5_8_ancient_example
#print axioms InteriorFamily.theorem_1_1_quotient
#print axioms CrossCurvature.eq_6_1_compact_quotient

#print axioms QuadricMotion.theorem_1_9
#print axioms ConvexSlice.polar_set
#print axioms ConvexSlice.achronal
#print axioms ConvexSlice.theorem_4_1
#print axioms ConvexSlice.theorem_4_2
#print axioms ConvexSlice.theorem_4_3

#print axioms InteriorFamily.SpeedLaw.ofUnit
#print axioms UnitWeight.toParallelWeight
#print axioms ParallelWeight.differential
#print axioms ParallelWeight.grad_parallel

#print axioms CrossCurvature.eq_6_1_intrinsic_open
#print axioms CrossCurvature.rootDet_spec_open
#print axioms CrossCurvature.Metric.shape
#print axioms CrossCurvature.Shape.ratio_min
#print axioms CrossCurvature.Shape.einstein_correction

#print axioms CrossCurvature.Shape.cross_identities
#print axioms CrossCurvature.Shape.cross_principal

#print axioms CrossCurvature.eq_6_1_via_codazzi_open
#print axioms CrossCurvature.theorem_3_4_13_open
#print axioms CrossCurvature.eq_6_1_integrable_open
#print axioms CrossCurvature.O_gauss
#print axioms CrossCurvature.integrable_of_local_isometries
#print axioms CrossCurvature.Shape.eq_O

#print axioms remark_5_8_ancient
#print axioms NormalStaticFlow.equation_5_8
#print axioms InteriorFamily.remark_5_8

#print axioms Hypersurface.theorem_1_1
#print axioms Hypersurface.theorem_1_1_critical
#print axioms Hypersurface.theorem_1_6
#print axioms Hypersurface.theorem_1_6_moser
#print axioms Hypersurface.theorem_1_7
#print axioms Hypersurface.theorem_1_10
#print axioms Hypersurface.theorem_5_4_constant
#print axioms FlatForm.flat
#print axioms Hypersurface.minkowski_sign
#print axioms Hypersurface.euclidean_sign

#print axioms Hypersurface.theorem_1_1_minkowski
#print axioms Hypersurface.theorem_1_1_minkowski_critical
#print axioms Hypersurface.theorem_1_1_euclidean
#print axioms Hypersurface.theorem_1_1_euclidean_critical
#print axioms Hypersurface.quotient_of_images
#print axioms Hyperboloid.graph_smooth
#print axioms Hyperboloid.graph_proj
#print axioms SphereWeight.unit_apply

#print axioms Critical.Ellipsoid.theorem_1_1_i_counterexample
#print axioms Critical.Ellipsoid.theorem_5_3_inverse_concave_counterexample
#print axioms Critical.Ellipsoid.flow_law
#print axioms Critical.Ellipsoid.flow_u
#print axioms Critical.inverse_concave
#print axioms Critical.speed_mono
#print axioms Critical.Ellipsoid.corrected_monotonicity
#print axioms Critical.Representation.good_sums
#print axioms Critical.Ellipsoid.drop
#print axioms Critical.dual_special
#print axioms Hypersurface.fixed_velocity
#print axioms NormalStaticFlow.StandardParam.surface_law
#print axioms NormalStaticFlow.StandardParam.surface_ratio

#print axioms InverseConvex.Axial.theorem_1_1_ii_counterexample
#print axioms InverseConvex.Axial.theorem_5_3_inverse_convex_counterexample
#print axioms InverseConvex.Axial.flow_law
#print axioms InverseConvex.Axial.flow_ratio
#print axioms InverseConvex.inverse_convex
#print axioms InverseConvex.speed_mono
#print axioms InverseConvex.speed_special
#print axioms InverseConvex.speed_eq
#print axioms InverseConvex.S_smooth
#print axioms InverseConvex.comparison_exists
#print axioms InverseConvex.Axial.corrected_monotonicity
#print axioms InverseConvex.Equator.u_dt
#print axioms InverseConvex.Series.exists_solution
#print axioms InverseConvex.G_smooth

#print axioms CrossCurvature.eq_6_1_via_gauss_flow
#print axioms CrossCurvature.unique_embeddable
#print axioms CrossCurvature.Transitions.covering

#print axioms Hypersurface.theorem_5_4_weighted
#print axioms NormalStaticFlow.theorem_5_4_weighted_standard
#print axioms NormalStaticFlow.lemma_5_2_weighted_powers
#print axioms ConvexSlice.beltrami
#print axioms ConvexSlice.hyperbolic_frontier
#print axioms ConvexSlice.polar_future_iff
#print axioms Hypersurface.theorem_5_4_weighted_initial
#print axioms SpeedData.lemma_5_2_mean_powers_of_nonneg
#print axioms CurvatureSpeedFlow.lemma_5_2_eq_5_4_mean_powers

#print axioms Invariant.smooth_on_image
#print axioms Invariant.along_curve
#print axioms Invariant.prop_2_4_smooth
#print axioms Invariant.prop_2_4_derivative
#print axioms Invariant.prop_2_7_derivative
#print axioms Invariant.val_eq_operator
#print axioms Invariant.val_family

#print axioms CrossCurvature.gauss_flow_on_cover

#print axioms Hypersurface.theorem_5_4_weighted_from_zero
#print axioms Hypersurface.SmoothInitial.closedRateInf_eq
#print axioms Hypersurface.SmoothInitial.closedRateInf_attained

#print axioms ConvexSlice.theorem_4_2_of_cone
#print axioms ConvexSlice.theorem_4_1_of_cone
#print axioms ConvexSlice.theorem_4_3_of_cone
#print axioms ConvexSlice.cone_of_body

#print axioms Invariant.eq_2_7
#print axioms Invariant.eq_2_7_jet
#print axioms Invariant.pair_mixed
#print axioms Invariant.divided_smooth
#print axioms Invariant.second_along_curve
#print axioms Invariant.divided_of_eq
#print axioms Invariant.pair_second
#print axioms example_2_2_det
#print axioms example_2_2_det_endomorphism

#print axioms Invariant.theorem_2_3
#print axioms Invariant.eq_2_5_2_6
#print axioms Invariant.power_sum_representation

#print axioms Hypersurface.theorem_1_1_euclidean_principal
#print axioms Hypersurface.theorem_1_1_euclidean_critical_principal
#print axioms Hypersurface.theorem_1_1_minkowski_principal
#print axioms Hypersurface.theorem_1_1_minkowski_critical_principal
#print axioms Hypersurface.theorem_1_7_principal
#print axioms QuadricMotion.theorem_1_9_principal
#print axioms QuadricMotion.theorem_5_6_principal
#print axioms QuadricMotion.theorem_5_9_principal

#print axioms CrossCurvature.theorem_3_4_13
#print axioms CrossCurvature.eq_6_1_integrable
#print axioms CrossCurvature.eq_6_1_via_codazzi
#print axioms CrossCurvature.rootDet_spec
#print axioms CrossCurvature.eq_6_1_intrinsic

#print axioms NormalStaticFlow.theorem_5_5_complete
#print axioms Hypersurface.theorem_1_7_riemannian_complete
#print axioms Hypersurface.compactSpace_of_complete
#print axioms QuadricMotion.theorem_5_6_complete
#print axioms QuadricMotion.theorem_1_9_sphere_complete
#print axioms Round.theorem_5_4_counterexample

#print axioms NormalStaticFlow.theorem_5_7_complete
#print axioms Hypersurface.theorem_1_7_lorentz_complete
#print axioms Hypersurface.identity_of_noncompact
#print axioms QuadricMotion.theorem_5_9_complete
#print axioms QuadricMotion.theorem_1_9_complete
#print axioms Null.Slice.vanish

#print axioms Hypersurface.theorem_5_3_euclidean
#print axioms Hypersurface.theorem_5_3_minkowski
#print axioms Hypersurface.static_representatives
#print axioms InteriorFamily.theorem_5_3
#print axioms InteriorFamily.theorem_5_3_critical
#print axioms Hypersurface.theorem_5_3_euclidean_critical
#print axioms Hypersurface.theorem_5_3_minkowski_critical
#print axioms Hypersurface.theorem_5_4_constant_static
#print axioms Hypersurface.theorem_5_4_weighted_static
#print axioms Hypersurface.theorem_5_4_weighted_static_from_zero
#print axioms Hypersurface.theorem_5_5
#print axioms Hypersurface.theorem_5_7

#print axioms Hypersurface.support_on_quotient
#print axioms Hypersurface.remark_1_4
