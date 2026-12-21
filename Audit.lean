import Schinzel
import Lean.Util.CollectAxioms

/-! Check the transitive axiom dependencies exported by every project module. -/

#print axioms Schinzel.finite_rule_one
#print axioms Schinzel.theoremA_one
#print axioms Schinzel.theoremA_onLine
#print axioms Schinzel.theoremA_of_inputs
#print axioms Schinzel.commonZeros_plane
#print axioms Schinzel.binomial_power_criterion
#print axioms Schinzel.irreducible_expand_iff_tests
#print axioms Schinzel.finite_power_test
#print axioms Schinzel.theoremA_of_covers
#print axioms Schinzel.theoremA_plane_of_inputs
#print axioms Schinzel.Witt.no_six_variable_transfer
#print axioms Schinzel.Witt.Places.asymmetric_of_approximation
#print axioms Schinzel.Witt.no_witt_chain₂
#print axioms Schinzel.Witt.asymmetric_height
#print axioms Schinzel.Grid.degree_via_covers
#print axioms Schinzel.Smith.Diagonal.second_independent
#print axioms Schinzel.fullRank_reduction

#print axioms Schinzel.geometric_concentration
#print axioms Schinzel.countComparison_second
#print axioms Schinzel.theoremA_of_lines
#print axioms Schinzel.theoremA_plane_of_line
#print axioms Schinzel.Witt.avoiding_denominator

#print axioms Schinzel.stableAlong_residue_test
#print axioms Schinzel.exists_torsion_detector
#print axioms Schinzel.common_degree_lt
#print axioms Schinzel.FullRank.core_width
#print axioms Schinzel.outside_not_associated
#print axioms Schinzel.finite_rule_of_line
#print axioms Schinzel.theoremA_of_lines_only
#print axioms Schinzel.theoremA_of_covers_only

#print axioms Schinzel.finite_stable_factors
#print axioms Schinzel.StableFactors.induces_iff
#print axioms Schinzel.torsion_degree_bound
#print axioms Schinzel.theoremA_of_vertex_eisenstein
#print axioms Schinzel.exists_strip_test_scaled
#print axioms Schinzel.exists_transferred_test_line
#print axioms Schinzel.Witt.ArithmeticPlaces.rational_approximation
#print axioms Schinzel.Witt.ArithmeticPlaces.asymmetric
#print axioms Schinzel.lineTheorem_iff_primitiveScaleTests
#print axioms Schinzel.root_prime_dvd_modulus
#print axioms Schinzel.uniform_of_nontorsion_ratio
#print axioms Schinzel.lineTheorem_iff_primitive_and_torsion
#print axioms Schinzel.theoremA_of_primitive_and_torsion

#print axioms Schinzel.FullRank.nonTorsion
#print axioms Schinzel.theoremA_all_iff_lines
#print axioms Schinzel.theoremA_all_iff_primitive_and_torsion

#print axioms Schinzel.integral_cutoff
#print axioms Schinzel.large_prime_shape
#print axioms Schinzel.torsion_bound_of_not_absolute
#print axioms Schinzel.prod_embeddings_eq_relative
#print axioms Schinzel.normPolynomial_bound
#print axioms Schinzel.norm_power_root
#print axioms Schinzel.integral_eval_div_prime
#print axioms Schinzel.sparse_norm_bound
#print axioms Schinzel.uniform_core_prime_bound
#print axioms Schinzel.uniform_root_bound
#print axioms Schinzel.lineTheorem_iff_primitive
#print axioms Schinzel.theoremA_of_primitive
#print axioms Schinzel.theoremA_all_iff_primitive
#print axioms Schinzel.theoremA_iff_primitive_ranks
#print axioms Schinzel.theoremA_iff_primitive_stability
#print axioms Schinzel.theoremA_iff_primitive_factorization
#print axioms Schinzel.TheoremA.lower
#print axioms Schinzel.stableAlong_extend_iff
#print axioms Schinzel.primitive_lifts
#print axioms Schinzel.theoremA_plane_iff_primitive
#print axioms Schinzel.theoremA_plane_nonreciprocal
#print axioms Schinzel.theoremA_plane_cm_nonreciprocal
#print axioms Schinzel.theoremA_plane_normDisjoint
#print axioms Schinzel.theoremA_plane_of_ratios
#print axioms Schinzel.theoremA_plane_of_no_involution
#print axioms Schinzel.FlipLines.dominant_factor
#print axioms Schinzel.FlipLines.short_criterion
#print axioms Schinzel.theoremA_all_iff_no_short
#print axioms Schinzel.theoremA_plane_iff_primitive_norm
#print axioms Schinzel.theoremA_plane_cm_iff_primitive_reciprocal
#print axioms Schinzel.theoremA_plane_iff_primitive_reciprocal
#print axioms Schinzel.exists_trace_associate
#print axioms Schinzel.trace_test
#print axioms Schinzel.theoremA_plane_iff_trace

#print axioms Schinzel.outside_fixed_root
#print axioms Schinzel.outside_core_avoids
#print axioms Schinzel.sparse_roots_finite
#print axioms Schinzel.outside_factor_degree

#print axioms Schinzel.geometric_orbit
#print axioms Schinzel.geometric_line_descent
#print axioms Schinzel.theoremA_iff_geometric_primitive
#print axioms Schinzel.theoremA_iff_absolutely_stable
#print axioms Schinzel.saturate_support
#print axioms Schinzel.SaturatedSupport.content_dvd
#print axioms Schinzel.theoremA_iff_saturated_lines
#print axioms Schinzel.theoremA_iff_no_growing_splits
#print axioms Schinzel.theoremA_iff_galois
#print axioms Schinzel.theoremA_iff_galois_growing

#print axioms Schinzel.irreducible_rationalNorm
#print axioms Schinzel.irreducible_core_of_rationalNorm
#print axioms Schinzel.theoremA_of_simple_norm
#print axioms Schinzel.theoremA_of_ratios
#print axioms Schinzel.irreducible_map_iff_intersection
#print axioms Schinzel.outside_intersection
#print axioms Schinzel.avoidsNewConstants_of_theoremA
#print axioms Schinzel.AvoidsNewConstants.extend
#print axioms Schinzel.theoremA_iff_rational_and_constants
#print axioms Schinzel.deck_ratios_field
#print axioms Schinzel.core_spec_deck_iff
#print axioms Schinzel.cyclotomic_transfer
#print axioms Schinzel.cyclotomic_primitive

#print axioms Schinzel.MonomialAt.no_reciprocal
#print axioms Schinzel.MonomialAt.irreducible
#print axioms Schinzel.MonomialAt.stableAlong
#print axioms Schinzel.MonomialAt.generic
#print axioms Schinzel.theoremA_of_single_prime
#print axioms Schinzel.theoremA_of_single_prime_norm
#print axioms Schinzel.theoremA_primeFamily

#print axioms Schinzel.dobrowolski
#print axioms Schinzel.dobrowolski_height
#print axioms Schinzel.relation_degree_core
#print axioms Schinzel.log_common_degree
#print axioms Schinzel.power_common
#print axioms Schinzel.power_common_zeros
#print axioms Schinzel.log_coprime
#print axioms Schinzel.power_flip_lines
#print axioms Schinzel.log_relations
#print axioms Schinzel.power_simple
#print axioms Schinzel.log_finite_rule
#print axioms Schinzel.theoremA_log_nonreciprocal
#print axioms Schinzel.theoremA_log_cm_nonreciprocal
#print axioms Schinzel.theoremA_log_normDisjoint

#print axioms Schinzel.curve_cut_sharp
#print axioms Schinzel.commonZeros_three
#print axioms Schinzel.theoremA_three_nonreciprocal
#print axioms Schinzel.theoremA_three_cm_nonreciprocal
#print axioms Schinzel.theoremA_three_normDisjoint
#print axioms Schinzel.theoremA_three_iff_primitive_reciprocal
#print axioms Schinzel.theoremA_three_cm_iff_primitive_reciprocal
#print axioms Schinzel.theoremA_three_iff_primitive_norm
#print axioms Schinzel.outside_root_estimates
#print axioms Schinzel.outside_support_rigidity
#print axioms Schinzel.outside_squarefree_core_le_three

#print axioms Schinzel.primitive_radius_bound
#print axioms Schinzel.chart_vandermonde_dvd
#print axioms Schinzel.chordal_det_bound
#print axioms Schinzel.chordalProduct_discr
#print axioms Schinzel.determinant_comparison
#print axioms Schinzel.infinite_det_log_bound
#print axioms Schinzel.discriminant_comparison
#print axioms Schinzel.archimedean_comparison
#print axioms Schinzel.discriminant_upper

#print axioms Schinzel.truncation_at_root
#print axioms Schinzel.truncation_eval_bound
#print axioms Schinzel.truncation_det_ne_zero
#print axioms Schinzel.factor_discriminant_bound
#print axioms Schinzel.discriminantHeight_le

#print axioms Schinzel.Witt.ArithmeticPlaces.numberField_cover
#print axioms Schinzel.Witt.ArithmeticPlaces.numberField_approximation
#print axioms Schinzel.Witt.ArithmeticPlaces.asymmetric_of_vanishing
#print axioms Schinzel.discriminantHeight_le_factor
#print axioms Schinzel.evaluationSquare_map
#print axioms Schinzel.resultant_width
#print axioms Schinzel.separate_strip
#print axioms Schinzel.complete_evaluation_matrix
#print axioms Schinzel.CyclicData.matrix
#print axioms Schinzel.CyclicData.all_places
#print axioms Schinzel.CyclicData.indexed_minor
#print axioms Schinzel.PlaneData.discriminant_le
#print axioms Schinzel.PlaneData.cover_family
#print axioms Schinzel.powerLine_height_div
#print axioms Schinzel.exceptional_fibre_count
#print axioms Schinzel.normalized_plane_coefficient_lower
#print axioms Schinzel.conjugates_abs_log_le
#print axioms Schinzel.fibre_order
#print axioms Schinzel.fibre_laurent_primitive
#print axioms Schinzel.fibreLoss_bound_map

#print axioms Schinzel.Witt.LineAtlas.integral_first
#print axioms Schinzel.Witt.LineAtlas.size
#print axioms Schinzel.Witt.LineAtlas.chart_selection
#print axioms Schinzel.Witt.LineAtlas.asymmetric_of_affine
#print axioms Schinzel.one_place_complex_nonexceptional
#print axioms Schinzel.fibreLoss_plane
#print axioms Schinzel.fibre_sections_finite
#print axioms Schinzel.branch_sumlogs_height
#print axioms Schinzel.count_large_branches
#print axioms Schinzel.approximate_minor
#print axioms Schinzel.CyclicData.sheet_gram
#print axioms Schinzel.gram_completion
#print axioms Schinzel.Grid.sampling
#print axioms Schinzel.Grid.dual_sampling
#print axioms Schinzel.Grid.rational_rounding_energy
#print axioms Schinzel.Grid.circular_weighted
#print axioms Schinzel.Grid.minor_of_sheets
#print axioms Schinzel.Grid.major_of_sheets

#print axioms Schinzel.Witt.ArithmeticPlaces.divisorRadical_prod_zpow_le_height
#print axioms Schinzel.Witt.LineAtlas.asymmetric_height_prime_sums
#print axioms Schinzel.fibre_sections_plane
#print axioms Schinzel.bounded_fibre_sections_plane
#print axioms Schinzel.CyclicData.completed_determinant
#print axioms Schinzel.SheetCompletion.energy
#print axioms Schinzel.Grid.sheetLoss_le
#print axioms Schinzel.Grid.SheetBounds.covers

#print axioms Schinzel.Grid.SheetBounds.excludes_smaller_factor
#print axioms Schinzel.Grid.degree_via_sheets

#print axioms Schinzel.Witt.LineAtlas.asymmetric_of_range_and_vanishing
#print axioms Schinzel.Witt.LineAtlas.affine_of_range_and_vanishing
#print axioms Schinzel.bounded_fibre_partition
#print axioms Schinzel.Grid.assign_patch_grid
#print axioms Schinzel.Grid.GridEquation.cover_power
#print axioms Schinzel.Grid.grid_motion_dual
#print axioms Schinzel.Grid.sheetGain_moved
#print axioms Schinzel.Grid.sheetLoss_moved
#print axioms Schinzel.Grid.SheetBounds.excludes_half
#print axioms Schinzel.PlaneData.retain_labels

#print axioms Schinzel.Witt.LineAtlas.critical_loss_bound
#print axioms Schinzel.Grid.assign_grid_plane
#print axioms Schinzel.PlaneData.indexed_family
#print axioms Schinzel.IndexedDivisor.power
#print axioms Schinzel.IndexedDivisor.row_card
#print axioms Schinzel.IndexedDivisor.approximate_patches_size
#print axioms Schinzel.IndexedDivisor.approximants
#print axioms Schinzel.IndexedDivisor.matrix_approx
#print axioms Schinzel.IndexedDivisor.sheets
#print axioms Schinzel.PlaneData.degree_of_discriminant
#print axioms Schinzel.PlaneData.irreducible_of_discriminant
#print axioms Schinzel.PlaneData.irreducible_of_estimates
#print axioms Schinzel.fibre_approx_open
#print axioms Schinzel.fibre_cut_norm
#print axioms Schinzel.Grid.estimate_of_fibre
#print axioms Schinzel.IndexedDivisor.scalar_bounds_of_minor
#print axioms Schinzel.PlaneScale.of_powers

#print axioms Schinzel.PlaneData.degree_lower
#print axioms Schinzel.PlaneBudget.of_small_errors
#print axioms Schinzel.PlaneData.large_degree
#print axioms Schinzel.plane_degree_equivalent
#print axioms Schinzel.PlaneSection.irreducible
#print axioms Schinzel.PlaneSections.primitive
#print axioms Schinzel.theoremA_of_plane_sections

#print axioms Schinzel.binary_approx
#print axioms Schinzel.binary_scale
#print axioms Schinzel.binary_normalize
#print axioms Schinzel.binary_pull_bounds
#print axioms Schinzel.binary_pull_stable
#print axioms Schinzel.spec_coefficientHeight_bound
#print axioms Schinzel.binary_model
#print axioms Schinzel.LineDiscriminants.binary
#print axioms Schinzel.BinaryDiscriminants.sections
#print axioms Schinzel.theoremA_plane_of_discriminants

#print axioms Schinzel.relativeRow_integral
#print axioms Schinzel.relativeRow_discr_eq
#print axioms Schinzel.discr_integral_family
#print axioms Schinzel.discriminantHeight_associated
#print axioms Schinzel.rational_primitive_rep
#print axioms Schinzel.primitive_gauss
#print axioms Schinzel.rational_discriminant_height
#print axioms Schinzel.rational_row_index
#print axioms Schinzel.rational_field_discriminant_le
#print axioms Schinzel.rational_root_discriminant_le
#print axioms Schinzel.BinaryRamification.discriminants
#print axioms Schinzel.theoremA_rational_plane_of_ramification

#print axioms Schinzel.gauss_content
#print axioms Schinzel.coprime_content
#print axioms Schinzel.coprime_absNorm
#print axioms Schinzel.relative_index
#print axioms Schinzel.relative_log_index
#print axioms Schinzel.relative_root_discriminant_le
#print axioms Schinzel.discr_tower_family
#print axioms Schinzel.log_rootDiscr_mono
#print axioms Schinzel.rational_equation
#print axioms Schinzel.lineRamification_of_rational
#print axioms Schinzel.LineRamification.discriminants
#print axioms Schinzel.theoremA_plane_of_ramification
#print axioms Schinzel.theoremA_plane_of_rational_ramification
#print axioms Schinzel.geometricSections_plane
#print axioms Schinzel.GeometricSections.sections
#print axioms Schinzel.theoremA_of_ramification_and_sections

#print axioms Schinzel.cover_irreducible_of_fraction
#print axioms Schinzel.LineDiscriminants.degree
#print axioms Schinzel.GenericSections.geometric
#print axioms Schinzel.chartPull_factor_radius
#print axioms Schinzel.section_equations
#print axioms Schinzel.uniform_section
#print axioms Schinzel.FullRank.section_factor
#print axioms Schinzel.ToricBertiniBound.cyclic
#print axioms Schinzel.theoremA_of_ramification_bertini_intermediate
#print axioms Schinzel.Visible.not_dvd_power_pull
#print axioms Schinzel.FiniteContact.sum_simple
#print axioms Schinzel.FiniteContact.sum_good
#print axioms Schinzel.FiniteJet.primitive_jet
#print axioms Schinzel.RamHeight.outside_regular_le_three
#print axioms Schinzel.Arch.exponentialSum_zero_count

#print axioms Schinzel.ToricBertiniBound.restrict
#print axioms Schinzel.toricBertiniBound_two
#print axioms Schinzel.test_primes
#print axioms Schinzel.test_detects
#print axioms Schinzel.strongSectionLines_of_primitive
#print axioms Schinzel.LineDiscriminants.strongPrimitiveLines
#print axioms Schinzel.stable_sections_of_lines
#print axioms Schinzel.stable_lines_of_strong
#print axioms Schinzel.intermediateFactors_of_ramification_bertini
#print axioms Schinzel.theoremA_of_ramification_bertini
#print axioms Schinzel.Ramification.root_discr_of_contacts
#print axioms Schinzel.rationalRamification_of_budget
#print axioms Schinzel.rationalRamification_of_common_losses
#print axioms Schinzel.Witt.LineAtlas.total_critical_loss_isLittleO

#print axioms Schinzel.common_degree_lower
#print axioms Schinzel.outside_no_common_of_lower
#print axioms Schinzel.commonZeros_all
#print axioms Schinzel.theoremA_nonreciprocal
#print axioms Schinzel.theoremA_cm_nonreciprocal
#print axioms Schinzel.theoremA_normDisjoint
#print axioms Schinzel.theoremA_iff_primitive_reciprocal
#print axioms Schinzel.RamHeight.regular_all
#print axioms Schinzel.squarefree_core_all
#print axioms Schinzel.GeometricToricBertini.descend
#print axioms Schinzel.Arch.UniformFrames.archimedeanLoss
#print axioms Schinzel.rationalRamification_of_critical_bounds
#print axioms Schinzel.theoremA_of_ramification_geometric
#print axioms Schinzel.theoremA_of_critical_bounds_geometric

#print axioms Schinzel.Pencil.exists_minor
#print axioms Schinzel.sum_pointHeight_le_pencil
#print axioms Schinzel.Critical.Pencil.exists_weight
#print axioms Schinzel.Critical.Chart.total_height
#print axioms Schinzel.Critical.Chart.residue_sum
#print axioms Schinzel.Critical.Chart.critical_height
#print axioms Schinzel.Critical.Chart.excess
#print axioms Schinzel.MonicLineBertini.descend
#print axioms Schinzel.reduced_dual_basis
#print axioms Schinzel.exists_order_cone
#print axioms Schinzel.Arch.construct_frame
#print axioms Schinzel.FiniteContact.finite_regular
#print axioms Schinzel.FiniteContact.rationalRamification_of_costs

#print axioms Schinzel.Critical.Chart.excess_uniform
#print axioms Schinzel.Arch.OmissionCost.archimedeanLoss
#print axioms Schinzel.Toric.toric_bound_of_surfaces
#print axioms Schinzel.IntegralCriticalBounds.ramification
#print axioms Schinzel.theoremA_of_integral_costs_monic
#print axioms Schinzel.theoremA_of_integral_costs_surfaces

#print axioms Schinzel.Critical.Chart.orbits
#print axioms Schinzel.Toric.SurfaceTower.monic
#print axioms Schinzel.Toric.restriction_step
#print axioms Schinzel.theoremA_of_integral_costs_surface_tower
#print axioms Schinzel.Arch.archimedeanLoss_of_witt
#print axioms Schinzel.theoremA_of_witt_finite_surfaces

#print axioms Schinzel.FiniteContact.orbit_sum
#print axioms Schinzel.FiniteContact.indexedDescent
#print axioms Schinzel.FiniteContact.uniformCosts_of_witt
#print axioms Schinzel.integralFiniteBounds_of_witt
#print axioms Schinzel.rationalRamification_of_witt
#print axioms Schinzel.root_discriminant_of_witt
#print axioms Schinzel.theoremA_plane_of_witt
#print axioms Schinzel.theoremA_of_witt_surfaces

#print axioms Schinzel.FullRank.finrank_supportDifferences
#print axioms Schinzel.conclusion_of_support_rank_le
#print axioms Schinzel.conclusion_of_plane
#print axioms Schinzel.Toric.sheet_approximation
#print axioms Schinzel.Toric.LocalSheets.contact
#print axioms Schinzel.Toric.OrdinaryModel.central_branch
#print axioms Schinzel.Toric.contact_of_local_regularity
#print axioms Schinzel.Toric.cornerRoots_of_abhyankar
#print axioms Schinzel.Toric.surface_of_local_towers
#print axioms Schinzel.surfaceBounds_of_local_towers
#print axioms Schinzel.theoremA_of_witt_local_towers

#print axioms Schinzel.Toric.quadratic_crossings
#print axioms Schinzel.Toric.cornerRoots_of_higher
#print axioms Schinzel.Toric.exists_small_expansion
#print axioms Schinzel.Toric.VerticalSplitting.ends
#print axioms Schinzel.Toric.TwoEndSplitting.regularity
#print axioms Schinzel.Toric.CrossingSplitting.regularity
#print axioms Schinzel.surfaceBounds_of_local_splitting

#print axioms Schinzel.Toric.cornerRoots_of_irreducible
#print axioms Schinzel.Toric.seriesRoot_of_irreducible
#print axioms Schinzel.Toric.movingChart_of_coordinate
#print axioms Schinzel.Toric.movingSplit_of_coordinate

#print axioms Schinzel.Toric.kummer_seriesRoot

#print axioms Schinzel.Toric.VerticalAJ.crossing
#print axioms Schinzel.Toric.transverse_inverse
#print axioms Schinzel.Toric.VerticalAJ.ends
#print axioms Schinzel.Toric.ClassicalAJ.vertical
#print axioms Schinzel.Toric.weierstrassAJ_iff
#print axioms Schinzel.Toric.Puiseux.resolves
#print axioms Schinzel.Toric.puiseux_embed
#print axioms Schinzel.Toric.series_finite_split
#print axioms Schinzel.Toric.puiseux_split_two_monic
#print axioms Schinzel.Toric.Axes.common_ramification
#print axioms Schinzel.Toric.ajNorm_map
#print axioms Schinzel.Toric.exists_derivative_polynomial
#print axioms Schinzel.Toric.derivative_integral_of_descent
#print axioms Schinzel.Toric.splits_of_integral_derivatives
#print axioms Schinzel.Toric.Axes.intersection
#print axioms Schinzel.Toric.Axes.splits_of_two_axes
#print axioms Schinzel.Toric.abhyankar_jung
#print axioms Schinzel.surfaceBounds_of_branches
#print axioms Schinzel.surfaceBounds_of_abhyankar_jung
#print axioms Schinzel.surfaceBounds
#print axioms Schinzel.theoremA_of_witt

#print axioms Schinzel.Toric.abhyankar_jung_factorial
#print axioms Schinzel.Toric.splits_of_common_multiple

open Lean in
run_cmd do
  let env ← getEnv
  let entries := env.header.moduleData
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let mut modules : Nat := 0
  for modName in env.header.moduleNames, decls in entries do
    if (`Schinzel).isPrefixOf modName then
      modules := modules + 1
      for name in decls.constNames do
        let deps ← collectAxioms name
        total := total + 1
        for dep in deps do
          unless allowed.contains dep do
            throwError "{name} depends on forbidden axiom {dep}"
  if total == 0 then throwError "No project declarations found"
  logInfo m!"Axiom audit passed for {total} exported declarations in {modules} modules."
